#!/usr/bin/env python3
"""
رادار الأسهم الأمريكي:
1) قائمة أفضل الأسهم (Top Gainers) أثناء الجلسات (من الكود الأساسي)
2) عند إرسال رمز سهم → تقرير شامل كامل (كل البيانات الموجودة في الكود)
يعمل 24/7 للرد على أوامر التقارير حتى عند إغلاق السوق.
"""
import html
import io
import json
import math
import os
import random
import re
import signal
import time
from datetime import datetime, time as dt_time, timedelta, timezone
from html.parser import HTMLParser
from typing import Dict, List, Optional, Set, Tuple
from urllib.parse import quote

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import pandas as pd
import pytz
import requests
import yfinance as yf
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry

# ---------------------------------------------------------------------------
# الإعدادات
# ---------------------------------------------------------------------------
NY_TZ = pytz.timezone("America/New_York")
SA_TZ = pytz.timezone("Asia/Riyadh")

BOT_TOKEN = (os.getenv("BOT_TOKEN") or os.getenv("TELEGRAM_BOT_TOKEN") or "").strip()
CHAT_ID = (os.getenv("CHAT_ID") or os.getenv("TELEGRAM_CHAT_ID") or "").strip()
STATE_FILE = os.getenv("RADAR_STATE_FILE", "radar_state.json")
INTERVAL_SECONDS = int(os.getenv("RADAR_INTERVAL_SECONDS", "180"))
MAX_RUN_SECONDS = int(os.getenv("RADAR_MAX_RUN_SECONDS", "3300"))
TOP_LIST_LIMIT = int(os.getenv("RADAR_TOP_LIMIT", "40"))

# إعدادات التقرير السريع
FAST_POLL_SECONDS = int(os.getenv("FAST_POLL_SECONDS", "5"))
ENABLE_AI_ANALYSIS = os.getenv("ENABLE_AI_ANALYSIS", "0") == "1"
GEMINI_API_KEY = (os.getenv("GEMINI_API_KEY") or "").strip()
GEMINI_MODEL = os.getenv("GEMINI_MODEL", "gemini-2.0-flash")

SESSION_WINDOWS: List[Tuple[str, str, dt_time, dt_time]] = [
    ("Pre-Market", "الأسهم الفعالة ماقبل السوق", dt_time(4, 0), dt_time(9, 30)),
    ("Main Session", "الأسهم الفعالة للجلسة الرئيسة", dt_time(9, 30), dt_time(16, 0)),
    ("Post-Market", "الأسهم الفعالة لجلسة post", dt_time(16, 0), dt_time(20, 0)),
]

FINVIZ_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
    "Referer": "https://finviz.com/",
    "Connection": "keep-alive",
    "Upgrade-Insecure-Requests": "1",
}

EXCLUDED_SECTOR_KEYWORDS = ["bank", "insurance", "restaurant", "beverage"]
SEC_HEADERS = {
    "User-Agent": "StockRadarBot contact@example.com",
    "Accept-Encoding": "gzip, deflate",
}

# ---------------------------------------------------------------------------
# الجلسات والشبكة
# ---------------------------------------------------------------------------
def _make_session(retry):
    s = requests.Session()
    adapter = HTTPAdapter(max_retries=retry, pool_connections=10, pool_maxsize=10)
    s.mount("https://", adapter)
    s.mount("http://", adapter)
    return s

finviz_session = _make_session(Retry(
    total=3, backoff_factor=2,
    status_forcelist=[403, 429, 500, 502, 503, 504],
    allowed_methods=["GET"], raise_on_status=False,
))
finviz_session.headers.update(FINVIZ_HEADERS)

net = _make_session(Retry(total=3, connect=3, read=0, status=0, backoff_factor=0.5,
                           raise_on_status=False, respect_retry_after_header=False))
yahoo = _make_session(Retry(total=1, backoff_factor=0.3, status=0,
                            raise_on_status=False, respect_retry_after_header=False))
yahoo.headers.update({"User-Agent": "Mozilla/5.0"})

_tr_cache = {}
_cik_cache = {}
_state = None
_last_tick = 0.0
_busy = False

# ---------------------------------------------------------------------------
# أدوات مساعدة أساسية
# ---------------------------------------------------------------------------
def to_float(value) -> Optional[float]:
    if value is None:
        return None
    try:
        raw = str(value).strip()
        if not raw or raw in {"-", "N/A", "nan", "NaN", "None"}:
            return None
        multiplier = 1.0
        upper = raw.upper()
        if upper.endswith("B"):
            multiplier = 1_000_000_000.0
            upper = upper[:-1]
        elif upper.endswith("M"):
            multiplier = 1_000_000.0
            upper = upper[:-1]
        elif upper.endswith("K"):
            multiplier = 1_000.0
            upper = upper[:-1]
        cleaned = upper.replace(",", "").replace("%", "").replace("x", "").replace("$", "").replace("+", "").strip()
        return float(cleaned) * multiplier
    except (TypeError, ValueError):
        return None


def format_volume(raw_vol, numeric_vol: float) -> str:
    raw_str = str(raw_vol or "").strip()
    if raw_str and raw_str not in {"-", "N/A", "nan", "NaN", "None", ""}:
        return raw_str.replace(" ", "")
    if numeric_vol >= 1_000_000_000:
        return f"{numeric_vol / 1_000_000_000:.2f}B"
    if numeric_vol >= 1_000_000:
        return f"{numeric_vol / 1_000_000:.2f}M"
    if numeric_vol >= 1_000:
        return f"{numeric_vol / 1_000:.0f}K"
    return str(int(numeric_vol))


def is_us_stock_ticker(ticker: str) -> bool:
    t = str(ticker or "").strip().upper()
    if not t or len(t) > 6:
        return False
    if any(ch in t for ch in ["=", "/", "^", "-", ".", ":", " "]):
        return False
    if t.endswith("USDT") or t.endswith("USDC") or t.endswith("BUSD"):
        return False
    return t.isalpha()


def is_excluded_sector(stock: dict) -> bool:
    sector = str(stock.get("sector", "")).lower()
    industry = str(stock.get("industry", "")).lower()
    return any(kw in sector or kw in industry for kw in EXCLUDED_SECTOR_KEYWORDS)


def get_session_min_volume(session_key: str) -> float:
    env_map = {
        "Pre-Market": ("RADAR_MIN_VOL_PRE", 1000.0),
        "Main Session": ("RADAR_MIN_VOL_MAIN", 10000.0),
        "Post-Market": ("RADAR_MIN_VOL_POST", 5000.0),
    }
    env_name, default_val = env_map.get(session_key, ("RADAR_MIN_VOL_MAIN", 10000.0))
    parsed = to_float(os.getenv(env_name))
    return parsed if parsed is not None and parsed >= 0 else default_val


def get_market_session_and_name(now_ny: Optional[datetime] = None) -> Tuple[Optional[str], Optional[str]]:
    current_ny = now_ny.astimezone(NY_TZ) if now_ny else datetime.now(NY_TZ)
    if current_ny.weekday() >= 5:
        return None, None
    current_time = current_ny.time()
    for s_key, s_title, s_start, s_end in SESSION_WINDOWS:
        if s_start <= current_time < s_end:
            return s_key, s_title
    return None, None


# ---------------------------------------------------------------------------
# الحالة
# ---------------------------------------------------------------------------
def load_state() -> dict:
    global _state
    today_ny = datetime.now(NY_TZ).strftime("%Y-%m-%d")
    default_state = {
        "date": today_ny,
        "last_summary_tickers": {},
        "was_open": False,
        "last_open_session": None,
        "tg_offset": 0,
        "fast_alerted": {},
    }
    if not os.path.exists(STATE_FILE):
        _state = default_state
        return _state
    try:
        with open(STATE_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        if data.get("date") != today_ny:
            default_state["was_open"] = bool(data.get("was_open", False))
            default_state["tg_offset"] = data.get("tg_offset", 0)
            _state = default_state
            return _state
        raw_summary = data.get("last_summary_tickers", {})
        summary_map = raw_summary if isinstance(raw_summary, dict) else {}
        _state = {
            "date": today_ny,
            "last_summary_tickers": summary_map,
            "was_open": bool(data.get("was_open", False)),
            "last_open_session": data.get("last_open_session"),
            "tg_offset": data.get("tg_offset", 0),
            "fast_alerted": data.get("fast_alerted", {}),
        }
        return _state
    except Exception as e:
        print(f"⚠️ تعذر قراءة ملف الحالة {STATE_FILE}: {e}")
        _state = default_state
        return _state


def save_state(state: dict) -> None:
    try:
        with open(STATE_FILE, "w", encoding="utf-8") as f:
            json.dump(state, f, ensure_ascii=False, indent=2)
    except Exception as e:
        print(f"⚠️ تعذر حفظ ملف الحالة {STATE_FILE}: {e}")


# ---------------------------------------------------------------------------
# تلغرام
# ---------------------------------------------------------------------------
def send_telegram_message(message: str, parse_mode: str = "HTML") -> bool:
    if not BOT_TOKEN or not CHAT_ID:
        print("❌ خطأ: لم يتم العثور على إعدادات BOT_TOKEN أو CHAT_ID.")
        return False
    url = f"https://api.telegram.org/bot{BOT_TOKEN}/sendMessage"
    payload = {
        "chat_id": CHAT_ID,
        "text": message,
        "parse_mode": parse_mode,
        "disable_web_page_preview": True,
    }
    try:
        response = requests.post(url, json=payload, timeout=15)
        if response.status_code != 200:
            print(f"❌ فشل إرسال رسالة التلغرام: {response.text[:200]}")
            return False
        return True
    except Exception as e:
        print(f"❌ خطأ أثناء الاتصال بالتلغرام: {e}")
        return False


def _send_long(lines):
    chunk = ""
    for line in lines:
        if len(chunk) + len(line) > 3800:
            send_telegram_message(chunk)
            chunk = ""
        chunk += line + "\n"
    if chunk.strip():
        send_telegram_message(chunk)


# ---------------------------------------------------------------------------
# مترجم عربي
# ---------------------------------------------------------------------------
def _has_arabic(text):
    return bool(re.search(r"[\u0600-\u06FF]", str(text or "")))


def _translate_ar(text):
    text = str(text or "").strip()
    if not text or text in {"لايوجد", "لا يوجد خبر جديد اليوم"} or _has_arabic(text):
        return text or "لا يوجد خبر جديد اليوم"
    if text in _tr_cache:
        return _tr_cache[text]
    try:
        r = net.get(
            "https://translate.googleapis.com/translate_a/single",
            params={"client": "gtx", "sl": "auto", "tl": "ar", "dt": "t", "q": text},
            timeout=10,
        )
        if r.status_code == 200:
            data = r.json()
            translated = "".join(seg[0] for seg in (data[0] or []) if seg and seg[0]).strip()
            if translated:
                _tr_cache[text] = translated
                return translated
    except Exception as exc:
        print(f"⚠️ تعذر الترجمة: {type(exc).__name__}")
    return text


# ---------------------------------------------------------------------------
# SEC helpers
# ---------------------------------------------------------------------------
def get_sec_cik_only(ticker: str) -> Optional[str]:
    t = ticker.upper().replace(".", "-")
    if t in _cik_cache:
        return _cik_cache[t]
    try:
        r = net.get("https://www.sec.gov/files/company_tickers.json", headers=SEC_HEADERS, timeout=15)
        if r.status_code != 200:
            return None
        data = r.json()
        for item in data.values():
            if str(item.get("ticker", "")).upper() == t:
                cik = str(item.get("cik_str", "")).zfill(10)
                _cik_cache[t] = cik
                return cik
    except Exception as e:
        print(f"⚠️ CIK lookup: {e}")
    return None


def fetch_sec_filings(ticker: str, cik: str = None, lookback_days: int = 180) -> dict:
    if not cik:
        cik = get_sec_cik_only(ticker)
    if not cik:
        return {"filings": [], "dilution_flags": []}
    try:
        r = net.get(f"https://data.sec.gov/submissions/CIK{cik}.json", headers=SEC_HEADERS, timeout=20)
        if r.status_code != 200:
            return {"filings": [], "dilution_flags": []}
        sub = r.json()
        recent = sub.get("filings", {}).get("recent", {})
        forms = recent.get("form", [])
        dates = recent.get("filingDate", [])
        accessions = recent.get("accessionNumber", [])
        primary_docs = recent.get("primaryDocument", [])
        descriptions = recent.get("primaryDocDescription", [])

        filings = []
        dilution_flags = []
        cutoff = (datetime.now() - timedelta(days=lookback_days)).strftime("%Y-%m-%d")
        dilution_forms = {"S-1", "S-3", "S-3ASR", "424B", "424B2", "424B3", "424B4", "424B5", "F-1", "F-3", "POS AM", "424B1"}

        for i in range(min(len(forms), 80)):
            form = str(forms[i]).upper()
            dt = dates[i] if i < len(dates) else ""
            if dt < cutoff:
                continue
            acc = accessions[i].replace("-", "") if i < len(accessions) else ""
            doc = primary_docs[i] if i < len(primary_docs) else ""
            label = descriptions[i] if i < len(descriptions) else form
            url = f"https://www.sec.gov/Archives/edgar/data/{int(cik)}/{acc}/{doc}" if acc and doc else ""
            row = {"form": form, "date": dt, "label": label, "url": url}
            filings.append(row)
            if any(form.startswith(df) for df in dilution_forms):
                dilution_flags.append(row)

        return {"filings": filings, "dilution_flags": dilution_flags}
    except Exception as e:
        print(f"⚠️ SEC filings: {e}")
        return {"filings": [], "dilution_flags": []}


def fetch_recent_reverse_split(ticker: str) -> Optional[dict]:
    """يرجع أحدث تقسيم عكسي (إن وجد خلال آخر سنة) + عدد مرات التقسيم العكسي تاريخياً."""
    try:
        tk = yf.Ticker(ticker)
        actions = tk.actions
        if actions is None or actions.empty:
            return None

        # كل التقسيمات (قيمة غير صفر)
        all_splits = actions[actions["Stock Splits"] != 0]
        if all_splits.empty:
            return None

        # التقسيمات العكسية فقط (نسبة < 1)
        reverse_splits = all_splits[all_splits["Stock Splits"] < 1]
        reverse_count = len(reverse_splits)

        if reverse_splits.empty:
            return None

        last = reverse_splits.iloc[-1]
        ratio = float(last["Stock Splits"])
        date = last.name
        if hasattr(date, "to_pydatetime"):
            date = date.to_pydatetime()
        elif hasattr(date, "date"):
            pass
        else:
            date = pd.to_datetime(date)

        days_ago = (datetime.now(timezone.utc).date() - date.date()).days

        # تنسيق مثل: دمج 4 سهم في 1
        inv = int(round(1 / ratio)) if ratio > 0 else 0
        if inv >= 2:
            ratio_text = f"دمج {inv} سهم في 1"
        else:
            ratio_text = f"تقسيم عكسي 1:{inv}"

        return {
            "ratio_text": ratio_text,
            "date_str": date.strftime("%d/%m/%Y"),
            "days_ago": days_ago,
            "reverse_count": reverse_count,
            "is_recent": days_ago <= 180,
        }
    except Exception as e:
        print(f"⚠️ reverse split {ticker}: {type(e).__name__}")
        return None


def fetch_stock_news(ticker: str) -> str:
    try:
        tk = yf.Ticker(ticker)
        news = tk.news or []
        if not news:
            return "لا يوجد خبر جديد اليوم"
        item = news[0]
        content = item.get("content") or item
        title = (content.get("title") or "").strip()
        return title or "لا يوجد خبر جديد اليوم"
    except Exception:
        return "لا يوجد خبر جديد اليوم"


# ---------------------------------------------------------------------------
# تحليل فني وخطة التداول (من الكود الأصلي)
# ---------------------------------------------------------------------------
def _pct(now, then):
    return f"{(now - then) / then * 100:+.1f}%" if then else "غير متاح"


def _fmt_p(val):
    if val is None:
        return "غير متاح"
    return f"${val:.4f}" if val < 1 else f"${val:.2f}"


def _zones(daily, price):
    h, l, c = daily["High"], daily["Low"], daily["Close"].shift()
    tr = (h - l).combine((h - c).abs(), max).combine((l - c).abs(), max)
    atr = float(tr.tail(14).mean())
    band = atr * 0.25
    pivots = []
    for i in range(3, len(daily) - 3):
        if l.iloc[i] == l.iloc[i - 3:i + 4].min():
            pivots.append(float(l.iloc[i]))
        if h.iloc[i] == h.iloc[i - 3:i + 4].max():
            pivots.append(float(h.iloc[i]))

    def pick(levels):
        out = []
        for x in levels:
            if all(abs(x - y) > band * 2 for y in out):
                out.append(x)
        return [(max(x - band, 0), x + band) for x in out[:2]]

    demand = pick(sorted((x for x in pivots if x < price), reverse=True))
    supply = pick(sorted(x for x in pivots if x > price))
    return demand, supply, atr


def _build_trade_plan(daily, minute, price, demand, supply, atr):
    atr = atr if (atr and atr > 0) else price * 0.04

    if len(demand) >= 2:
        sup_1 = round((demand[0][0] + demand[0][1]) / 2, 2)
        sup_strong = round((demand[1][0] + demand[1][1]) / 2, 2)
    elif len(demand) == 1:
        sup_1 = round((demand[0][0] + demand[0][1]) / 2, 2)
        sup_strong = round(max(sup_1 - atr * 1.2, daily["Low"].tail(30).min()), 2)
    else:
        sup_1 = round(max(price - atr * 0.8, daily["Low"].tail(10).min()), 2)
        sup_strong = round(max(price - atr * 1.8, daily["Low"].tail(30).min()), 2)

    recent_high = float(daily["High"].tail(10).max())
    if len(minute) > 0:
        recent_high = max(recent_high, float(minute["High"].max()))
    if supply:
        breakout = round(supply[0][1], 2)
    else:
        breakout = round(max(recent_high, price * 1.015), 2)

    base = max(price, breakout)
    t1 = round(base + atr * 1.0, 2)
    t2 = round(base + atr * 2.0, 2)
    t3 = round(base + atr * 3.2, 2)
    t4 = round(base + atr * 4.5, 2)
    t_ext = round(base + atr * 6.0, 2)

    stop_1 = round(max(sup_1 * 0.99, price - atr * 1.0), 2)
    stop_2 = round(max(sup_strong * 0.985, price - atr * 1.8), 2)
    stop_3 = round(max(sup_strong * 0.94, price - atr * 2.7), 2)

    if stop_1 >= price:
        stop_1 = round(price * 0.96, 2)
    if stop_2 >= stop_1:
        stop_2 = round(stop_1 * 0.96, 2)
    if stop_3 >= stop_2:
        stop_3 = round(stop_2 * 0.95, 2)

    return {
        "sup_1": sup_1, "sup_strong": sup_strong, "breakout": breakout,
        "t1": t1, "t2": t2, "t3": t3, "t4": t4, "t_ext": t_ext,
        "stop_1": stop_1, "stop_2": stop_2, "stop_3": stop_3,
    }


def _detect_gaps(daily, hourly):
    gaps = []
    if len(daily) >= 3:
        for i in range(max(1, len(daily) - 15), len(daily)):
            prev_h = float(daily["High"].iloc[i - 1])
            prev_l = float(daily["Low"].iloc[i - 1])
            cur_l = float(daily["Low"].iloc[i])
            cur_h = float(daily["High"].iloc[i])
            dt = daily.index[i].strftime("%Y-%m-%d")
            if cur_l > prev_h * 1.005:
                gaps.append(f"فجوة صاعدة يومية ({dt}): {_fmt_p(prev_h)} - {_fmt_p(cur_l)}")
            elif cur_h < prev_l * 0.995:
                gaps.append(f"فجوة هابطة يومية ({dt}): {_fmt_p(cur_h)} - {_fmt_p(prev_l)}")

    if hourly is not None and len(hourly) >= 3:
        for i in range(max(1, len(hourly) - 20), len(hourly)):
            prev_h = float(hourly["High"].iloc[i - 1])
            prev_l = float(hourly["Low"].iloc[i - 1])
            cur_l = float(hourly["Low"].iloc[i])
            cur_h = float(hourly["High"].iloc[i])
            if cur_l > prev_h * 1.006:
                gaps.append(f"فجوة صاعدة (1H): {_fmt_p(prev_h)} - {_fmt_p(cur_l)}")
                break
            elif cur_h < prev_l * 0.994:
                gaps.append(f"فجوة هابطة (1H): {_fmt_p(cur_h)} - {_fmt_p(prev_l)}")
                break

    return gaps[-3:] if gaps else ["لا توجد فجوات سعرية واضحة على الفريمات المفحوصة"]


def _get_insider_and_sec_details(ticker):
    cik = get_sec_cik_only(ticker)
    if not cik:
        return {
            "insiders": ["• غير متاح (لا يوجد رقم CIK مسجل في SEC)"],
            "filings": ["• لا توجد إفصاحات متاحة"],
            "dilution": "غير متاح",
        }
    sec = fetch_sec_filings(ticker, cik=cik, lookback_days=180)
    filings = sec.get("filings") or []
    flags = sec.get("dilution_flags") or []

    insiders = []
    recent_forms = []
    for row in filings:
        form = str(row.get("form", "")).upper()
        dt = row.get("date", "")
        label = row.get("label", "")
        url = row.get("url", "")
        title = f"{form} · {dt} · {label}"
        link = f'<a href="{url}">{html.escape(title)}</a>' if url else html.escape(title)
        if form in {"4", "4/A", "3", "5", "144"}:
            insiders.append(f"• {link}")
        if len(recent_forms) < 4:
            recent_forms.append(f"• {link}")

    if not insiders:
        insiders = ["• لا توجد صفقات مطلعين (Form 4 / 144) مسجلة خلال آخر 6 أشهر"]

    if flags:
        flag_titles = [f"{r['form']} ({r['date']})" for r in flags[:3]]
        dilution = "⚠️ توجد نماذج تسجيل/إصدار أوراق مالية حديثة: " + " ، ".join(flag_titles)
    else:
        dilution = "✅ لم يُعثر على نماذج طرح أو تسجيل أوراق مالية/ورنتس حديثة"

    return {
        "insiders": insiders[:3],
        "filings": recent_forms or ["• لا توجد إفصاحات حديثة"],
        "dilution": dilution,
    }


def _news_arabic(tk, daily, ticker):
    out = []
    seen_titles = set()
    for item in (tk.news or [])[:4]:
        content = item.get("content") or item
        title = (content.get("title") or "").strip()
        if not title or title.lower() in seen_titles:
            continue
        seen_titles.add(title.lower())
        try:
            if content.get("pubDate"):
                when = datetime.fromisoformat(content["pubDate"].replace("Z", "+00:00"))
            else:
                when = datetime.fromtimestamp(item["providerPublishTime"], timezone.utc)
            when = when.astimezone(NY_TZ)
        except Exception:
            when = None

        reaction = ""
        if when:
            after = [i for i, d in enumerate(daily.index)
                     if d.date() > when.date() or (d.date() == when.date() and when.hour < 9)]
            if after and after[0] > 0:
                base = float(daily["Close"].iloc[after[0] - 1])
                reaction = f" · الأثر {_pct(float(daily['Close'].iloc[-1]), base)}"

        ar_title = _translate_ar(title[:220])
        date_text = when.strftime("%Y-%m-%d") if when else "حديث"
        out.append(f"• {html.escape(ar_title)} ({date_text}{reaction})")

    try:
        fv_news = fetch_stock_news(ticker)
        if fv_news and fv_news != "لا يوجد خبر جديد اليوم":
            fv_ar = _translate_ar(fv_news)
            out.insert(0, f"• {html.escape(fv_ar)} (خبر اليوم)")
    except Exception:
        pass

    return out[:4]


def _chart(ticker, daily, demand, supply):
    data = daily.tail(126)
    fig, ax = plt.subplots(figsize=(10, 6), dpi=130)
    for x, (_, r) in enumerate(data.iterrows()):
        color = "#22c55e" if r["Close"] >= r["Open"] else "#ef4444"
        ax.vlines(x, r["Low"], r["High"], color=color, linewidth=1)
        ax.vlines(x, min(r["Open"], r["Close"]), max(r["Open"], r["Close"]),
                  color=color, linewidth=4)
    for zones, color, label in ((demand, "#22c55e", "Demand"), (supply, "#ef4444", "Supply")):
        for i, (low, high) in enumerate(zones):
            ax.axhspan(low, high, color=color, alpha=0.18, label=label if i == 0 else None)
    step = max(len(data) // 6, 1)
    ax.set_xticks(range(0, len(data), step))
    ax.set_xticklabels([d.strftime("%d %b") for d in data.index[::step]])
    ax.set_title(f"{ticker} - Daily (6M)")
    if demand or supply:
        ax.legend(loc="upper left")
    buffer = io.BytesIO()
    fig.savefig(buffer, format="png", bbox_inches="tight")
    plt.close(fig)
    return buffer.getvalue()


def _ai_reading_with_search(ticker, facts):
    if not (ENABLE_AI_ANALYSIS and GEMINI_API_KEY):
        return None
    prompt = (
        f"أنت محلل أسهم أمريكية خبير. حلل السهم {ticker} باللغة العربية في 6 إلى 9 أسطر مركزة "
        "اعتماداً على البيانات المرفقة أدناه ونتائج بحث جوجل الحية فقط. "
        "ابحث في جوجل عن أحدث أخبار السهم، المحفزات القادمة (Forward Catalysts / Earnings / Guidance)، "
        "وأي إصدارات أو تمويل أو إدراجات أخرى في البورصات. "
        "لا تخترع أرقاماً سعرية من عندك والتزم بالمستويات المذكورة في البيانات. "
        "اذكر في النهاية أنها قراءة تحليلية وليست توصية استثمارية.\n\n" + facts
    )
    config = {"temperature": 0.2, "maxOutputTokens": 1000}
    if "2.5-flash" in GEMINI_MODEL:
        config["thinkingConfig"] = {"thinkingBudget": 0}
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{GEMINI_MODEL}:generateContent"
    headers = {"x-goog-api-key": GEMINI_API_KEY}
    for use_search in (True, False):
        payload = {
            "contents": [{"parts": [{"text": prompt}]}],
            "generationConfig": config,
        }
        if use_search:
            payload["tools"] = [{"google_search": {}}]
        try:
            r = net.post(url, headers=headers, json=payload, timeout=30)
            if r.status_code != 200:
                continue
            candidates = r.json().get("candidates") or []
            if not candidates:
                continue
            parts = (candidates[0].get("content") or {}).get("parts") or []
            text = "\n".join(p.get("text", "") for p in parts if p.get("text")).strip()
            if text:
                return html.escape(text)
        except Exception as exc:
            print(f"⚠️ Gemini ({'search' if use_search else 'base'}): {type(exc).__name__}")
    return None


# ---------------------------------------------------------------------------
# التقرير الشامل
# ---------------------------------------------------------------------------
def send_report(ticker: str):
    ticker = ticker.upper().replace(".", "-")
    send_telegram_message(f"⏳ جاري إعداد التقرير الشامل لـ <b>{html.escape(ticker)}</b>…")
    try:
        tk = yf.Ticker(ticker)
        daily = tk.history(period="1y", interval="1d", auto_adjust=False)
        daily = daily.dropna(subset=["Close"])
        if len(daily) < 2:
            send_telegram_message(f"❌ لا توجد بيانات كافية لـ {ticker}")
            return

        minute = tk.history(period="1d", interval="1m", prepost=True, auto_adjust=False)
        hourly = tk.history(period="1mo", interval="1h", prepost=True, auto_adjust=False)
        close = daily["Close"]
        price = float(minute["Close"].dropna().iloc[-1]) if len(minute) else float(close.iloc[-1])
        today = datetime.now(NY_TZ).date()
        prev = float(close.iloc[-2] if daily.index[-1].date() == today else close.iloc[-1])

        try:
            info = tk.info or {}
        except Exception:
            info = {}

        company_name = info.get("shortName") or info.get("longName") or ticker
        country = info.get("country") or "غير متاح"
        exchange = info.get("exchange") or info.get("fullExchangeName") or "غير متاح"
        sector = info.get("sector") or "غير متاح"
        industry = info.get("industry") or "غير متاح"
        beta_raw = info.get("beta")
        beta_str = f"{float(beta_raw):+.2f}" if beta_raw is not None else "غير متاح"

        summary_en = (info.get("longBusinessSummary") or "").strip()
        if summary_en:
            short_en = summary_en[:320].rsplit(" ", 1)[0] + ("..." if len(summary_en) > 320 else "")
            summary_ar = _translate_ar(short_en)
        else:
            summary_ar = "لا يتوفر وصف مفصل لنشاط الشركة."

        f_val = to_float(info.get("floatShares"))
        f_valid = f_val is not None and not math.isnan(f_val) and f_val > 0
        float_str = f"{int(f_val):,}" if f_valid else "غير متاح"

        demand, supply, atr = _zones(daily, price)
        plan = _build_trade_plan(daily, minute, price, demand, supply, atr)
        gaps = _detect_gaps(daily, hourly)
        sec_details = _get_insider_and_sec_details(ticker)
        news_lines = _news_arabic(tk, daily, ticker)
        recent_split = fetch_recent_reverse_split(ticker)

        sections = [
            f"📊 <b>تقرير السهم الشامل · {html.escape(ticker)}</b> ({html.escape(company_name)})",
            f"💵 السعر اللحظي/الممتد: <code>{_fmt_p(price)}</code> · الحركة: <code>{_pct(price, prev)}</code>",
            f"📈 حجم آخر جلسة ({daily.index[-1]:%Y-%m-%d}): <code>{int(daily['Volume'].iloc[-1]):,}</code>"
            f" · متوسط 20 يوماً: <code>{int(daily['Volume'].tail(20).mean()):,}</code>",
        ]

        perf = []
        if len(minute):
            older = minute[minute.index <= minute.index[-1] - timedelta(hours=1)]
            if len(older):
                perf.append(f"ساعة {_pct(price, float(older['Close'].iloc[-1]))}")
        for label, bars in (("يوم", 1), ("أسبوع", 5), ("شهر", 21),
                            ("3 أشهر", 63), ("6 أشهر", 126), ("سنة", 250)):
            if label == "يوم":
                perf.append(f"يوم {_pct(price, prev)}")
            elif len(close) > bars:
                perf.append(f"{label} {_pct(price, float(close.iloc[-1 - bars]))}")
        sections.append("⏱️ الأداء: " + " · ".join(perf))

        sections.extend([
            "\n📋 <b>خطة الدخول والأهداف (حسابية):</b>",
            f"🛡️ الدخول من الدعم: <code>{_fmt_p(plan['sup_1'])}</code> · "
            f"الدعم القوي: <code>{_fmt_p(plan['sup_strong'])}</code>",
            f"📍 أو الاختراق أعلى: <code>{_fmt_p(plan['breakout'])}</code>",
            f"🎯 هدف أول: <code>{_fmt_p(plan['t1'])}</code> · "
            f"هدف ثاني: <code>{_fmt_p(plan['t2'])}</code>",
            f"🎯 هدف ثالث: <code>{_fmt_p(plan['t3'])}</code> · "
            f"هدف رابع: <code>{_fmt_p(plan['t4'])}</code>",
            f"🟢 <b>وقد يصل إلى:</b> <code>{_fmt_p(plan['t_ext'])}</code>",
            f"⛔ <b>وقف الخسارة:</b> أولي <code>{_fmt_p(plan['stop_1'])}</code> · "
            f"ثاني <code>{_fmt_p(plan['stop_2'])}</code> · "
            f"دموي <code>{_fmt_p(plan['stop_3'])}</code>",
        ])

        fmt_z = lambda z: " | ".join(f"{_fmt_p(a)}-{_fmt_p(b)}" for a, b in z) or "لا توجد"
        sections.extend([
            "\n🧭 <b>مناطق السيولة وسلوك السعر:</b>",
            f"🟢 مناطق الطلب: <code>{fmt_z(demand)}</code>",
            f"🔴 مناطق العرض: <code>{fmt_z(supply)}</code>",
            f"📌 أعلى/أدنى سنة: <code>{_fmt_p(daily['High'].max())}</code> / "
            f"<code>{_fmt_p(daily['Low'].min())}</code>",
            "🕳️ <b>فحص الفجوات السعرية (Gaps):</b>",
        ])
        sections.extend(f"• {html.escape(g)}" for g in gaps)

        if recent_split:
            is_recent = recent_split.get("is_recent", False)
            title = "تحذير: تقسيم عكسي حديث" if is_recent else "معلومة: تقسيم عكسي سابق"
            count = recent_split.get("reverse_count", 1)
            sections.extend([
                f"\n🔴 <b>{title}</b>",
                f"📊 {html.escape(recent_split['ratio_text'])}",
                f"📅 تاريخ التقسيم: <code>{recent_split['date_str']}</code>",
                f"⏳ عدد الأيام منذ التقسيم: <code>{recent_split['days_ago']}</code>",
                f"🔁 عدد مرات التقسيم العكسي: <code>{count}</code>",
            ])

        sections.extend([
            "\n🏢 <b>بطاقة الشركة:</b>",
            f"📝 النشاط: {html.escape(summary_ar)}",
            f"🌍 الدولة: <code>{html.escape(str(country))}</code> · "
            f"🏛️ البورصة الرئيسية: <code>{html.escape(str(exchange))}</code>",
            f"🏭 القطاع: <code>{html.escape(str(sector))}</code> · "
            f"🏷️ الصناعة: <code>{html.escape(str(industry))}</code>",
            f"⚡ معامل بيتا (Beta): <code>{beta_str}</code> · "
            f"🌊 الفلوت: <code>{float_str}</code>",
        ])

        sections.extend([
            "\n🏛️ <b>SEC – التخفيف والإصدارات وصفقات المطلعين:</b>",
            html.escape(sec_details["dilution"]),
            "👔 <b>رادار صفقات المطلعين (Insider Trading):</b>",
        ])
        sections.extend(sec_details["insiders"])
        sections.append("📄 <b>أحدث نماذج الإفصاح (SEC Filings):</b>")
        sections.extend(sec_details["filings"])

        sections.append("\n📰 <b>آخر الأخبار (مترجمة للعربية):</b>")
        sections.extend(news_lines or ["• لا توجد أخبار حديثة متاحة"])

        # حجم التداول غير المعتاد
        avg_vol_20 = float(daily["Volume"].tail(20).mean()) if len(daily) >= 20 else 0
        today_vol = float(daily["Volume"].iloc[-1])
        rel_vol = (today_vol / avg_vol_20) if avg_vol_20 > 0 else 0
        if rel_vol >= 3:
            vol_status = f"🔥 حجم غير معتاد جداً ({rel_vol:.1f}x المتوسط)"
        elif rel_vol >= 1.8:
            vol_status = f"📈 حجم مرتفع ({rel_vol:.1f}x المتوسط)"
        elif rel_vol <= 0.5:
            vol_status = f"📉 حجم ضعيف ({rel_vol:.1f}x المتوسط)"
        else:
            vol_status = f"حجم طبيعي ({rel_vol:.1f}x المتوسط)"

        # سبب تحرك اليوم
        day_chg = (price - prev) / prev * 100 if prev else 0
        if abs(day_chg) < 1.5:
            move_reason = "حركة محدودة اليوم، لا يوجد محفز سعري واضح من البيانات المتاحة."
        elif day_chg > 0:
            move_reason = f"ارتفاع اليوم بنسبة {day_chg:+.1f}%. "
            if news_lines:
                move_reason += "أقرب خبر مرتبط: " + re.sub(r"<[^>]+>", "", news_lines[0])[:120]
            else:
                move_reason += "لم يُعثر على خبر مباشر يفسر الارتفاع من المصادر المتاحة."
        else:
            move_reason = f"هبوط اليوم بنسبة {day_chg:+.1f}%. "
            if news_lines:
                move_reason += "أقرب خبر مرتبط: " + re.sub(r"<[^>]+>", "", news_lines[0])[:120]
            else:
                move_reason += "لم يُعثر على خبر مباشر يفسر الهبوط من المصادر المتاحة."

        # التوافق الشرعي (فحص أولي بسيط حسب القطاع)
        haram_keywords = ["bank", "insurance", "alcohol", "gambling", "casino", "tobacco", "weapon", "defense", "interest", "lending"]
        sector_l = str(sector).lower()
        industry_l = str(industry).lower()
        if any(k in sector_l or k in industry_l for k in haram_keywords):
            sharia = "⚠️ يحتاج فحص شرعي (القطاع/الصناعة قد تحتوي أنشطة غير متوافقة)"
        else:
            sharia = "✅ لا يوجد مؤشر أولي على نشاط محرم واضح من القطاع والصناعة (يُفضل الرجوع لهيئة شرعية)"

        # مؤشر CVDD مطور (Cumulative Volume Delta + كشف انحراف بسيط)
        try:
            lookback = min(30, len(daily))
            recent = daily.tail(lookback).copy()
            deltas = []
            cvd_vals = []
            running = 0.0
            for _, row in recent.iterrows():
                # تقريب Volume Delta: الحجم موجب إذا صعدت الشمعة، سالب إذا هبطت
                d = float(row["Volume"]) if row["Close"] >= row["Open"] else -float(row["Volume"])
                deltas.append(d)
                running += d
                cvd_vals.append(running)

            cvd = cvd_vals[-1]
            cvd_str = f"{cvd/1e6:+.1f}M" if abs(cvd) >= 1e6 else f"{cvd/1e3:+.0f}K"

            # اتجاه CVD خلال آخر 5 أيام مقابل أول 5 أيام من الفترة
            if len(cvd_vals) >= 10:
                early_cvd = cvd_vals[4]
                late_cvd = cvd_vals[-1]
                cvd_trend = "صاعد" if late_cvd > early_cvd else "هابط"
            else:
                cvd_trend = "صاعد" if cvd > 0 else "هابط"

            # كشف انحراف بسيط (آخر 10 أيام)
            div_text = ""
            if len(recent) >= 10:
                price_slice = recent["Close"].tail(10)
                cvd_slice = cvd_vals[-10:]
                price_higher_high = price_slice.iloc[-1] > price_slice.iloc[:5].max()
                price_lower_low = price_slice.iloc[-1] < price_slice.iloc[:5].min()
                cvd_higher_high = cvd_slice[-1] > max(cvd_slice[:5])
                cvd_lower_low = cvd_slice[-1] < min(cvd_slice[:5])

                if price_higher_high and not cvd_higher_high:
                    div_text = " · ⚠️ انحراف سلبي (السعر أعلى بينما CVD لم يؤكد)"
                elif price_lower_low and not cvd_lower_low:
                    div_text = " · ✅ انحراف إيجابي (السعر أدنى بينما CVD أقوى)"

            if cvd > 0:
                cvd_note = f"إيجابي ({cvd_str}) · الاتجاه {cvd_trend}{div_text}"
            else:
                cvd_note = f"سلبي ({cvd_str}) · الاتجاه {cvd_trend}{div_text}"
        except Exception:
            cvd_note = "غير متاح"

        sections.extend([
            f"\n📊 <b>حجم التداول:</b> {vol_status}",
            f"📌 <b>سبب تحرك اليوم:</b> {html.escape(move_reason)}",
            f"🕌 <b>التوافق الشرعي (أولي):</b> {sharia}",
            f"📉 <b>مؤشر CVDD:</b> {cvd_note}",
        ])

        facts = re.sub(r"<[^>]+>", "", "\n".join(sections))
        reading = _ai_reading_with_search(ticker, facts)
        sections.extend([
            "\n🤖 <b>قراءة المحفزات والسيناريوهات (Google Search + AI):</b>",
            reading or "غير متاحة حالياً (الأرقام أعلاه مستخرجة مباشرة من بيانات السوق وSEC).",
        ])

        _send_long(sections)

        try:
            net.post(
                f"https://api.telegram.org/bot{BOT_TOKEN}/sendPhoto",
                data={"chat_id": CHAT_ID, "caption": f"📈 {ticker} · الشارت اليومي ومناطق العرض والطلب"},
                files={"photo": ("chart.png", _chart(ticker, daily, demand, supply), "image/png")},
                timeout=30,
            ).raise_for_status()
        except Exception as exc:
            print(f"⚠️ شارت {ticker}: {type(exc).__name__}")
    except Exception as exc:
        print(f"⚠️ تقرير {ticker}: {exc}")
        send_telegram_message(f"❌ تعذر إعداد تقرير {ticker}")


# ---------------------------------------------------------------------------
# أوامر التلغرام (يعمل 24/7)
# ---------------------------------------------------------------------------
def check_commands():
    if not BOT_TOKEN or not CHAT_ID or _state is None:
        return
    try:
        r = net.get(
            f"https://api.telegram.org/bot{BOT_TOKEN}/getUpdates",
            params={"offset": _state.get("tg_offset", 0), "timeout": 0},
            timeout=8,
        )
        updates = r.json().get("result") or []
    except Exception as e:
        print(f"⚠️ getUpdates: {type(e).__name__}")
        return

    for update in updates:
        _state["tg_offset"] = update["update_id"] + 1
        msg = update.get("message") or update.get("channel_post") or {}
        chat = msg.get("chat") or {}
        if CHAT_ID not in (str(chat.get("id")), "@" + str(chat.get("username") or "")):
            continue
        if time.time() - msg.get("date", 0) > 600:
            continue
        text = (msg.get("text") or "").strip()
        match = re.fullmatch(
            r"(?:/report(?:@\w+)?\s+)?\$?([A-Za-z]{1,5}(?:[.-][A-Za-z])?)",
            text,
        )
        if match:
            save_state(_state)
            send_report(match.group(1).upper().replace(".", "-"))


# ---------------------------------------------------------------------------
# Finviz Top Gainers (الكود الأساسي كما هو)
# ---------------------------------------------------------------------------
class FinvizRowsParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.rows: List[dict] = []
        self.current_row: Optional[dict] = None
        self.cell_id: Optional[str] = None
        self.cell_depth = 0
        self.cell_text: List[str] = []

    def handle_starttag(self, tag, attrs):
        if tag != "div":
            return
        a = dict(attrs)
        if self.cell_id is not None:
            self.cell_depth += 1
            return
        if "data-row-key" in a:
            self.current_row = {"row_key": a["data-row-key"]}
            self.rows.append(self.current_row)
        elif self.current_row is not None and "data-column-id" in a:
            self.cell_id = a["data-column-id"]
            self.cell_depth = 1
            self.cell_text = []

    def handle_endtag(self, tag):
        if tag != "div" or self.cell_id is None:
            return
        self.cell_depth -= 1
        if self.cell_depth == 0:
            self.current_row[self.cell_id] = "".join(self.cell_text).strip()
            self.cell_id = None

    def handle_data(self, data):
        if self.cell_id is not None:
            self.cell_text.append(data)


def fetch_finviz_signal(signal: str, limit: int = 40) -> List[dict]:
    rows: List[dict] = []
    seen_keys = set()
    offsets = [1, 21] if limit > 20 else [1]
    for start_row in offsets:
        if len(rows) >= limit:
            break
        url = f"https://finviz.com/screener.ashx?v=111&s={signal}&r={start_row}"
        time.sleep(random.uniform(1.5, 3.0))
        res = finviz_session.get(url, timeout=20)
        res.raise_for_status()
        parser = FinvizRowsParser()
        parser.feed(res.text)
        if not parser.rows:
            break
        for row in parser.rows:
            key = str(row.get("row_key", "")).strip().upper()
            if not key or key in seen_keys or not is_us_stock_ticker(key):
                continue
            seen_keys.add(key)
            row["row_key"] = key
            rows.append(row)
            if len(rows) >= limit:
                break
    return rows[:limit]


def is_stock_eligible(stock: dict, session_key: str, positive_only: bool = False,
                      skip_tickers: Optional[Set[str]] = None) -> Optional[dict]:
    skip_tickers = skip_tickers or set()
    ticker = str(stock.get("row_key") or stock.get("ticker") or "").strip().upper()
    if not ticker or not is_us_stock_ticker(ticker) or ticker in skip_tickers:
        return None
    price = to_float(stock.get("price"))
    if price is None or price <= 0:
        return None
    min_volume = get_session_min_volume(session_key)
    volume = to_float(stock.get("volume"))
    if volume is None or volume < min_volume:
        return None
    if is_excluded_sector(stock):
        return None
    change_val = to_float(stock.get("change"))
    if positive_only and (change_val is None or change_val <= 0):
        return None
    change_str = str(stock.get("change", "0%")).strip()
    if change_val is not None and change_val > 0 and not change_str.startswith("+"):
        change_str = "+" + change_str
    return {
        "ticker": ticker,
        "price": price,
        "volume": volume,
        "volume_str": format_volume(stock.get("volume"), volume),
        "change": change_val if change_val is not None else 0.0,
        "change_str": change_str,
    }


def filter_signal_stocks(raw_stocks: List[dict], session_key: str, positive_only: bool = False,
                         skip_tickers: Optional[Set[str]] = None) -> List[dict]:
    valid = []
    for stock in raw_stocks:
        item = is_stock_eligible(stock, session_key, positive_only=positive_only, skip_tickers=skip_tickers)
        if item:
            valid.append(item)
    return valid


def fetch_all_signals() -> Dict[str, List[dict]]:
    signals = ["ta_topgainers"]
    data = {}
    for sig in signals:
        try:
            data[sig] = fetch_finviz_signal(sig, limit=TOP_LIST_LIMIT)
        except Exception as e:
            print(f"❌ خطأ في جلب إشارة {sig}: {e}")
            data[sig] = []
    return data


def build_summary_report(session_key: str, session_title: str,
                         signals_data: Dict[str, List[dict]], state: dict) -> Optional[str]:
    summary_by_session = state.setdefault("last_summary_tickers", {})
    last_summary_set = set(summary_by_session.get(session_key, []))
    gainers = filter_signal_stocks(signals_data.get("ta_topgainers", []), session_key, positive_only=True)
    if not gainers:
        return None
    gainers.sort(key=lambda x: x["change"], reverse=True)
    top_stocks = gainers[:TOP_LIST_LIMIT]
    time_sa = datetime.now(SA_TZ).strftime("%I:%M %p")
    current_tickers = [item["ticker"] for item in top_stocks]
    lines = [f"⏱️ <b>{html.escape(session_title)} · {time_sa}</b>"]
    for idx, item in enumerate(top_stocks, 1):
        t = item["ticker"]
        tv_url = f"https://www.tradingview.com/chart/?symbol={t}"
        ch_str = html.escape(item["change_str"])
        vol_str = html.escape(item["volume_str"])
        new_mark = " 🆕" if t not in last_summary_set else ""
        lines.append(f"{idx}. <a href='{tv_url}'>{t}</a> {ch_str} ${item['price']:.2f} V:{vol_str}{new_mark}")
    summary_by_session[session_key] = current_tickers
    return "\n".join(lines)


def seconds_to_next_session_start() -> Optional[float]:
    now_ny = datetime.now(NY_TZ)
    starts = [(s_start.hour, s_start.minute) for _, _, s_start, _ in SESSION_WINDOWS]
    for day_offset in range(0, 8):
        day = now_ny + timedelta(days=day_offset)
        if day.weekday() >= 5:
            continue
        for h, m in starts:
            cand = NY_TZ.localize(datetime(day.year, day.month, day.day, h, m))
            if cand > now_ny:
                return (cand - now_ny).total_seconds()
    return None


# ---------------------------------------------------------------------------
# الحلقة الرئيسية
# ---------------------------------------------------------------------------
def tick_commands():
    """فحص الأوامر بشكل دوري (حتى أثناء الانتظار)."""
    global _last_tick, _busy
    if _busy or time.time() - _last_tick < FAST_POLL_SECONDS:
        return
    _busy = True
    try:
        check_commands()
    except Exception as e:
        print(f"⚠️ أوامر: {e}")
    finally:
        _last_tick = time.time()
        _busy = False


def run_session_batch():
    print(f"🚀 تشغيل رادار الأسهم (قائمة + تقرير عند الطلب)...")
    if not BOT_TOKEN or not CHAT_ID:
        print("❌ يجب تعيين BOT_TOKEN و CHAT_ID")
        return

    start_time = time.time()
    state = load_state()
    last_session_key: Optional[str] = None
    next_tick = start_time

    try:
        while True:
            # دائماً نتحقق من الأوامر
            tick_commands()

            elapsed = time.time() - start_time
            if elapsed >= MAX_RUN_SECONDS:
                print("⏱️ تم الوصول للحد الزمني الآمن للدفعة الحالية.")
                break

            now_ny = datetime.now(NY_TZ)
            today_str = now_ny.strftime("%Y-%m-%d")
            if state.get("date") != today_str:
                state["date"] = today_str
                state["last_summary_tickers"] = {}

            session_key, session_title = get_market_session_and_name(now_ny)

            if session_key and session_title:
                session_changed = last_session_key is not None and session_key != last_session_key
                if not state.get("was_open") or session_changed:
                    send_telegram_message(f"🟢 <b>بدء رادار التداول الحركي لـ {html.escape(session_title)}</b>")
                    state["was_open"] = True
                    state["last_open_session"] = session_key

                if session_key != last_session_key:
                    next_tick = time.time()
                last_session_key = session_key

                try:
                    signals_data = fetch_all_signals()
                    report_message = build_summary_report(session_key, session_title, signals_data, state)
                    if report_message and send_telegram_message(report_message, parse_mode="HTML"):
                        print(f"✅ تم إرسال قائمة الـ {TOP_LIST_LIMIT} سهم لجلسة {session_key}.")
                    save_state(state)
                except Exception as e:
                    print(f"❌ خطأ في الدورة الحالية (سيستمر الرادار): {e}")

                now = time.time()
                next_tick += INTERVAL_SECONDS
                while next_tick <= now:
                    next_tick += INTERVAL_SECONDS

                wake_at = next_tick
                to_boundary = seconds_to_next_session_start()
                if to_boundary is not None:
                    wake_at = min(wake_at, now + to_boundary + 0.2)

                remaining_budget = MAX_RUN_SECONDS - (time.time() - start_time)
                if remaining_budget <= 0 or (wake_at - start_time) >= MAX_RUN_SECONDS:
                    print("⏱️ إيقاف الانتظار لتجاوز الحد الزمني للدفعة الحالية.")
                    break

                sleep_sec = max(0.0, min(wake_at - time.time(), remaining_budget))
                print(f"💤 التحديث القادم بعد {int(sleep_sec)} ثانية... (الأوامر تعمل)")
                # ننام على دفعات صغيرة لنستقبل الأوامر
                end_sleep = time.time() + sleep_sec
                while time.time() < end_sleep:
                    tick_commands()
                    time.sleep(min(2.0, end_sleep - time.time()))
            else:
                if state.get("was_open"):
                    send_telegram_message("🔴 انتهت فترات التداول بالكامل (إغلاق <b>السوق</b>). يتوقف الرادار الآن مؤقتاً...")
                    state["was_open"] = False
                    save_state(state)
                last_session_key = None

                to_next = seconds_to_next_session_start()
                if to_next is None:
                    print("🛑 لا توجد جلسة تداول قادمة قريبة.")
                    break

                remaining_budget = MAX_RUN_SECONDS - (time.time() - start_time)
                if remaining_budget <= 1.0:
                    print("🌙 السوق مغلق وانتهى وقت الدفعة الحالية.")
                    break

                sleep_sec = max(0.0, min(to_next + 0.5, remaining_budget))
                print(f"🌙 السوق مغلق حالياً؛ الانتظار لمدة {int(sleep_sec)} ثانية... (الأوامر تعمل)")
                end_sleep = time.time() + sleep_sec
                while time.time() < end_sleep:
                    tick_commands()
                    time.sleep(min(3.0, end_sleep - time.time()))
    finally:
        save_state(state)


if __name__ == "__main__":
    def stop(*_):
        raise KeyboardInterrupt
    signal.signal(signal.SIGTERM, stop)
    run_session_batch()
