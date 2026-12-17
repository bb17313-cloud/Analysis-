def _chart(ticker, daily, demand, supply, plan=None):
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
            if label == "Supply":
                mid = (low + high) / 2
                price_txt = f"${mid:.4f}" if mid < 1 else f"${mid:.2f}"
                ax.text(
                    len(data) - 0.5, mid, f" {price_txt}",
                    color="#b91c1c", fontsize=8, fontweight="bold",
                    va="center", ha="left"
                )

    # رسم خطوط وقف الخسارة (Stop Loss)
    if plan:
        stops = [
            (plan.get("stop_1"), "#f59e0b", "SL1 (أولي)"),
            (plan.get("stop_2"), "#ea580c", "SL2 (ثاني)"),
            (plan.get("stop_3"), "#991b1b", "SL3 (دموي)"),
        ]
        for s_val, s_color, s_label in stops:
            if s_val is not None:
                ax.axhline(s_val, color=s_color, linestyle="--", linewidth=1.1, alpha=0.85)
                s_txt = f"${s_val:.4f}" if s_val < 1 else f"${s_val:.2f}"
                ax.text(
                    len(data) - 0.5, s_val, f" {s_txt} ({s_label.split()[0]})",
                    color=s_color, fontsize=7.5, fontweight="bold",
                    va="center", ha="left"
                )

    ax.set_xlim(-1, len(data) + 10)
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
