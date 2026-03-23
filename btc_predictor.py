"""
BTC Price Predictor — Desktop App
Layout: 3 columns — Inputs | Forecast + Heatmap | Charts
Timer: 4-cycle (15m, 30m, 45m, 60m) then restarts
Dark mode default, light mode toggle
"""

import tkinter as tk
from tkinter import ttk, font as tkfont
import math
import time
import threading
from datetime import datetime
import matplotlib
matplotlib.use("TkAgg")
from matplotlib.figure import Figure
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
import matplotlib.patches as mpatches
import numpy as np

# ─────────────────────────────────────────────
# THEME
# ─────────────────────────────────────────────
DARK = {
    "bg":        "#0f0f0f",
    "bg2":       "#1a1a1a",
    "bg3":       "#222222",
    "border":    "#333333",
    "text":      "#e8e8e8",
    "text2":     "#888888",
    "text3":     "#555555",
    "accent":    "#378ADD",
    "up":        "#1D9E75",
    "down":      "#D85A30",
    "warn":      "#BA7517",
    "up_bg":     "#0a2a1e",
    "down_bg":   "#2a1208",
    "warn_bg":   "#1e1408",
    "input_bg":  "#1e1e1e",
    "btn_bg":    "#2a2a2a",
    "btn_active":"#3a3a3a",
    "plot_bg":   "#0f0f0f",
    "plot_grid": "#222222",
    "plot_text": "#888888",
    "hm_high":   "#1a3a5c",
    "hm_mid":    "#0a2a1e",
    "hm_low":    "#2a1e08",
}
LIGHT = {
    "bg":        "#f5f5f2",
    "bg2":       "#ffffff",
    "bg3":       "#ebebeb",
    "border":    "#cccccc",
    "text":      "#111111",
    "text2":     "#666666",
    "text3":     "#aaaaaa",
    "accent":    "#185FA5",
    "up":        "#0F6E56",
    "down":      "#993C1D",
    "warn":      "#854F0B",
    "up_bg":     "#e1f5ee",
    "down_bg":   "#faece7",
    "warn_bg":   "#faeeda",
    "input_bg":  "#ffffff",
    "btn_bg":    "#e0e0e0",
    "btn_active":"#cccccc",
    "plot_bg":   "#ffffff",
    "plot_grid": "#eeeeee",
    "plot_text": "#666666",
    "hm_high":   "#b5d4f4",
    "hm_mid":    "#9fe1cb",
    "hm_low":    "#fac775",
}

T = DARK  # active theme

# ─────────────────────────────────────────────
# MATH
# ─────────────────────────────────────────────
def calc_rsi(prices):
    if len(prices) < 2:
        return 50
    gains = losses = 0
    for i in range(1, len(prices)):
        d = prices[i] - prices[i-1]
        if d > 0: gains += d
        else: losses += abs(d)
    n = len(prices) - 1
    ag, al = gains/n, losses/n
    if al == 0: return 100
    return round(100 - (100 / (1 + ag/al)))

def rolling_rsi(prices):
    return [None if i < 2 else calc_rsi(prices[:i+1]) for i in range(len(prices))]

def normal_cdf(x, mean, std):
    if std <= 0: return 0.5
    z = (x - mean) / std
    t = 1 / (1 + 0.2316419 * abs(z))
    d = 0.3989423 * math.exp(-z*z/2)
    p = d*t*(0.3193815 + t*(-0.3565638 + t*(1.7814779 + t*(-1.8212560 + t*1.3302744))))
    return 1 - p if z > 0 else p

def bull_prob(bias, vol, t):
    if vol <= 0 or t <= 0: return 50
    z = bias / (vol * math.sqrt(max(t, 0.01)))
    p = 0.5 + 0.5 * (z / math.sqrt(1 + z*z))
    return min(max(round(p * 100), 5), 95)

def forecast_range(price, vol, bias, h):
    drift = bias * h
    s2 = vol * math.sqrt(h) * 1.96
    return round(price+drift-s2), round(price+drift+s2), round(price+drift)

def find_sr(prices, current, h1, l1, h3, l3):
    levels = []
    def add(price, typ, strong):
        p = round(price)
        if not any(abs(x["price"]-p) < 80 for x in levels):
            levels.append({"price": p, "type": typ, "strong": strong})
    add(h3, "resistance", True); add(l3, "support", True)
    add(h1, "resistance", True); add(l1, "support", True)
    rng = max(prices) - min(prices) or 400
    step = rng / 4
    sp = sorted(prices)
    for i in range(len(sp)-1):
        if abs(sp[i]-sp[i+1]) < step*0.6:
            lvl = (sp[i]+sp[i+1])/2
            add(lvl, "support" if lvl < current else "resistance", False)
    for d in [250, 500]:
        add(current-d, "support", False); add(current+d, "resistance", False)
    levels.sort(key=lambda x: (0 if x["strong"] else 1, abs(x["price"]-current)))
    return levels[:8]

def blend_vol(prices, h1, l1, h3, l3, current, weekly_vol_pct):
    hourly_stat = (weekly_vol_pct/100) * current / math.sqrt(168)
    range1h = h1 - l1
    range3h = h3 - l3
    rv1 = range1h / 2 / max(math.sqrt(1), 1)
    rv3 = range3h / 2 / max(math.sqrt(3), 1)
    moves = [abs(prices[i]-prices[i-1]) for i in range(1, len(prices))]
    mv = sum(moves)/len(moves) if moves else 0
    return max(hourly_stat, mv*1.2, rv1*0.5, rv3*0.4)

# ─────────────────────────────────────────────
# WIDGETS HELPERS
# ─────────────────────────────────────────────
def frame(parent, **kw):
    kw.setdefault("bg", T["bg2"])
    return tk.Frame(parent, **kw)

def label(parent, text="", size=11, bold=False, color=None, **kw):
    kw["bg"] = kw.get("bg", parent.cget("bg"))
    kw["fg"] = color or T["text"]
    kw["text"] = text
    kw["font"] = ("Segoe UI", size, "bold" if bold else "normal")
    return tk.Label(parent, **kw)

def sec_label(parent, text, **kw):
    return label(parent, text.upper(), size=9, color=T["text2"], **kw)

def entry_field(parent, var, width=10, highlight=False):
    bg = T["accent"] + "22" if highlight else T["input_bg"]
    e = tk.Entry(parent, textvariable=var, width=width,
                 bg=bg, fg=T["text"], insertbackground=T["text"],
                 relief="flat", bd=0, highlightthickness=1,
                 highlightbackground=T["border"], highlightcolor=T["accent"],
                 font=("Segoe UI", 11, "bold"))
    return e

def btn(parent, text, cmd, width=8, accent=False):
    bg = T["accent"] if accent else T["btn_bg"]
    fg = "#ffffff" if accent else T["text"]
    b = tk.Button(parent, text=text, command=cmd, width=width,
                  bg=bg, fg=fg, activebackground=T["btn_active"],
                  activeforeground=T["text"], relief="flat", bd=0,
                  font=("Segoe UI", 10), cursor="hand2", pady=4)
    return b

def divider(parent):
    return tk.Frame(parent, bg=T["border"], height=1)

def metric_card(parent, label_text, value_text, color=None):
    f = frame(parent, bg=T["bg3"], padx=10, pady=8)
    label(f, label_text.upper(), size=9, color=T["text2"], bg=T["bg3"]).pack(anchor="w")
    label(f, value_text, size=13, bold=True, color=color or T["text"], bg=T["bg3"]).pack(anchor="w")
    return f

# ─────────────────────────────────────────────
# MAIN APP
# ─────────────────────────────────────────────
class BTCPredictor(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("BTC Price Predictor")
        self.configure(bg=T["bg"])
        self.resizable(True, True)
        self.geometry("1400x900")
        self.minsize(1200, 700)

        self.is_dark = True
        self.timer_secs = 900
        self.timer_running = False
        self.timer_cycle = 0  # 0-3, then resets
        self.timer_thread = None
        self._stop_timer = threading.Event()

        self._build_vars()
        self._build_ui()
        self.recalc()

    # ── VARS ──
    def _build_vars(self):
        defaults = {
            "h1h_high": 74500, "h1h_low": 74150,
            "h3h_high": 74900, "h3h_low": 74050,
            "p0": 74800, "p1": 74620, "p2": 74500,
            "p3": 74380, "p4": 74290, "p5": 74210, "p6": 74242,
            "vol": 3.2, "mw": 50,
        }
        self.vars = {k: tk.DoubleVar(value=v) for k, v in defaults.items()}

    def get_prices(self):
        return [self.vars[f"p{i}"].get() for i in range(7)]

    # ── UI ──
    def _build_ui(self):
        # Top bar
        top = frame(self, bg=T["bg"], pady=6, padx=12)
        top.pack(fill="x")
        label(top, "BTC Price Predictor", size=14, bold=True,
              color=T["accent"], bg=T["bg"]).pack(side="left")
        btn(top, "Light mode" if self.is_dark else "Dark mode",
            self._toggle_theme, width=12).pack(side="right", padx=4)
        frame(self, bg=T["border"], height=1).pack(fill="x")

        # 3-column main area
        main = frame(self, bg=T["bg"])
        main.pack(fill="both", expand=True, padx=0, pady=0)
        main.columnconfigure(0, weight=2, minsize=320)
        main.columnconfigure(1, weight=2, minsize=340)
        main.columnconfigure(2, weight=3, minsize=400)
        main.rowconfigure(0, weight=1)

        # Column separators
        self.col1 = tk.Frame(main, bg=T["bg2"])
        self.col1.grid(row=0, column=0, sticky="nsew", padx=(8,2), pady=8)
        tk.Frame(main, bg=T["border"], width=1).grid(row=0, column=0, sticky="nse", pady=8)

        self.col2 = tk.Frame(main, bg=T["bg2"])
        self.col2.grid(row=0, column=1, sticky="nsew", padx=(2,2), pady=8)
        tk.Frame(main, bg=T["border"], width=1).grid(row=0, column=1, sticky="nse", pady=8)

        self.col3 = tk.Frame(main, bg=T["bg"])
        self.col3.grid(row=0, column=2, sticky="nsew", padx=(2,8), pady=8)

        self._build_col1()
        self._build_col2()
        self._build_col3()

    # ── COLUMN 1: INPUTS ──
    def _build_col1(self):
        c = self.col1
        # Scrollable
        canvas = tk.Canvas(c, bg=T["bg2"], highlightthickness=0)
        scroll = ttk.Scrollbar(c, orient="vertical", command=canvas.yview)
        self.inner1 = tk.Frame(canvas, bg=T["bg2"])
        self.inner1.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0,0), window=self.inner1, anchor="nw")
        canvas.configure(yscrollcommand=scroll.set)
        canvas.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")
        p = self.inner1

        # Timer
        self._build_timer(p)
        divider(p).pack(fill="x", pady=6)

        # High / Low
        sec_label(p, "High & Low — 1H and 3H", bg=T["bg2"]).pack(anchor="w", padx=12, pady=(4,4))
        hlf = frame(p, bg=T["bg2"])
        hlf.pack(fill="x", padx=12)
        for i,(lbl,key,col) in enumerate([
            ("1H High","h1h_high",T["up"]),("1H Low","h1h_low",T["down"]),
            ("3H High","h3h_high",T["up"]),("3H Low","h3h_low",T["down"])
        ]):
            cf = frame(hlf, bg=T["bg2"])
            cf.grid(row=0, column=i, padx=(0,8), pady=2, sticky="ew")
            hlf.columnconfigure(i, weight=1)
            label(cf, lbl, size=9, color=col, bg=T["bg2"]).pack(anchor="w")
            e = entry_field(cf, self.vars[key])
            e.pack(fill="x")

        divider(p).pack(fill="x", pady=6)

        # Price history
        sec_label(p, "Price History — 15-min intervals", bg=T["bg2"]).pack(anchor="w", padx=12, pady=(4,4))
        ph_labels = ["3H ago","2H ago","1H ago","45 min ago","30 min ago","15 min ago","Now"]
        self.price_entries = []
        phf = frame(p, bg=T["bg2"])
        phf.pack(fill="x", padx=12)
        for i, lbl_txt in enumerate(ph_labels):
            r, c_idx = divmod(i, 2)
            cf = frame(phf, bg=T["bg2"])
            cf.grid(row=r, column=c_idx, padx=(0,8), pady=3, sticky="ew")
            phf.columnconfigure(c_idx, weight=1)
            clr = T["accent"] if i == 6 else T["text2"]
            label(cf, lbl_txt, size=9, color=clr, bg=T["bg2"]).pack(anchor="w")
            e = entry_field(cf, self.vars[f"p{i}"])
            e.pack(fill="x")
            self.price_entries.append(e)

        divider(p).pack(fill="x", pady=6)

        # Sliders
        sec_label(p, "Settings", bg=T["bg2"]).pack(anchor="w", padx=12, pady=(4,4))
        sf = frame(p, bg=T["bg2"])
        sf.pack(fill="x", padx=12)
        self.vol_lbl = label(sf, f"Weekly vol: {self.vars['vol'].get():.1f}%", size=9, color=T["text2"], bg=T["bg2"])
        self.vol_lbl.pack(anchor="w")
        self.vol_sl = tk.Scale(sf, variable=self.vars["vol"], from_=1, to=12, resolution=0.1,
                               orient="horizontal", bg=T["bg2"], fg=T["text2"],
                               troughcolor=T["bg3"], highlightthickness=0, sliderrelief="flat",
                               command=lambda v: [self.vol_lbl.config(text=f"Weekly vol: {float(v):.1f}%"), self.recalc()])
        self.vol_sl.pack(fill="x")
        self.mw_lbl = label(sf, f"Momentum weight: {int(self.vars['mw'].get())}%", size=9, color=T["text2"], bg=T["bg2"])
        self.mw_lbl.pack(anchor="w", pady=(8,0))
        self.mw_sl = tk.Scale(sf, variable=self.vars["mw"], from_=0, to=100, resolution=5,
                              orient="horizontal", bg=T["bg2"], fg=T["text2"],
                              troughcolor=T["bg3"], highlightthickness=0, sliderrelief="flat",
                              command=lambda v: [self.mw_lbl.config(text=f"Momentum weight: {int(float(v))}%"), self.recalc()])
        self.mw_sl.pack(fill="x")

        btn_row = frame(p, bg=T["bg2"])
        btn_row.pack(fill="x", padx=12, pady=10)
        btn(btn_row, "Update", self.recalc, accent=True).pack(fill="x")

        divider(p).pack(fill="x", pady=6)

        # Market snapshot
        sec_label(p, "Market Snapshot", bg=T["bg2"]).pack(anchor="w", padx=12, pady=(4,6))
        msf = frame(p, bg=T["bg2"])
        msf.pack(fill="x", padx=12)
        msf.columnconfigure(0, weight=1); msf.columnconfigure(1, weight=1)
        self.snap_cards = {}
        snap_items = [("rsi","RSI (14)"),("rsig","RSI Signal"),
                      ("mom","3H Momentum"),("bvol","Blended Vol/H"),
                      ("r1h","1H Range"),("r3h","3H Range"),
                      ("pos","Position in 3H"),("exp","Range Expansion")]
        for i, (key, lbl_txt) in enumerate(snap_items):
            r, c = divmod(i, 2)
            f2 = frame(msf, bg=T["bg3"])
            f2.grid(row=r, column=c, padx=(0 if c==1 else 0, 4 if c==0 else 0), pady=2, sticky="ew")
            label(f2, lbl_txt.upper(), size=8, color=T["text2"], bg=T["bg3"]).pack(anchor="w", padx=6, pady=(4,0))
            v = label(f2, "—", size=11, bold=True, bg=T["bg3"])
            v.pack(anchor="w", padx=6, pady=(0,4))
            self.snap_cards[key] = v

        divider(p).pack(fill="x", pady=6)

        # Support/Resistance
        sec_label(p, "Support & Resistance", bg=T["bg2"]).pack(anchor="w", padx=12, pady=(4,4))
        self.sr_frame = frame(p, bg=T["bg2"])
        self.sr_frame.pack(fill="x", padx=12, pady=(0,12))

    # ── TIMER ──
    def _build_timer(self, parent):
        tf = frame(parent, bg=T["bg3"], pady=8, padx=12)
        tf.pack(fill="x", padx=12, pady=(12,0))
        sec_label(tf, "15-Min Countdown", bg=T["bg3"]).pack(anchor="w")

        row = frame(tf, bg=T["bg3"])
        row.pack(fill="x", pady=(6,0))
        self.timer_lbl = label(row, "15:00", size=20, bold=True,
                               color=T["accent"], bg=T["bg3"])
        self.timer_lbl.pack(side="left", padx=(0,12))

        self.timer_bar_canvas = tk.Canvas(row, height=8, bg=T["bg2"],
                                          highlightthickness=1, highlightbackground=T["border"])
        self.timer_bar_canvas.pack(side="left", fill="x", expand=True, padx=(0,12))
        self.timer_bar_canvas.bind("<Configure>", self._redraw_timer_bar)

        self.cycle_lbl = label(tf, "Cycle 1/4 — waiting for start", size=9,
                               color=T["text2"], bg=T["bg3"])
        self.cycle_lbl.pack(anchor="w", pady=(4,0))

        btn_row = frame(tf, bg=T["bg3"])
        btn_row.pack(anchor="w", pady=(6,0))
        self.start_btn = btn(btn_row, "Start", self._start_timer, accent=True, width=8)
        self.start_btn.pack(side="left", padx=(0,6))
        btn(btn_row, "Reset", self._reset_timer, width=8).pack(side="left")

        # New price prompt (hidden by default)
        self.new_price_frame = frame(parent, bg=T["warn_bg"], pady=6, padx=12)
        self.new_price_var = tk.DoubleVar(value=0)
        self.new_price_lbl = label(self.new_price_frame, "", size=10, bold=True,
                                   color=T["warn"], bg=T["warn_bg"])
        self.new_price_lbl.pack(anchor="w")
        nrow = frame(self.new_price_frame, bg=T["warn_bg"])
        nrow.pack(fill="x", pady=(4,0))
        self.new_price_entry = entry_field(nrow, self.new_price_var)
        self.new_price_entry.pack(side="left", fill="x", expand=True, padx=(0,8))
        btn(nrow, "Confirm", self._confirm_new_price, accent=True, width=8).pack(side="left")

    def _redraw_timer_bar(self, event=None):
        c = self.timer_bar_canvas
        c.delete("all")
        w = c.winfo_width(); h = c.winfo_height()
        if w < 2: return
        pct = self.timer_secs / 900
        fill_w = round(w * pct)
        color = T["down"] if self.timer_secs <= 60 else T["accent"]
        c.create_rectangle(0, 0, fill_w, h, fill=color, outline="")

    def _start_timer(self):
        if self.timer_running: return
        self.timer_running = True
        self.start_btn.config(text="Running", state="disabled")
        self._stop_timer.clear()
        self.timer_thread = threading.Thread(target=self._timer_loop, daemon=True)
        self.timer_thread.start()

    def _reset_timer(self):
        self._stop_timer.set()
        self.timer_running = False
        self.timer_secs = 900
        self.timer_cycle = 0
        self.start_btn.config(text="Start", state="normal")
        self.new_price_frame.pack_forget()
        self._update_timer_display()

    def _timer_loop(self):
        while self.timer_secs > 0 and not self._stop_timer.is_set():
            time.sleep(1)
            if not self._stop_timer.is_set():
                self.timer_secs -= 1
                self.after(0, self._update_timer_display)
        if not self._stop_timer.is_set():
            self.after(0, self._on_timer_fire)

    def _update_timer_display(self):
        m = self.timer_secs // 60; s = self.timer_secs % 60
        txt = f"{m}:{s:02d}"
        color = T["down"] if self.timer_secs <= 60 else T["accent"]
        self.timer_lbl.config(text=txt, fg=color)
        self._redraw_timer_bar()

    def _on_timer_fire(self):
        self.timer_running = False
        self.timer_cycle = (self.timer_cycle % 4) + 1
        cycle_names = ["","15 min","30 min","45 min","1 hour (full)"]
        self.cycle_lbl.config(text=f"Cycle {self.timer_cycle}/4 — {cycle_names[self.timer_cycle]} mark")

        # Shift prices down, clear last slot
        prices = self.get_prices()
        for i in range(6):
            self.vars[f"p{i}"].set(prices[i+1])
        self.vars["p6"].set(0)

        prompt = f"Cycle {self.timer_cycle}/4 — Enter price at {cycle_names[self.timer_cycle]} mark:"
        self.new_price_lbl.config(text=prompt)
        self.new_price_var.set(0)
        self.new_price_frame.pack(fill="x", padx=12, pady=(6,0))
        self.new_price_entry.focus_set()
        self.start_btn.config(text="Start", state="normal")
        self.recalc()

        if self.timer_cycle == 4:
            self.timer_cycle = 0

    def _confirm_new_price(self):
        val = self.new_price_var.get()
        if val > 0:
            self.vars["p6"].set(val)
        self.new_price_frame.pack_forget()
        self.timer_secs = 900
        self._update_timer_display()
        self.recalc()

    # ── COLUMN 2: FORECAST + HEATMAP ──
    def _build_col2(self):
        c = self.col2
        canvas = tk.Canvas(c, bg=T["bg2"], highlightthickness=0)
        scroll = ttk.Scrollbar(c, orient="vertical", command=canvas.yview)
        self.inner2 = tk.Frame(canvas, bg=T["bg2"])
        self.inner2.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0,0), window=self.inner2, anchor="nw")
        canvas.configure(yscrollcommand=scroll.set)
        canvas.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")
        p = self.inner2

        # Forecast cards
        sec_label(p, "Probability Forecast", bg=T["bg2"]).pack(anchor="w", padx=12, pady=(12,6))
        ff = frame(p, bg=T["bg2"])
        ff.pack(fill="x", padx=12)
        self.fc_cards = {}
        for i, (fc_id, title) in enumerate([("15","Next 15 min"),("60","Next 1 hour"),("240","Next 4 hours")]):
            f2 = frame(ff, bg=T["bg3"], padx=8, pady=8)
            f2.grid(row=0, column=i, padx=(0,6 if i<2 else 0), sticky="ew")
            ff.columnconfigure(i, weight=1)
            label(f2, title.upper(), size=8, color=T["text2"], bg=T["bg3"]).pack(anchor="w")
            rng = label(f2, "—", size=10, bold=True, bg=T["bg3"])
            rng.pack(anchor="w", pady=(2,0))
            mid = label(f2, "—", size=9, color=T["text2"], bg=T["bg3"])
            mid.pack(anchor="w")
            # Gauge
            gc = tk.Canvas(f2, height=10, bg=T["bg2"], highlightthickness=0)
            gc.pack(fill="x", pady=(6,2))
            pct_lbl = label(f2, "50% bull", size=8, color=T["text2"], bg=T["bg3"])
            pct_lbl.pack(anchor="w")
            self.fc_cards[fc_id] = {"range": rng, "mid": mid, "gauge": gc, "pct": pct_lbl}

        divider(p).pack(fill="x", pady=8)

        # Heatmap
        sec_label(p, "Price Probability Heatmap — 1H", bg=T["bg2"]).pack(anchor="w", padx=12, pady=(4,6))
        self.heatmap_frame = frame(p, bg=T["bg2"])
        self.heatmap_frame.pack(fill="x", padx=12)

        # Legend
        lgf = frame(p, bg=T["bg2"])
        lgf.pack(anchor="w", padx=12, pady=(6,12))
        for color, txt in [(T["hm_high"],"Highest prob"),(T["hm_mid"],"Moderate"),(T["hm_low"],"Low / far range")]:
            dot = tk.Frame(lgf, bg=color, width=10, height=10)
            dot.pack(side="left")
            label(lgf, txt, size=9, color=T["text2"], bg=T["bg2"]).pack(side="left", padx=(4,10))

    def _update_gauge(self, canvas, bp):
        canvas.delete("all")
        w = canvas.winfo_width() or 200
        h = canvas.winfo_height() or 10
        fill = T["up"] if bp > 60 else T["down"] if bp < 40 else T["warn"]
        canvas.create_rectangle(0, 0, round(w*bp/100), h, fill=fill, outline="")

    def _update_heatmap(self, current, mid1h, vol, h1, l1, h3, l3):
        for w in self.heatmap_frame.winfo_children():
            w.destroy()
        step = max(round(vol * 0.35), 40)
        zones = []
        for i in range(-7, 8):
            lo = round(current + i*step); hi = round(current + (i+1)*step)
            prob = max((normal_cdf(hi,mid1h,vol) - normal_cdf(lo,mid1h,vol))*100, 0)
            zones.append({"lo":lo,"hi":hi,"prob":prob,
                          "hasH1":l1<=h1 and h1>=lo and h1<hi,
                          "hasL1":l1>=lo and l1<hi,
                          "hasH3":h3>=lo and h3<hi,
                          "hasL3":l3>=lo and l3<hi})
        max_p = max(z["prob"] for z in zones) or 1
        for z in reversed(zones):
            pct = round(z["prob"])
            ratio = z["prob"] / max_p
            is_cur = z["lo"] <= current < z["hi"]
            is_bull = z["lo"] >= current

            row = frame(self.heatmap_frame, bg=T["bg2"])
            row.pack(fill="x", pady=1)

            lbl_txt = f"${z['lo']:,}–${z['hi']:,}"
            label(row, lbl_txt, size=9, color=T["text2"], bg=T["bg2"]).pack(side="left")

            bar_frame = frame(row, bg=T["bg3"], height=18)
            bar_frame.pack(side="left", fill="x", expand=True, padx=6)
            bar_frame.pack_propagate(False)

            if is_cur:
                bar_color = T["hm_high"]
                txt_color = T["accent"]
            elif ratio > 0.5:
                bar_color = T["hm_high"]
                txt_color = T["accent"]
            elif ratio > 0.2:
                bar_color = T["hm_mid"]
                txt_color = T["up"]
            else:
                bar_color = T["hm_low"]
                txt_color = T["warn"]

            bar_w = max(int(ratio * 100), 2)
            inner = tk.Frame(bar_frame, bg=bar_color, height=18)
            inner.place(relx=0, rely=0, relwidth=bar_w/100, relheight=1)

            badges = ""
            if z["hasH3"]: badges += " 3H-H"
            if z["hasL3"]: badges += " 3H-L"
            if z["hasH1"]: badges += " 1H-H"
            if z["hasL1"]: badges += " 1H-L"

            bar_lbl = f"{pct}%{badges}" if pct >= 2 else badges
            if bar_lbl:
                label(bar_frame, bar_lbl, size=8, color=txt_color, bg=bar_color).place(x=4, rely=0.5, anchor="w")

            label(row, f"{pct}%", size=9, bold=True, color=txt_color, bg=T["bg2"]).pack(side="right")

    # ── COLUMN 3: CHARTS ──
    def _build_col3(self):
        c = self.col3
        sec_label(c, "Price Chart + Forecast Cone", bg=T["bg"]).pack(anchor="w", padx=12, pady=(12,4))
        self.fig_price = Figure(figsize=(5,3.5), facecolor=T["plot_bg"])
        self.ax_price = self.fig_price.add_subplot(111)
        self.ax_price.set_facecolor(T["plot_bg"])
        self.canvas_price = FigureCanvasTkAgg(self.fig_price, master=c)
        self.canvas_price.get_tk_widget().pack(fill="both", expand=True, padx=8)

        divider(c).pack(fill="x", pady=6, padx=8)

        sec_label(c, "RSI Indicator", bg=T["bg"]).pack(anchor="w", padx=12)
        self.fig_rsi = Figure(figsize=(5,1.4), facecolor=T["plot_bg"])
        self.ax_rsi = self.fig_rsi.add_subplot(111)
        self.ax_rsi.set_facecolor(T["plot_bg"])
        self.canvas_rsi = FigureCanvasTkAgg(self.fig_rsi, master=c)
        self.canvas_rsi.get_tk_widget().pack(fill="x", padx=8, pady=(4,8))

    def _draw_price_chart(self, all_prices, current, blended_vol, combined_bias, h1, l1, h3, l3):
        ax = self.ax_price; ax.clear()
        ax.set_facecolor(T["plot_bg"])
        self.fig_price.patch.set_facecolor(T["plot_bg"])
        ax.tick_params(colors=T["plot_text"], labelsize=8)
        for spine in ax.spines.values(): spine.set_edgecolor(T["border"])

        hist_labels = ["-3H","-2H","-1H","-45m","-30m","-15m","Now"]
        fc_mins = list(range(0, 65, 5))
        all_labels = hist_labels[:-1] + [("Now" if m==0 else f"+{m}m") for m in fc_mins]
        N = len(all_labels); hIdx = len(hist_labels)-1

        hist_x = list(range(len(hist_labels)))
        hist_y = all_prices

        fc_x = [hIdx + i for i in range(len(fc_mins))]
        fc_mid, u1, l1d, u2, l2 = [], [], [], [], []
        for m in fc_mins:
            t = m/60; drift = combined_bias*t
            s = blended_vol * math.sqrt(max(t,0.01))
            mid = current + drift
            fc_mid.append(mid); u1.append(mid+s); l1d.append(mid-s)
            u2.append(mid+s*1.96); l2.append(mid-s*1.96)

        ax.fill_between(fc_x, l2, u2, alpha=0.12, color=T["accent"], label="95% band")
        ax.fill_between(fc_x, l1d, u1, alpha=0.22, color=T["accent"], label="68% band")
        ax.plot(fc_x, fc_mid, color=T["accent"], linewidth=1.5, linestyle="--", label="Forecast")
        ax.plot(hist_x, hist_y, color="#888888", linewidth=1.8, marker="o",
                markersize=3, label="Historical")
        ax.plot(hIdx, current, "o", color=T["accent"], markersize=7, zorder=5)

        # S/R lines
        sr = find_sr(all_prices, current, h1, l1, h3, l3)
        for lv in sr[:6]:
            color = T["up"] if lv["type"]=="support" else T["down"]
            lw = 1.2 if lv["strong"] else 0.6
            ax.axhline(lv["price"], color=color, linewidth=lw, linestyle="--", alpha=0.55)
            if lv["strong"]:
                ax.text(N-1, lv["price"], f" {'S' if lv['type']=='support' else 'R'} ${lv['price']:,}",
                        color=color, fontsize=7, va="center")

        # Vertical now line
        ax.axvline(hIdx, color=T["text3"], linewidth=0.8, linestyle=":")

        ax.set_xticks(range(0, len(all_labels), 2))
        ax.set_xticklabels(all_labels[::2], rotation=30, ha="right", fontsize=7)
        ax.yaxis.set_major_formatter(lambda x,_: f"${x:,.0f}")
        ax.grid(color=T["plot_grid"], linewidth=0.5)
        ax.tick_params(colors=T["plot_text"])
        self.fig_price.tight_layout(pad=1.0)
        self.canvas_price.draw()

    def _draw_rsi_chart(self, all_prices):
        ax = self.ax_rsi; ax.clear()
        ax.set_facecolor(T["plot_bg"])
        self.fig_rsi.patch.set_facecolor(T["plot_bg"])
        rsi_vals = rolling_rsi(all_prices)
        labels = ["-3H","-2H","-1H","-45m","-30m","-15m","Now"]
        x = list(range(len(labels)))
        colors = [T["down"] if (v or 50)>=70 else T["up"] if (v or 50)<=30 else T["accent"] for v in rsi_vals]
        valid = [(i,v) for i,v in enumerate(rsi_vals) if v is not None]
        if valid:
            vx, vy = zip(*valid)
            ax.plot(list(vx), list(vy), color=T["accent"], linewidth=1.5)
            for xi, yi, col in zip(vx, vy, [colors[i] for i in vx]):
                ax.plot(xi, yi, "o", color=col, markersize=5)
        ax.axhline(70, color=T["down"], linewidth=0.8, linestyle="--", alpha=0.5)
        ax.axhline(30, color=T["up"], linewidth=0.8, linestyle="--", alpha=0.5)
        ax.axhline(50, color=T["text3"], linewidth=0.5)
        ax.set_ylim(0, 100); ax.set_yticks([30,50,70])
        ax.set_xticks(x); ax.set_xticklabels(labels, fontsize=7)
        ax.yaxis.set_tick_params(labelsize=7)
        ax.tick_params(colors=T["plot_text"])
        for spine in ax.spines.values(): spine.set_edgecolor(T["border"])
        ax.grid(color=T["plot_grid"], linewidth=0.4)
        ax.text(len(x)-1, 72, "OB", color=T["down"], fontsize=7, ha="right")
        ax.text(len(x)-1, 28, "OS", color=T["up"], fontsize=7, ha="right")
        self.fig_rsi.tight_layout(pad=0.6)
        self.canvas_rsi.draw()

    # ── RECALC ──
    def recalc(self, *_):
        prices = self.get_prices()
        current = prices[6] or prices[5]
        h1 = self.vars["h1h_high"].get(); l1 = self.vars["h1h_low"].get()
        h3 = self.vars["h3h_high"].get(); l3 = self.vars["h3h_low"].get()
        vol_pct = self.vars["vol"].get()
        mw = self.vars["mw"].get() / 100

        bvol = blend_vol(prices, h1, l1, h3, l3, current, vol_pct)
        moves = [prices[i]-prices[i-1] for i in range(1, len(prices))]
        avg_move15 = sum(moves[-4:]) / 4 if len(moves) >= 4 else 0
        total_mom = current - prices[0]
        rsi = calc_rsi(prices)

        rsi_bias = (1 if rsi>50 else -1) * min(abs(rsi-50)/50, 0.4) * bvol * 0.5
        mom_bias = avg_move15 * 4 * mw
        range3h = h3 - l3
        range_pos = round(((current-l3)/range3h)*100) if range3h>0 else 50
        range_adj = (-0.18 if range_pos>80 else 0.18 if range_pos<20 else 0) * bvol
        combined_bias = mom_bias*(1-abs(rsi_bias)/bvol) + rsi_bias + range_adj if bvol>0 else 0

        # Snap cards
        rsi_sig = ("Overbought" if rsi>=70 else "Oversold" if rsi<=30 else
                   "Bullish zone" if rsi>=60 else "Bearish zone" if rsi<=40 else "Neutral")
        rsi_col = T["warn"] if rsi>=70 or rsi<=30 else T["up"] if rsi>=60 else T["down"] if rsi<=40 else T["text"]
        mom_col = T["up"] if total_mom>0 else T["down"]
        pos_label = ("Near high" if range_pos>75 else "Near low" if range_pos<25 else
                     "Upper half" if range_pos>50 else "Lower half")
        pos_col = T["warn"] if range_pos>75 or range_pos<25 else T["up"] if range_pos>50 else T["down"]
        range1h = h1-l1; range3h_v = h3-l3
        expansion = round((range1h/range3h_v)*100) if range3h_v>0 else 0
        exp_col = T["warn"] if expansion>80 else T["up"] if expansion>50 else T["down"]

        snap_vals = {
            "rsi": (str(rsi), rsi_col),
            "rsig": (rsi_sig, T["warn"] if "over" in rsi_sig.lower() else T["up"] if "bull" in rsi_sig.lower() else T["down"] if "bear" in rsi_sig.lower() else T["text"]),
            "mom": (f"{'+'if total_mom>=0 else ''}${abs(round(total_mom)):,}", mom_col),
            "bvol": (f"${round(bvol):,}/H", T["text"]),
            "r1h": (f"${round(range1h):,}", T["text"]),
            "r3h": (f"${round(range3h_v):,}", T["text"]),
            "pos": (f"{range_pos}% — {pos_label}", pos_col),
            "exp": (f"{expansion}% of 3H", exp_col),
        }
        for key, (val, col) in snap_vals.items():
            self.snap_cards[key].config(text=val, fg=col)

        # S/R pills
        for w in self.sr_frame.winfo_children(): w.destroy()
        sr = find_sr(prices, current, h1, l1, h3, l3)
        row_f = None
        for i, lv in enumerate(sr):
            if i % 4 == 0:
                row_f = frame(self.sr_frame, bg=T["bg2"])
                row_f.pack(fill="x", pady=1)
            col = T["up"] if lv["type"]=="support" else T["down"]
            bg = T["up_bg"] if lv["type"]=="support" else T["down_bg"]
            prefix = "★ S" if lv["strong"] and lv["type"]=="support" else "★ R" if lv["strong"] else ("S" if lv["type"]=="support" else "R")
            f2 = tk.Frame(row_f, bg=bg, padx=6, pady=2)
            f2.pack(side="left", padx=(0,4))
            label(f2, f"{prefix} ${lv['price']:,}", size=9, bold=lv["strong"], color=col, bg=bg).pack()

        # Forecast cards
        for fc_id, h in [("15",15/60),("60",1),("240",4)]:
            lo, hi, mid = forecast_range(current, bvol, combined_bias, h)
            bp = bull_prob(combined_bias, bvol, h)
            card = self.fc_cards[fc_id]
            card["range"].config(text=f"${lo:,} – ${hi:,}")
            card["mid"].config(text=f"Mid: ${mid:,}")
            gc = card["gauge"]
            gc.update_idletasks()
            self.after(50, lambda c=gc, b=bp: self._update_gauge(c, b))
            bull_col = T["up"] if bp>60 else T["down"] if bp<40 else T["warn"]
            card["pct"].config(text=f"{bp}% bull / {100-bp}% bear", fg=bull_col)

        # Heatmap
        lo60, hi60, mid60 = forecast_range(current, bvol, combined_bias, 1)
        self._update_heatmap(current, mid60, bvol, h1, l1, h3, l3)

        # Charts
        self._draw_price_chart(prices, current, bvol, combined_bias, h1, l1, h3, l3)
        self._draw_rsi_chart(prices)

    # ── THEME TOGGLE ──
    def _toggle_theme(self):
        global T
        self.is_dark = not self.is_dark
        T = DARK if self.is_dark else LIGHT
        # Rebuild UI
        for widget in self.winfo_children():
            widget.destroy()
        self._build_ui()
        self.recalc()


# ─────────────────────────────────────────────
# ENTRY
# ─────────────────────────────────────────────
if __name__ == "__main__":
    app = BTCPredictor()
    app.mainloop()
