"""Algo EA Red: ICT/SMC bot for Exness MT5 (ZAR) via MetaAPI, with dashboard."""
import asyncio, hmac, json, math, os, sqlite3, threading
from urllib.parse import urlencode
from urllib.request import urlopen
from contextlib import asynccontextmanager
from datetime import datetime, timedelta, timezone

from fastapi import FastAPI, Header, HTTPException
from fastapi.responses import FileResponse

CONFIG = {
    "symbols": ["EURUSD", "GBPUSD", "XAUUSD"],
    "correlation_groups": [["EURUSD", "GBPUSD"]],
    "max_spread": {"EURUSD": 1.8, "GBPUSD": 2.2, "XAUUSD": 3.5},
    "pip": {"EURUSD": 0.0001, "GBPUSD": 0.0001, "XAUUSD": 0.1},
    "poll_seconds": 60, "displacement_atr": 1.5, "sl_buffer_pips": 1.5,
    "sessions_utc": [(8, 10), (13, 17)],
    # editable from the dashboard
    "lot_mode": "auto_risk", "fixed_lot": 0.01, "risk_pct": 0.5,
    "daily_limit_pct": 2.0, "weekly_limit_pct": 5.0, "min_rr": 2.0,
    "news_blackout": True, "blackouts": [],  # [["YYYY-MM-DD HH:MM","YYYY-MM-DD HH:MM"]] UTC
}
LIMITS = {"fixed_lot": (0.01, 1), "risk_pct": (0.5, 1), "daily_limit_pct": (0.1, 2),
          "weekly_limit_pct": (0.1, 5), "min_rr": (2, 10)}
EDITABLE = [*LIMITS, "lot_mode", "news_blackout", "blackouts"]
LIVE = os.getenv("LIVE_TRADING", "false").lower() == "true"
SUFFIX = os.getenv("SYMBOL_SUFFIX", "")  # Exness often uses "m", e.g. EURUSDm
PIN = os.getenv("UI_ACCESS_PIN", "")

# ---------- persistence ----------
db = sqlite3.connect(os.getenv("DB_PATH", "bot.db"))
db.execute("CREATE TABLE IF NOT EXISTS kv(k TEXT PRIMARY KEY, v TEXT)")
row = db.execute("SELECT v FROM kv WHERE k='state'").fetchone()
STATE = json.loads(row[0]) if row else {"bot_on": False, "config": {}, "used": [], "logs": []}
CONFIG.update(STATE["config"])
LIVE_VIEW = {"connected": False, "account": {}, "scanner": {}, "positions": []}

def save():
    with db:
        db.execute("REPLACE INTO kv VALUES('state',?)", (json.dumps(STATE),))

def notify(msg):  # optional Telegram alerts
    token, chat = os.getenv("TELEGRAM_BOT_TOKEN"), os.getenv("TELEGRAM_CHAT_ID")
    def send():
        try: urlopen(f"https://api.telegram.org/bot{token}/sendMessage", urlencode({"chat_id": chat, "text": msg}).encode(), 10)
        except Exception: pass
    if token and chat: threading.Thread(target=send, daemon=True).start()

def log(kind, msg):
    if any(l["msg"] == msg for l in STATE["logs"][-6:]):
        return
    STATE["logs"] = (STATE["logs"] + [{"t": datetime.now(timezone.utc).isoformat(), "kind": kind, "msg": msg}])[-200:]
    print(kind, msg, flush=True)
    notify(msg)
    save()

# ---------- risk ----------
class RiskManager:
    def lockout(self, equity, now):
        keys = {"day": now.strftime("%F"),
                "week": str((now + timedelta(hours=3)).isocalendar()[:2])}  # rolls Sunday 21:00 UTC
        for p, k in keys.items():
            if STATE.get(p, {}).get("key") != k:
                STATE[p] = {"key": k, "balance": LIVE_VIEW["account"]["balance"]}
                save()
        for p, name in (("day", "daily"), ("week", "weekly")):
            base = STATE[p]["balance"]
            if base - equity >= base * CONFIG[f"{name}_limit_pct"] / 100:
                return f"{name} drawdown limit hit"

    def lots(self, balance, sl_pips, pip_value_zar, spec, risk_pct):
        step, low, high = spec["volumeStep"], spec["minVolume"], spec["maxVolume"]
        raw = (CONFIG["fixed_lot"] if CONFIG["lot_mode"] == "fixed"
               else balance * risk_pct / 100 / (sl_pips * pip_value_zar))
        lots = round(math.floor(raw / step + 1e-9) * step, 2)
        return min(lots, high) if lots >= low else 0  # never round UP past your risk

# ---------- strategy (written for buys; sells use mirrored prices) ----------
def mirror(cs):
    return [{"time": c["time"], "open": -c["open"], "high": -c["low"],
             "low": -c["high"], "close": -c["close"]} for c in cs]

def swings(cs, key, k=2):
    pick = max if key == "high" else min
    return [(i, cs[i][key]) for i in range(k, len(cs) - k)
            if cs[i][key] == pick(c[key] for c in cs[i - k:i + k + 1])]

def atr(cs, i, n=14):
    tr = [max(cs[j]["high"], cs[j-1]["close"]) - min(cs[j]["low"], cs[j-1]["close"])
          for j in range(max(1, i - n), i)]
    return sum(tr) / len(tr) if tr else float("inf")

def structure(cs):
    """(bias, range midpoint) from the latest break of structure."""
    hs, ls = dict(swings(cs, "high")), dict(swings(cs, "low"))
    h = l = None
    bias = 0
    for i, c in enumerate(cs):
        if i - 2 in hs: h = i - 2
        if i - 2 in ls: l = i - 2
        if h is not None and c["close"] > cs[h]["high"]: bias = 1
        elif l is not None and c["close"] < cs[l]["low"]: bias = -1
    if not bias or h is None or l is None:
        return 0, 0
    start = l if bias == 1 else h
    top = max(c["high"] for c in cs[start:]) if bias == 1 else cs[h]["high"]
    bottom = cs[l]["low"] if bias == 1 else min(c["low"] for c in cs[start:])
    return bias, (top + bottom) / 2

def equal_highs(cs):
    pts, tol = swings(cs, "high"), atr(cs, len(cs)) * 0.1
    out = [max(a, b) for (_, a), (j, b) in zip(pts, pts[1:])
           if abs(a - b) <= tol and all(c["close"] <= max(a, b) for c in cs[j+1:-30])]
    return out[-1] if out else None

def detect_sweep_and_shift(cs, lows, price, buf):
    status, n = "Waiting for sweep", len(cs)
    for s in range(n - 3, max(20, n - 30), -1):
        c = cs[s]
        if not any(c["low"] < L < c["close"] for L in lows.values()):
            continue
        if min(x["low"] for x in cs[s+1:]) < c["low"]:
            continue
        highs = swings(cs[:s+1], "high")
        if not highs:
            continue
        status = "Sweep seen"
        for d in range(s + 1, n - 1):
            x = cs[d]
            if x["close"] - x["open"] < CONFIG["displacement_atr"] * atr(cs, d) or x["close"] <= highs[-1][1]:
                continue
            if cs[d-1]["high"] < cs[d+1]["low"]:  # fair value gap
                top = cs[d+1]["low"]
            else:  # order block
                down = [y for y in cs[s:d] if y["close"] < y["open"]]
                if not down:
                    continue
                top = down[-1]["high"]
            if c["low"] < price <= top:
                return "FVG/OB retrace", {"id": str(c["time"]), "sl": c["low"] - buf, "model": "sweep"}
            return "MSS confirmed", None
    return status, None

def detect_break_and_retest(cs, highs, price, buf):
    n = len(cs)
    for L in highs.values():
        for b in range(n - 3, n - 20, -1):
            a, x = atr(cs, b), cs[b]
            if not (cs[b-1]["close"] <= L < x["close"] and x["close"] - x["open"] >= 0.5 * a):
                continue
            after = cs[b+1:]
            low = min(y["low"] for y in after)
            weak = all(y["close"] >= L and abs(y["close"] - y["open"]) < a for y in after)
            if weak and low <= L + 0.25 * a and L < price <= L + 0.5 * a:
                return "Break & retest", {"id": str(x["time"]), "sl": min(low, L) - buf, "model": "retest"}
    return None, None

def analyse(data, bid, ask, sym, now):
    d1 = [c for c in data["1d"] if c["time"].weekday() < 5]
    bias, mid = structure(data["4h"])
    daily = structure(d1)[0]
    if not bias or daily == -bias:
        return {"bias": 0, "zone": "-", "status": "No aligned bias", "levels": ""}, None
    today = [c for c in data["15m"] if c["time"].date() == now.date() and c["time"].hour < 7]
    highs, lows = {"PDH": d1[-1]["high"], "PWH": data["1w"][-1]["high"]}, {"PDL": d1[-1]["low"], "PWL": data["1w"][-1]["low"]}
    if today and now.hour >= 7:
        highs["Asia H"], lows["Asia L"] = max(c["high"] for c in today), min(c["low"] for c in today)
    eqh, eql = equal_highs(data["15m"]), equal_highs(mirror(data["15m"]))
    if eqh is not None: highs["EQH"] = eqh
    if eql is not None: lows["EQL"] = -eql
    names = ", ".join([*highs, *lows])
    c5, c15, price = data["5m"], data["15m"], ask
    if bias == -1:  # mirror everything so the buy logic handles sells
        c5, c15, price, mid = mirror(c5), mirror(c15), -bid, -mid
        highs, lows = {k: -v for k, v in lows.items()}, {k: -v for k, v in highs.items()}
    view = {"bias": bias, "levels": names,
            "zone": ("Discount" if bias == 1 else "Premium") if price < mid else ("Premium" if bias == 1 else "Discount")}
    buf = CONFIG["sl_buffer_pips"] * CONFIG["pip"][sym]
    status, sig = detect_sweep_and_shift(c5, lows, price, buf)
    if not sig and daily == bias:
        s2, sig = detect_break_and_retest(c15, highs, price, buf)
        status = s2 or status
    view["status"] = status
    if not sig or price >= mid:  # location rule: buy discount / sell premium
        return view, None
    targets = [v for v in highs.values() if v > price]
    risk = price - sig["sl"]
    if not targets or risk <= 0 or (min(targets) - price) / risk < CONFIG["min_rr"]:
        view["status"] = "Skipped: target under min R:R"
        return view, None
    sig.update(side=bias, entry=price * bias, sl=sig["sl"] * bias, tp=min(targets) * bias,
               id=f"{sym}:{sig['model']}:{sig['id']}")
    return view, sig

# ---------- trading loop ----------
async def candles(account, symbol, tf, mins):
    cs = await account.get_historical_candles(symbol, tf, None, 300)
    now = datetime.now(timezone.utc)
    return [c for c in cs if c["time"] + timedelta(minutes=mins) <= now]

async def cycle(account, conn, risk):
    now = datetime.now(timezone.utc)
    info = await conn.get_account_information()
    positions = await conn.get_positions()
    LIVE_VIEW.update(connected=True, account=info, positions=positions)
    if info["currency"] != "ZAR":
        return log("error", f"Account currency is {info['currency']}, not ZAR. Trading disabled")
    locked = risk.lockout(info["equity"], now)
    in_session = now.weekday() < 5 and any(a <= now.hour < b for a, b in CONFIG["sessions_utc"])
    t = now.strftime("%Y-%m-%d %H:%M")
    news = CONFIG["news_blackout"] and any(a <= t <= b for a, b in CONFIG["blackouts"])
    for sym in CONFIG["symbols"]:
        name, pip = sym + SUFFIX, CONFIG["pip"][sym]
        price = await conn.get_symbol_price(name)
        spec = await conn.get_symbol_specification(name)
        data = {tf: await candles(account, name, tf, m) for tf, m in
                (("1w", 10080), ("1d", 1440), ("4h", 240), ("15m", 15), ("5m", 5))}
        view, sig = analyse(data, price["bid"], price["ask"], sym, now)
        spread = (price["ask"] - price["bid"]) / pip
        view.update(spread=round(spread, 1), max=CONFIG["max_spread"][sym])
        view.update(bid=price["bid"], ask=price["ask"])
        LIVE_VIEW["scanner"][sym] = view
        if not sig or sig["id"] in STATE["used"]:
            continue
        open_syms = {p["symbol"] for p in positions}
        why = (locked or (not STATE["bot_on"] and "bot paused") or (not in_session and "out of session")
               or (news and "news blackout") or (name in open_syms and "position already open")
               or (spread > CONFIG["max_spread"][sym] and f"spread {spread:.1f} too wide"))
        if why:
            log("skipped", f"Skipped {sym}: {why}")
            continue
        group = next((g for g in CONFIG["correlation_groups"] if sym in g), [])
        risk_pct = CONFIG["risk_pct"] / (1 + sum(s + SUFFIX in open_syms for s in group))
        if price.get("lossTickValue"):  # live value of one tick, already in ZAR
            pip_value = price["lossTickValue"] * pip / spec["tickSize"]
        else:
            fx = await conn.get_symbol_price("USDZAR" + SUFFIX)
            pip_value = spec["contractSize"] * pip * fx["ask"]
        sl_pips = abs(sig["entry"] - sig["sl"]) / pip
        lots = risk.lots(info["balance"], sl_pips, pip_value, spec, risk_pct)
        if not lots:
            log("skipped", f"Skipped {sym}: minimum lot would exceed your risk")
            continue
        STATE["used"] = (STATE["used"] + [sig["id"]])[-100:]
        save()  # before sending, so a timeout can't double-enter
        side = "BUY" if sig["side"] == 1 else "SELL"
        text = f"{side} {sym} {lots} lots, SL {sig['sl']:.{spec['digits']}f}, TP {sig['tp']:.{spec['digits']}f}"
        if not LIVE:
            log("executed", "PAPER " + text)
            continue
        send = conn.create_market_buy_order if sig["side"] == 1 else conn.create_market_sell_order
        await send(name, lots, round(sig["sl"], spec["digits"]), round(sig["tp"], spec["digits"]), {"comment": "AlgoEA"})
        log("executed", text)
        positions = await conn.get_positions()

async def tick(conn, risk):
    """Fast refresh of account, positions and prices between strategy scans."""
    info = await conn.get_account_information()
    LIVE_VIEW.update(account=info, positions=await conn.get_positions())
    for sym in CONFIG["symbols"]:
        p = await conn.get_symbol_price(sym + SUFFIX)
        LIVE_VIEW["scanner"].get(sym, {}).update(bid=p["bid"], ask=p["ask"],
            spread=round((p["ask"] - p["bid"]) / CONFIG["pip"][sym], 1))
    try: LIVE_VIEW["usdzar"] = (await conn.get_symbol_price("USDZAR" + SUFFIX))["bid"]
    except Exception: LIVE_VIEW["usdzar"] = None
    locked = risk.lockout(info["equity"], datetime.now(timezone.utc)) if info["currency"] == "ZAR" else None
    if locked: log("error", f"Locked {STATE['day']['key']}: {locked}")
    LIVE_VIEW["locked"] = locked

async def run_bot():
    delays, fails, api = [5, 15, 30], 0, None
    while True:
        conn = None
        try:
            from metaapi_cloud_sdk import MetaApi
            api = api or MetaApi(os.environ["METAAPI_TOKEN"])
            account = await api.metatrader_account_api.get_account(os.environ["METAAPI_ACCOUNT_ID"])
            if account.state != "DEPLOYED":
                await account.deploy()
            await account.wait_connected()
            conn = account.get_rpc_connection()
            await conn.connect()
            await conn.wait_synchronized()
            if fails: log("info", "MetaAPI reconnected")
            while True:
                await cycle(account, conn, RiskManager())
                fails = 0
                for _ in range(CONFIG["poll_seconds"] // 10):
                    await tick(conn, RiskManager())
                    await asyncio.sleep(10)
        except Exception as e:
            LIVE_VIEW["connected"] = False
            log("error", f"MetaAPI: {type(e).__name__}: {e}")
            if conn:
                try: await conn.close()
                except Exception: pass
            await asyncio.sleep(delays[min(fails, 2)])
            fails += 1

# ---------- web ----------
@asynccontextmanager
async def lifespan(_):
    task = asyncio.create_task(run_bot())
    yield
    task.cancel()

app = FastAPI(lifespan=lifespan)

def auth(pin):
    if not PIN or not hmac.compare_digest(pin.encode(), PIN.encode()):
        raise HTTPException(403, "Wrong PIN, or UI_ACCESS_PIN is not set")

@app.get("/")
def home():
    return FileResponse(os.path.join(os.path.dirname(__file__), "dashboard.html"))

@app.get("/health")
def health():
    return {"ok": True}

@app.get("/api/status")
async def status(x_pin: str = Header("")):
    auth(x_pin)
    return {**LIVE_VIEW, "bot_on": STATE["bot_on"], "live": LIVE, "logs": STATE["logs"][::-1][:50],
            "day": STATE.get("day"), "week": STATE.get("week"), "config": {k: CONFIG[k] for k in EDITABLE}}

@app.post("/api/config")
async def configure(body: dict, x_pin: str = Header("")):
    auth(x_pin)
    try:
        new = {k: body[k] for k in EDITABLE if k in body}
        for k, (lo, hi) in LIMITS.items():
            if k in new:
                new[k] = min(hi, max(lo, float(new[k])))
        if new.get("lot_mode", "fixed") not in ("fixed", "auto_risk"):
            raise ValueError
        for a, b in new.get("blackouts", []):
            datetime.strptime(a, "%Y-%m-%d %H:%M"), datetime.strptime(b, "%Y-%m-%d %H:%M")
    except (ValueError, TypeError):
        raise HTTPException(400, "Invalid settings")
    CONFIG.update(new)
    STATE["config"].update(new)
    save()
    return {"ok": True}

@app.post("/api/toggle")
async def toggle(body: dict, x_pin: str = Header("")):
    auth(x_pin)
    STATE["bot_on"] = body.get("bot_on") is True
    save()
    return {"bot_on": STATE["bot_on"]}

@app.get("/api/positions")
async def get_positions(x_pin: str = Header("")):
    auth(x_pin)
    return LIVE_VIEW["positions"]

@app.get("/api/scanner")
async def get_scanner(x_pin: str = Header("")):
    auth(x_pin)
    return LIVE_VIEW["scanner"]

@app.get("/api/logs")
async def get_logs(x_pin: str = Header("")):
    auth(x_pin)
    return STATE["logs"][::-1]

def static(name):  # fixed file names only
    return lambda: FileResponse(os.path.join(os.path.dirname(os.path.abspath(__file__)), name))

for f in ("manifest.json", "sw.js", "icon-192.png", "icon-512.png"):
    app.get("/" + f)(static(f))

if __name__ == "__main__":
    import uvicorn
    uvicorn.run(app, host="0.0.0.0", port=int(os.getenv("PORT", 8000)))
