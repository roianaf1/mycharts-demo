# -*- coding: utf-8 -*-
"""MyCharts - stage 1. Local server (Python standard library only)."""
import csv, http.cookiejar, io, json, math, os, re, struct, sys, threading, time, webbrowser, zipfile, zlib
import demo_trader
import urllib.error, urllib.parse, urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

BASE = os.path.dirname(os.path.abspath(__file__))
CONFIG = os.path.join(BASE, "config.json")      # API keys - never share this file
USERDATA = os.path.join(BASE, "userdata.json")  # watchlists + drawings
PORT = int(os.environ.get("MYCHARTS_PORT", "8765"))
API = os.environ.get("MYCHARTS_API", "https://data.alpaca.markets")
TRADING = os.environ.get("MYCHARTS_TRADING", "https://paper-api.alpaca.markets")   # paper keys work here (company names)
YAHOO = os.environ.get("MYCHARTS_YAHOO", "https://query1.finance.yahoo.com")
SP500_URL = os.environ.get("MYCHARTS_SP500", "https://raw.githubusercontent.com/datasets/s-and-p-500-companies/main/data/constituents.csv")
QQQ_WIKI_URL = os.environ.get("MYCHARTS_QQQ_URL", "https://en.wikipedia.org/wiki/Nasdaq-100")
LIB_FILES = {"/lib/lightweight-charts.js": "lightweight-charts.js"}
SP500_CACHE = os.path.join(BASE, "sp500_cache.json")
LISTS_CACHE = os.path.join(BASE, "lists_cache.json")
INTEL_CACHE = os.path.join(BASE, "intel_cache.json")
LOGOS_DIR = os.path.join(BASE, "logos_cache")
SYM_RE = re.compile(r"^[A-Z0-9^.=/_-]{1,16}$")
MARKET_SYMBOLS = [
    "SPX", "S5FI", "VOO", "SPY", "RSP", "QQQ", "DIA", "IWM", "VIX", "DXY",
    "USD/ILS", "BTCUSD", "ETHUSD", "OIL_CRU", "USOIL", "NATGAS", "GOLD", "SLV",
    "URNM", "US02Y", "US03Y", "US05Y", "US10Y", "US30Y", "US03MY", "ACWI", "GLD",
]
ALIASES = {
    "SPX": ("^GSPC", "S&P 500 Index", "Index"),
    "NDX": ("^NDX", "Nasdaq 100 Index", "Index"),
    "DJI": ("^DJI", "Dow Jones Industrial Average", "Index"),
    "RUT": ("^RUT", "Russell 2000 Index", "Index"),
    "VIX": ("^VIX", "CBOE Volatility Index", "Index"),
    "DXY": ("DX-Y.NYB", "US Dollar Index", "Currency"),
    "USD/ILS": ("USDILS=X", "USD / ILS", "Forex"),
    "BTCUSD": ("BTC-USD", "Bitcoin USD", "Crypto"),
    "ETHUSD": ("ETH-USD", "Ethereum USD", "Crypto"),
    "OIL_CRU": ("CL=F", "Crude Oil Futures", "Commodities"),
    "USOIL": ("CL=F", "US Oil WTI Futures", "Commodities"),
    "US02Y": ("^UST2Y", "US 2-Year Treasury Yield", "Rates"),
    "US03Y": ("^UST3Y", "US 3-Year Treasury Yield", "Rates"),
    "US05Y": ("^FVX", "US 5-Year Treasury Yield", "Rates"),
    "US10Y": ("^TNX", "US 10-Year Treasury Yield", "Rates"),
    "US30Y": ("^TYX", "US 30-Year Treasury Yield", "Rates"),
    "US03MY": ("^IRX", "US 3-Month Treasury Yield", "Rates"),
    "GOLD": ("GC=F", "Gold Futures", "Commodities"),
    "SILVER": ("SI=F", "Silver Futures", "Commodities"),
    "OIL": ("CL=F", "Crude Oil WTI Futures", "Commodities"),
    "NATGAS": ("NG=F", "Natural Gas Futures", "Commodities"),
    "BTC": ("BTC-USD", "Bitcoin USD", "Crypto"),
    "ETH": ("ETH-USD", "Ethereum USD", "Crypto"),
    "SOL": ("SOL-USD", "Solana USD", "Crypto"),
    "EURUSD": ("EURUSD=X", "EUR / USD", "Forex"),
}
FRED_YIELD_SERIES = {"US02Y": "DGS2", "US03Y": "DGS3"}
def is_yahoo_sym(sym):
    return sym in ALIASES or any(ch in sym for ch in "^=-/")
def yahoo_ticker(sym):
    return ALIASES[sym][0] if sym in ALIASES else re.sub(r"\.([A-Z])$", r"-\1", sym)
DEFAULT_DATA = {"lists": [{"name": "מדדי השוק", "color": "#0044ff", "symbols": MARKET_SYMBOLS}],
                "drawings": {}, "settings": {}}
LOCK = threading.Lock()
CACHE = {}
BACKUP_DIR = os.path.join(BASE, "backups")
BACKUP_KEEP = 60

def backup_file(path):
    """Keep timestamped copies of an important file before it is replaced."""
    try:
        if not os.path.isfile(path):
            return
        os.makedirs(BACKUP_DIR, exist_ok=True)
        prefix = os.path.basename(path) + "."
        dst = os.path.join(BACKUP_DIR, prefix + time.strftime("%Y%m%d-%H%M%S") + ".bak")
        if not os.path.exists(dst):
            import shutil
            shutil.copy2(path, dst)
        names = sorted(f for f in os.listdir(BACKUP_DIR) if f.startswith(prefix) and f.endswith(".bak"))
        for old in names[:-BACKUP_KEEP]:
            try:
                os.remove(os.path.join(BACKUP_DIR, old))
            except OSError:
                pass
    except OSError:
        pass

def latest_backup(path):
    """Newest backup copy that still holds watchlists, or None."""
    prefix = os.path.basename(path) + "."
    try:
        names = sorted(f for f in os.listdir(BACKUP_DIR) if f.startswith(prefix) and f.endswith(".bak"))
    except OSError:
        return None
    for n in reversed(names):
        try:
            with open(os.path.join(BACKUP_DIR, n), encoding="utf-8") as f:
                obj = json.load(f)
            if isinstance(obj, dict) and isinstance(obj.get("lists"), list) and obj["lists"]:
                return obj
        except (OSError, ValueError):
            continue
    return None

def read_json(path, default):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return default
    except (ValueError, OSError):
        # keep a copy of a damaged file instead of silently overwriting it
        try:
            os.replace(path, path + ".damaged")
        except OSError:
            pass
        return default

def write_json(path, obj, backup=False):
    with LOCK:
        if backup:
            backup_file(path)
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(obj, f, ensure_ascii=False, indent=1)
        os.replace(tmp, path)

def load_user_data():
    data = read_json(USERDATA, None)
    if not isinstance(data, dict) or not isinstance(data.get("lists"), list):
        restored = latest_backup(USERDATA)   # never fall back to an empty file while a backup exists
        if restored is not None:
            data = restored
            try:
                write_json(USERDATA, data)
            except OSError:
                pass
    if not isinstance(data, dict):
        data = {"lists": [], "drawings": {}, "settings": {}}
    lists = data.get("lists")
    if not isinstance(lists, list):
        lists = []
    changed = False
    replaced = False
    migrated = []
    market_list = {"name": "מדדי השוק", "color": "#0044ff", "symbols": list(MARKET_SYMBOLS)}
    for watchlist in lists:
        if isinstance(watchlist, dict) and watchlist.get("name") in ("רשימה אדומה", "מדדי השוק"):
            if not replaced:
                migrated.append(market_list)
                replaced = True
        else:
            migrated.append(watchlist)
    if not replaced:
        migrated.insert(0, market_list)
        changed = True
    changed = migrated != lists
    if changed:
        data["lists"] = migrated
        data.setdefault("drawings", {})
        data.setdefault("settings", {})
        write_json(USERDATA, data, backup=True)
    elif "lists" not in data:
        data["lists"] = migrated
    return data

# ---------- New York exchange time (including daylight-saving transitions) ----------
def nth_sunday(year, month, n):
    d = datetime(year, month, 1)
    return d + timedelta(days=(6 - d.weekday()) % 7 + 7 * (n - 1))

def to_ny(dt_utc):
    start = nth_sunday(dt_utc.year, 3, 2).replace(hour=7, tzinfo=timezone.utc)
    end = nth_sunday(dt_utc.year, 11, 1).replace(hour=6, tzinfo=timezone.utc)
    hours = -4 if start <= dt_utc < end else -5
    return (dt_utc + timedelta(hours=hours)).replace(
        tzinfo=timezone(timedelta(hours=hours), "EDT" if hours == -4 else "EST"))

def parse_ts(s):
    return datetime.strptime(s[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc)

def iso(dt):
    return dt.strftime("%Y-%m-%dT%H:%M:%SZ")

def now_utc():
    return datetime.now(timezone.utc)

def in_session(ny):
    return ny.weekday() < 5 and 570 <= ny.hour * 60 + ny.minute < 960

# ---------- Alpaca ----------
class ApiError(Exception):
    pass

def keys():
    c = read_json(CONFIG, {})
    return c.get("key", ""), c.get("secret", "")

def gemini_key():
    return (read_json(CONFIG, {}).get("gemini_key") or "").strip()

def api_get(path, params, host=None):
    k, s = keys()
    req = urllib.request.Request((host or API) + path + "?" + urllib.parse.urlencode(params),
                                 headers={"APCA-API-KEY-ID": k, "APCA-API-SECRET-KEY": s})
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            return json.loads(r.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        body = e.read().decode("utf-8", "replace")[:200]
        if e.code in (401, 403) and "subscription" not in body:
            raise ApiError("המפתחות נדחו. בדוק אותם בהגדרות.")
        if e.code == 429:
            raise ApiError("יותר מדי בקשות. התוכנה תנסה שוב.")
        raise ApiError("שגיאה %s מספק הנתונים: %s" % (e.code, body))
    except (urllib.error.URLError, OSError, ValueError) as e:
        raise ApiError("אין תקשורת עם ספק הנתונים (%s)" % e)

def get_symbols(path, symbols, params):
    """Multi symbol request; a symbol the provider rejects is dropped and the rest are retried."""
    symbols = list(symbols)
    while symbols:
        try:
            return api_get(path, dict(params, symbols=",".join(symbols))), symbols
        except ApiError as e:
            m = re.search(r"invalid symbol: ([A-Z.]+)", str(e))
            if not m or m.group(1) not in symbols:
                raise
            symbols.remove(m.group(1))
    return {}, []

def fetch_bars(symbols, timeframe, start, end, feed, adjustment="split"):
    out, token = {}, None
    for _ in range(40):
        p = {"timeframe": timeframe, "start": iso(start), "end": iso(end), "feed": feed,
             "adjustment": adjustment, "limit": 10000}
        if token:
            p["page_token"] = token
        data, symbols = get_symbols("/v2/stocks/bars", symbols, p)
        for sym, bars in (data.get("bars") or {}).items():
            out.setdefault(sym, []).extend(bars)
        token = data.get("next_page_token")
        if not token:
            return out
    raise ApiError("יותר מדי נתונים בבקשה אחת")

def cached(key, ttl, fn):
    hit = CACHE.get(key)
    if hit and time.time() - hit[0] < ttl:
        return hit[1]
    val = fn()
    CACHE[key] = (time.time(), val)
    return val

def snapshots(symbols, feed="iex"):
    out = {}
    for i in range(0, len(symbols), 100):
        data, _ = get_symbols("/v2/stocks/snapshots", symbols[i:i + 100], {"feed": feed})
        out.update(data.get("snapshots", data))
    return out

def daily_recent(symbols):
    def load():
        out = {}
        for i in range(0, len(symbols), 100):
            n = now_utc()
            out.update(fetch_bars(symbols[i:i + 100], "1Day", n - timedelta(days=15),
                                  n - timedelta(minutes=16), "sip"))
        return out
    return cached(("recent", tuple(symbols)), 60, load)

def session_phase(ny=None):
    ny = ny or to_ny(now_utc())
    if ny.weekday() >= 5:
        return "night"
    m = ny.hour * 60 + ny.minute
    if 240 <= m < 570:
        return "pre"
    if 570 <= m < 960:
        return "reg"
    if 960 <= m < 1200:
        return "post"
    return "night"

def quote_from(daily, snap, now):
    """Regular session: live IEX price. Otherwise: official (SIP) daily close + extended/overnight change."""
    rows = [(b["t"][:10], b["c"]) for b in daily]
    trade = (snap or {}).get("latestTrade")
    ny = to_ny(now)
    phase = session_phase(ny)
    t_ny = to_ny(parse_ts(trade["t"])) if trade else None
    today = ny.strftime("%Y-%m-%d")
    if trade and in_session(ny) and t_ny.strftime("%Y-%m-%d") == today:
        prev = [c for d, c in rows if d < today]
        if prev:
            return {"last": trade["p"], "prev": prev[-1], "ext": None, "extPrice": None, "phase": phase, "live": True}
    done = rows
    if ny.weekday() < 5 and ny.hour * 60 + ny.minute < 960 + 16:
        done = [r for r in rows if r[0] < today]   # today's bar is not final yet
    if len(done) < 2:
        return None
    day, last = done[-1]
    ext, ext_p = None, None
    if trade:
        d = t_ny.strftime("%Y-%m-%d")
        # today's daily bar is final only after 16:16 ET (SIP delay). Before that an after-hours trade
        # from today must not be compared with yesterday's close (that would show a false change).
        partial_today = any(r[0] == today for r in rows) and not (done and done[-1][0] == today)
        same_day_ext = d == day and (t_ny.hour >= 16 or t_ny.hour < 9 or (t_ny.hour == 9 and t_ny.minute < 30))
        if same_day_ext or (d > day and not partial_today):
            ext_p = trade["p"]
            ext = (ext_p / last - 1) * 100
    return {"last": last, "prev": done[-2][1], "ext": ext, "extPrice": ext_p, "phase": phase, "live": False}

def yahoo_quotes_parallel(syms):
    out = {}
    if not syms:
        return out
    def worker(s):
        try:
            q = yahoo_quote(s)
            if q:
                return s, q
        except Exception:
            pass
        return s, None
    # Run concurrent fetches (cached for 10s per symbol)
    results = []
    lock = threading.Lock()
    def run(s):
        r = worker(s)
        with lock:
            results.append(r)
    threads = [threading.Thread(target=run, args=(s,), daemon=True) for s in syms]
    for t in threads:
        t.start()
    for t in threads:
        t.join(timeout=8)
    for s, q in results:
        out[s] = q
    for s in syms:
        if s not in out:
            out[s] = None
    return out

def yahoo_quote_from_row(q, phase):
    """Convert one v7/finance/quote row to the app's quote shape."""
    try:
        last = float(q.get("regularMarketPrice"))
    except (TypeError, ValueError):
        return None
    prev = q.get("regularMarketPreviousClose")
    try:
        prev = float(prev) if prev is not None else last
    except (TypeError, ValueError):
        prev = last
    ext, ext_p = None, None
    try:
        raw = q.get("preMarketPrice") if phase == "pre" else (
            q.get("postMarketPrice") if phase in ("post", "night") else None)
        # reject a missing or clearly wrong extended price (it would show a false change)
        if raw is not None and last > 0 and 0.5 * last < float(raw) < 1.5 * last:
            ext_p = float(raw)
            ext = (ext_p / last - 1) * 100
    except (TypeError, ValueError):
        ext_p = None
    return {"last": last, "prev": prev, "ext": ext, "extPrice": ext_p, "phase": phase, "live": True}

def yahoo_quotes_batch(syms):
    """All Yahoo quotes in one request (much faster than one request per symbol); falls back per missing symbol."""
    phase = session_phase()
    tick = {s: yahoo_ticker(s) for s in syms}
    rev = {t.upper(): s for s, t in tick.items()}
    rows_by_sym = {}
    chunk = list(tick.items())
    for i in range(0, len(chunk), 50):
        tickers = [t for _, t in chunk[i:i + 50]]
        for yhost in ("https://query1.finance.yahoo.com", "https://query2.finance.yahoo.com"):
            try:
                d = yahoo_get_json(yhost + "/v7/finance/quote?symbols=" + urllib.parse.quote(",".join(tickers)))
                rows = (d.get("quoteResponse") or {}).get("result") or []
                for q in rows:
                    s = rev.get((q.get("symbol") or "").upper())
                    if s:
                        rows_by_sym[s] = q
                if rows:
                    break
            except Exception:
                pass
    out, missing = {}, []
    for s in syms:
        q = rows_by_sym.get(s)
        item = yahoo_quote_from_row(q, phase) if q else None
        if item:
            out[s] = item
        else:
            missing.append(s)
    if missing:
        out.update(yahoo_quotes_parallel(missing))
    for s in syms:
        out.setdefault(s, None)
    return out

def yahoo_quotes_cached(syms):
    return cached(("yquotes_batch", tuple(sorted(syms))), 5, lambda: yahoo_quotes_batch(syms))

def get_quotes(symbols):
    wants_s5fi = "S5FI" in symbols
    y_syms = [s for s in symbols if s != "S5FI" and is_yahoo_sym(s)]
    a_syms = [s for s in symbols if s != "S5FI" and not is_yahoo_sym(s)]
    out = {}
    phase = session_phase()
    if a_syms:
        # Outside the regular session the IEX snapshot has no real extended-hours price and the SIP
        # close is delayed; Yahoo gives the regular close together with the pre/post-market price.
        if phase != "reg" or not all(keys()):
            for s, q in yahoo_quotes_cached(a_syms).items():
                if q:
                    out[s] = q
        rest = [s for s in a_syms if s not in out]
        if rest and all(keys()):
            try:
                daily = daily_recent(rest)
                snaps = cached(("snap", tuple(rest)), 4, lambda: snapshots(rest))
                now = now_utc()
                for s in rest:
                    q = quote_from(daily.get(s, []), snaps.get(s), now)
                    if q:
                        out[s] = q
            except ApiError:
                for s, q in yahoo_quotes_cached(rest).items():   # Alpaca down: use the fallback source
                    if q:
                        out[s] = q
    if y_syms:
        out.update(yahoo_quotes_cached(y_syms))
    if wants_s5fi:
        breadth = MARKET.get("s5fi") or {}
        value = breadth.get("value") if not breadth.get("error") else None
        out["S5FI"] = ({"last": float(value), "prev": float(value), "ext": None,
                        "extPrice": None, "phase": session_phase(), "live": False}
                       if value is not None else None)
        if value is not None and breadth.get("previous") is not None:
            out["S5FI"]["prev"] = float(breadth["previous"])
    return out

TF = {
    "1": ("1Min", 3), "5": ("5Min", 12), "15": ("15Min", 40), "30": ("30Min", 80),
    "60": ("30Min", 180), "65": ("5Min", 60), "240": ("1Hour", 365), "390": ("1Hour", 365),
    "D": ("1Day", 4000), "W": ("1Week", 4000), "M": ("1Month", 7000), "Y": ("1Month", 7000)
}

def _bar_sess(ny):
    if ny.weekday() >= 5:
        return "night"
    m = ny.hour * 60 + ny.minute
    if 240 <= m < 570:
        return "pre"
    if 570 <= m < 960:
        return "reg"
    if 960 <= m < 1200:
        return "post"
    return "night"

def to_candles(raw, tf, ext=False):
    out = []
    for b in raw:
        ny = to_ny(parse_ts(b["t"]))
        sess = in_session(ny)
        bsess = _bar_sess(ny)
        bar_epoch = None
        if tf in ("D", "W", "M", "Y"):
            label = (b["t"][:4] + "-01-01") if tf == "Y" else ((b["t"][:7] + "-01") if tf == "M" else b["t"][:10])
            is_ext = False
        else:
            if not ext and not sess:
                continue
            is_ext = not sess
            mins = ny.hour * 60 + ny.minute
            if tf == "60":
                m = ((mins - 570) // 60) * 60 + 570 if sess else (mins // 60) * 60
                ny = ny.replace(hour=max(0, m // 60), minute=m % 60)
            elif tf == "65":
                if sess:
                    m = ((mins - 570) // 65) * 65 + 570
                elif 240 <= mins < 570:
                    m = ((mins - 240) // 65) * 65 + 240
                elif 960 <= mins < 1200:
                    m = ((mins - 960) // 65) * 65 + 960
                else:
                    m = (mins // 65) * 65
                ny = ny.replace(hour=max(0, min(23, m // 60)), minute=m % 60)
            elif tf == "240":
                m = ((mins - 570) // 240) * 240 + 570 if sess else (mins // 240) * 240
                ny = ny.replace(hour=max(0, m // 60), minute=m % 60)
            elif tf == "390":
                if sess:
                    m = 570
                elif 240 <= mins < 570:
                    m = 240
                elif 960 <= mins < 1200:
                    m = 960
                else:
                    m = 0
                ny = ny.replace(hour=m // 60, minute=m % 60)
            label = ny.strftime("%Y-%m-%d %H:%M")
            bar_epoch = int(ny.timestamp())
        if out and out[-1]["t"] == label and (bar_epoch is None or out[-1].get("epoch") == bar_epoch):
            c = out[-1]
            c["h"], c["l"], c["c"] = max(c["h"], b["h"]), min(c["l"], b["l"]), b["c"]
            c["v"] += b["v"]
        else:
            item = {"t": label, "o": b["o"], "h": b["h"], "l": b["l"], "c": b["c"], "v": b["v"]}
            if bar_epoch is not None:
                item["epoch"] = bar_epoch
            if is_ext:
                item["ext"] = True
                item["sess"] = bsess
            out.append(item)
    return out

def sanitize_candles(candles):
    """Remove erroneous dark-pool / Form-T outlier wicks (e.g., 195.95 spike on 2024-08-02)."""
    n = len(candles)
    if n < 3:
        return candles
    out = []
    for i, c in enumerate(candles):
        c = dict(c)
        top = max(c["o"], c["c"])
        bot = min(c["o"], c["c"])
        prev_h = candles[i - 1]["h"] if i > 0 else top
        next_h = candles[i + 1]["h"] if i + 1 < n else top
        prev_l = candles[i - 1]["l"] if i > 0 else bot
        next_l = candles[i + 1]["l"] if i + 1 < n else bot
        nbr_h = max(prev_h, next_h)
        nbr_l = min(prev_l, next_l)
        if top > 0 and c["h"] > top * 1.22 and c["h"] > nbr_h * 1.18:
            c["h"] = round(max(top, nbr_h * 1.02), 4)
        if bot > 0 and c["l"] < bot * 0.78 and c["l"] < nbr_l * 0.82:
            c["l"] = round(min(bot, nbr_l * 0.98), 4)
        c["h"] = max(c["h"], c["o"], c["c"])
        c["l"] = min(c["l"], c["o"], c["c"])
        out.append(c)
    return out

def get_candles(sym, tf, ext=False):
    atf, days = TF[tf]
    # For Daily/Weekly/Monthly/Yearly, cross-verify with clean Yahoo OHLC so bad SIP wicks (e.g. 195.95) never appear
    if tf in ("D", "W", "M", "Y"):
        y_cs = []
        try:
            y_cs = yahoo_candles(sym, tf, ext=False)
        except Exception:
            y_cs = []
        if y_cs:
            candles = list(y_cs)
            if all(keys()):
                snap = cached(("snap1", sym), 4, lambda: snapshots([sym])).get(sym) or {}
                trade, day = snap.get("latestTrade"), snap.get("dailyBar")
                if trade and in_session(to_ny(now_utc())):
                    d = to_ny(parse_ts(trade["t"]))
                    if d.date() == to_ny(now_utc()).date():
                        label = (d.strftime("%Y-01-01") if tf == "Y" else (d.strftime("%Y-%m-01") if tf == "M" else d.strftime("%Y-%m-%d")))
                        last = candles[-1]
                        same = (last["t"] == label if tf in ("D", "M", "Y") else
                                (d.date() - datetime.strptime(last["t"], "%Y-%m-%d").date()).days < 7)
                        p = trade["p"]
                        if same and 0.65 * last["c"] < p < 1.45 * last["c"]:
                            last["c"] = p
                            last["h"], last["l"] = max(last["h"], p), min(last["l"], p)
                        elif not same and day and 0.65 * last["c"] < p < 1.45 * last["c"]:
                            candles.append({"t": label, "o": day["o"], "h": max(day["h"], p),
                                            "l": min(day["l"], p), "c": p, "v": day["v"]})
            return sanitize_candles(candles)

    def history():
        n = now_utc()
        return fetch_bars([sym], atf, n - timedelta(days=days), n - timedelta(minutes=16), "sip").get(sym, [])
    raw = list(cached(("hist", sym, tf), 60, history))
    if tf not in ("D", "W", "M"):   # fill the last 16 minutes from the free live exchange (IEX)
        n = now_utc()
        tail = cached(("tail", sym, tf), 10, lambda: fetch_bars(
            [sym], atf, n - timedelta(minutes=45), n, "iex").get(sym, []))
        seen = {b["t"] for b in raw}
        raw += [b for b in tail if b["t"] not in seen]
        if ext and tf in ("1", "5", "15", "30"):
            # IEX has no pre/post-market bars and SIP is delayed 16 minutes, so take the recent
            # extended-hours bars from Yahoo (includePrePost=true)
            ytail = cached(("ytail", sym, tf), 15, lambda: yahoo_recent_bars(sym, tf, n))
            seen = {b["t"] for b in raw}
            raw += [b for b in ytail if b["t"] not in seen]
        raw.sort(key=lambda b: b["t"])
    candles = sanitize_candles(to_candles(raw, tf, ext=ext))
    if tf in ("D", "W", "M") and candles:
        snap = cached(("snap1", sym), 4, lambda: snapshots([sym])).get(sym) or {}
        trade, day = snap.get("latestTrade"), snap.get("dailyBar")
        if trade and in_session(to_ny(now_utc())):
            d = to_ny(parse_ts(trade["t"]))
            if d.date() == to_ny(now_utc()).date():
                label = d.strftime("%Y-%m-01") if tf == "M" else d.strftime("%Y-%m-%d")
                last = candles[-1]
                same = (last["t"] == label if tf in ("D", "M") else
                        (d.date() - datetime.strptime(last["t"], "%Y-%m-%d").date()).days < 7)
                p = trade["p"]
                if same and 0.65 * last["c"] < p < 1.45 * last["c"]:
                    last["c"] = p
                    last["h"], last["l"] = max(last["h"], p), min(last["l"], p)
                elif not same and day and 0.65 * last["c"] < p < 1.45 * last["c"]:
                    candles.append({"t": label, "o": day["o"], "h": day["h"], "l": day["l"],
                                    "c": p, "v": day["v"]})
    return candles

YAHOO_TF = {
    "1": ("1m", "7d"), "5": ("5m", "30d"), "15": ("15m", "60d"), "30": ("30m", "60d"),
    "60": ("1h", "2y"), "65": ("5m", "60d"), "240": ("1h", "2y"), "390": ("1h", "2y"),
    "D": ("1d", "max"), "W": ("1wk", "max"), "M": ("1mo", "max"), "Y": ("1mo", "max")
}

def yahoo_fetch_chart(ticker, interval, rng, ext=False, events=None):
    # range=max returns a sampled (quarterly) series; period1/period2 returns the complete history since the first trading day
    span = ("period1=0&period2=%d" % int(time.time())) if rng == "max" else ("range=" + rng)
    url = f"{YAHOO}/v8/finance/chart/{urllib.parse.quote(ticker)}?{span}&interval={interval}"
    if ext:
        url += "&includePrePost=true"
    if events:
        url += "&events=" + events
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            data = json.loads(r.read().decode("utf-8"))
    except (urllib.error.URLError, OSError, ValueError) as e:
        raise ApiError("Yahoo: אין תקשורת (%s)" % e)
    res = (data.get("chart") or {}).get("result")
    if not res:
        raise ApiError("Yahoo: סימול לא נמצא (%s)" % ticker)
    return res[0]

def chart_raw(res):
    """Yahoo chart result -> raw bars in the same shape as Alpaca bars."""
    ts_list = res.get("timestamp") or []
    q = (res.get("indicators") or {}).get("quote", [{}])[0]
    opens, highs, lows, closes, vols = q.get("open", []), q.get("high", []), q.get("low", []), q.get("close", []), q.get("volume", [])
    raw = []
    for idx, ts in enumerate(ts_list):
        if idx >= len(closes):
            break
        o, h, l, c = opens[idx], highs[idx], lows[idx], closes[idx]
        if None in (o, h, l, c):
            continue
        v = vols[idx] if idx < len(vols) and vols[idx] is not None else 0
        dt = datetime.fromtimestamp(ts, tz=timezone.utc)
        raw.append({"t": iso(dt), "o": round(float(o), 4), "h": round(float(h), 4),
                    "l": round(float(l), 4), "c": round(float(c), 4), "v": int(v)})
    return raw

def yahoo_recent_bars(sym, tf, now):
    """Recent Yahoo bars including pre/post market (last ~45 minutes) for the live edge of intraday charts."""
    try:
        res = yahoo_fetch_chart(yahoo_ticker(sym), YAHOO_TF[tf][0], "1d", ext=True)
    except ApiError:
        return []
    start, end = iso(now - timedelta(minutes=45)), iso(now + timedelta(seconds=90))
    return [b for b in chart_raw(res) if start <= b["t"] <= end]

def yahoo_candles(sym, tf, ext=False):
    ticker = yahoo_ticker(sym)
    interval, rng = YAHOO_TF[tf]
    def load():
        return chart_raw(yahoo_fetch_chart(ticker, interval, rng, ext=ext))
    raw = cached(("ybars", ticker, tf, ext), 30 if tf in ("1", "5", "15", "30") else 60, load)
    # Crypto / Forex / Futures trade ~24h, so treat as active unless regular equity index
    is_24h = any(ch in ticker for ch in "-=") or ext
    return to_candles(raw, tf, ext=is_24h)

def yahoo_quote(sym):
    if sym in FRED_YIELD_SERIES:
        return cached(("fred-yield-quote", sym), 300, lambda: fred_yield_quote(sym))
    ticker = yahoo_ticker(sym)
    def load():
        phase = session_phase()
        is_eq = not is_yahoo_sym(sym)
        if is_eq and phase != "reg":
            res = yahoo_fetch_chart(ticker, "5m", "2d", ext=True)
            meta = res.get("meta") or {}
            last = meta.get("regularMarketPrice")
            prev = meta.get("chartPreviousClose") or meta.get("previousClose")
            if last is None or prev is None:
                return None
            last, prev = float(last), float(prev)
            ext_p = meta.get("preMarketPrice") if phase == "pre" else meta.get("postMarketPrice")
            ext = None
            if ext_p is not None and 0.5 * last < float(ext_p) < 1.5 * last:
                ext_p = float(ext_p)
                ext = (ext_p / last - 1) * 100
            else:
                ext_p = None
            return {"last": last, "prev": prev, "ext": ext, "extPrice": ext_p, "phase": phase, "live": True}
        res = yahoo_fetch_chart(ticker, "1d", "5d", ext=False)
        meta = res.get("meta") or {}
        closes = [c for c in ((res.get("indicators") or {}).get("quote", [{}])[0].get("close") or []) if c is not None]
        last = meta.get("regularMarketPrice") or (closes[-1] if closes else None)
        prev = meta.get("chartPreviousClose") or meta.get("previousClose") or (closes[-2] if len(closes) >= 2 else last)
        if last is None or prev is None:
            return None
        return {"last": float(last), "prev": float(prev), "ext": None, "extPrice": None, "phase": phase, "live": True}
    return cached(("yquote2", ticker), 10, load)

def get_bars_smart(sym, tf, ext=False):
    if sym == "S5FI":
        return s5fi_candles(tf)
    if sym in FRED_YIELD_SERIES:
        return fred_yield_candles(sym, tf)
    if is_yahoo_sym(sym):
        return sanitize_candles(yahoo_candles(sym, tf, ext=ext))
    alpaca_error = None
    if all(keys()):
        try:
            candles = get_candles(sym, tf, ext=ext)
            if candles:
                return candles
        except ApiError as e:
            alpaca_error = e
    try:
        return sanitize_candles(yahoo_candles(sym, tf, ext=ext))
    except ApiError as e:
        if alpaca_error:
            raise ApiError("לא התקבלו נתוני שוק אמיתיים מ-Alpaca או Yahoo (%s; %s)" % (alpaca_error, e))
        raise

SP500_FALLBACK = ("NVDA,AAPL,GOOGL,GOOG,MSFT,AMZN,AVGO,META,TSLA,BRK.B,LLY,MU,JPM,WMT,AMD,V,XOM,JNJ,INTC,MA,CSCO,BAC,ABBV,AMAT,ORCL,COST,PLTR,LRCX,CAT,GE,KO,UNH,CVX,HD,MS,PG,MRK,GS,NFLX,RTX,PANW,PM,DELL,WFC,GEV,TXN,KLAC,ANET,AXP,C,LIN,IBM,AMGN,TMO,CRWD,APH,VZ,MCD,TMUS,ADI,PEP,ABT,SCHW,BA,BLK,STX,DIS,SNDK,QCOM,TJX,NEE,ETN,UNP,WELL,BX,DE,GILD,T,BKNG,CRM,UBER,PFE,WDC,DHR,GLW,COP,PLD,LMT,PH,CB,ISRG,COF,BMY,SYK,NOW,VRTX,LOW,PGR,CVS,SBUX,SPGI,NEM,FTNT,APP,MO,HWM,MDT,ADP,ACN,BNY,SO,TT,GD,ADBE,ABNB,VRT,EQIX,MCK,PWR,PNC,FCX,USB,DUK,CEG,CME,MMM,DASH,CDNS,CSX,MAR,KKR,JCI,MRSH,WM,CMCSA,HCA,SHW,INTU,UPS,CMI,MNST,EMR,WMB,VLO,RCL,ELV,SPG,ITW,ICE,DDOG,HOOD,MPC,MCO,ROST,PSX,CTAS,NOC,AMT,TRV,ECL,MDLZ,SNPS,CVNA,REGN,HON,MSI,GM,AON,ORLY,FDX,NSC,SLB,CI,CL,COHR,APO,DLR,URI,HLT,BSX,EOG,HPE,PCAR,LITE,MPWR,KMI,AEP,TGT,TDG,APD,ALL,WBD,CRH,RSG,TFC,AJG,TEL,AFL,MET,NUE,NKE,PSA,COR,BKR,NXPI,GWW,GRMN,DAL,FIX,FAST,O,TER,D,CIEN,KEYS,AME,OXY,F,CAH,TRGP,SRE,OKE,LHX,NDAQ,CARR,FANG,ADSK,FITB,EW,CTVA,AZO,STT,PYPL,ETR,EBAY,DVN,WAB,ROK,XEL,AMP,VTR,BDX,XYZ,VST,EXC,AXON,HUM,IDXX,TTWO,MCHP,ARES,ODFL,WDAY,CBRE,PAYX,DHI,LYV,UAL,PRU,CMG,A,AIG,YUM,MSCI,KDP,COIN,SYY,WAT,ED,IBKR,ROP,CCL,IQV,HIG,PCG,PEG,STLD,VEEV,EXPE,NTAP,KVUE,ADM,VMC,HSY,KMB,MTB,IRM,EME,JBL,HBAN,TKO,WEC,KR,RJF,NTRS,IR,ACGL,EXR,MLM,TPR,CNC,GEHC,EQT,CCI,TDY,WTW,DXCM,EL,ON,CASY,BIIB,CFG,RMD,AEE,KHC,ZTS,CBOE,WSM,LVS,VICI,DTE,Q,ATO,MTD,DOV,OTIS,XYL,DG,FISV,WRB,HPQ,FE,CPRT,ES,HUBB,CINF,AVB,AWK,FSLR,FOX,FOXA,CNP,RF,PPL,PPG,VRSN,HAL,EIX,DGX,CTSH,LH,EQR,CPAY,SYF,SW,JBHT,DLTR,VRSK,WST,PHM,NRG,CHD,INCY,DRI,TROW,ULTA,PFG,KEY,VLTO,BRO,MRNA,L,RL,TPL,OMC,EXPD,STZ,STE,LUV,GPN,PKG,FFIV,FICO,CMS,AMCR,FIS,IP,IFF,FDXF,SNA,EXE,EFX,LEN,DOW,BG,CHTR,NI,TSN,SMCI,GIS,SBAC,LYB,DD,EVRG,ESS,BR,VTRS,GPC,FTV,WY,ZBH,ROL,TSCO,INVH,LNT,ZBRA,GEN,CHRW,CF,IEX,BBY,NDSN,LDOS,BEN,NVR,J,CDW,BALL,KIM,HST,NWS,MAA,PTC,AKAM,SWK,ALB,NWSA,TXT,MAS,LII,DOC,LULU,COO,REG,EG,ALLE,AIZ,BAX,MKC,GL,SOLV,IVZ,TRMB,HRL,AVY,DECK,ERIE,HAS,UDR,APA,BF.B,SJM,TYL,RVTY,HII,CRL,CLX,GNRC,BXP,ALGN,CSGP,PNW,IT,DVA,CPT,DPZ,GDDY,TECH,MGM,JKHY,PNR,SWKS,AES,WYNN,FRT,PSKY,APTV,UHS,FDS,HSIC,PODD,NCLH,AOS,ARE,TAP,BLDR,POOL,MOS,CAG,CPB,TTD").split(",")

QQQ_FALLBACK = ("NVDA,AAPL,MSFT,AMZN,AVGO,META,TSLA,GOOGL,GOOG,COST,NFLX,AMD,PLTR,TMUS,CSCO,LIN,PEP,INTU,TXN,ISRG,AMGN,QCOM,ADBE,BKNG,HON,AMAT,MU,LRCX,KLAC,ASML,PANW,APP,CRWD,ADI,ADP,MELI,GILD,SBUX,INTC,CMCSA,VRTX,CEG,SNPS,CDNS,ORLY,MAR,MRVL,CTAS,PYPL,REGN,MDLZ,PDD,CSX,ABNB,DASH,WDAY,PCAR,MNST,FTNT,ADSK,AXON,ROP,NXPI,CPRT,CHTR,FAST,KDP,PAYX,AEP,ODFL,EXC,BKR,ROST,TTWO,FANG,MSTR,EA,DXCM,XEL,KHC,CCEP,GEHC,CTSH,VRSK,CSGP,LULU,ZS,IDXX,DDOG,TEAM,BIIB,ON,CDW,MDB,GFS,ARM,ANSS,TTD,WBD,DLTR").split(",")

SECTOR_DEFS = [
    ("Information Technology", "XLK", "XLK - סקטור הטכנולוגיה"),
    ("Financials", "XLF", "XLF - סקטור הפיננסים"),
    ("Health Care", "XLV", "XLV - סקטור הבריאות"),
    ("Consumer Discretionary", "XLY", "XLY - סקטור הצריכה המחזורית"),
    ("Communication Services", "XLC", "XLC - סקטור התקשורת"),
    ("Industrials", "XLI", "XLI - סקטור התעשייה"),
    ("Consumer Staples", "XLP", "XLP - סקטור הצריכה הבסיסית"),
    ("Energy", "XLE", "XLE - סקטור האנרגיה"),
    ("Utilities", "XLU", "XLU - סקטור התשתיות"),
    ("Real Estate", "XLRE", "XLRE - סקטור הנדל\"ן"),
    ("Materials", "XLB", "XLB - סקטור החומרים"),
]

# ---------- Indicators (same definitions as TradingView: Wilder RMA) ----------
def rma(vals, n):
    out = [None] * len(vals)
    if len(vals) < n:
        return out
    prev = sum(vals[:n]) / n
    out[n - 1] = prev
    for i in range(n, len(vals)):
        prev = (prev * (n - 1) + vals[i]) / n
        out[i] = prev
    return out

def atr14(cs):
    tr = []
    for i, c in enumerate(cs):
        if i == 0:
            tr.append(c["h"] - c["l"])
        else:
            pc = cs[i - 1]["c"]
            tr.append(max(c["h"] - c["l"], abs(c["h"] - pc), abs(c["l"] - pc)))
    return rma(tr, 14)[-1]

def rsi14(closes):
    ups = [max(b - a, 0.0) for a, b in zip(closes, closes[1:])]
    downs = [max(a - b, 0.0) for a, b in zip(closes, closes[1:])]
    ru, rd = rma(ups, 14)[-1], rma(downs, 14)[-1]
    if ru is None:
        return None
    if rd == 0:
        return 100.0
    if ru == 0:
        return 0.0
    return 100 - 100 / (1 + ru / rd)

def sma_last(closes, n):
    return sum(closes[-n:]) / n if len(closes) >= n else None

def gap_close_stats(cs, min_size=0.5, lookback=1260):
    """Same logic as the Pine table: a gap counts as closed when price later returns to the
    previous candle's extreme (full close). Returns (closed, total)."""
    n = len(cs)
    hi = [c["h"] for c in cs]
    lo = [c["l"] for c in cs]
    total = closed = 0
    for j in range(1, min(lookback, n - 1) + 1):
        a = n - 1 - j                       # older candle; a+1 is the newer one
        if hi[a] < lo[a + 1] and lo[a + 1] - hi[a] >= min_size - 1e-9:
            total += 1
            if any(lo[k] <= hi[a] for k in range(a + 1, n)):
                closed += 1
        if lo[a] > hi[a + 1] and lo[a] - hi[a + 1] >= min_size - 1e-9:
            total += 1
            if any(hi[k] >= lo[a] for k in range(a + 1, n)):
                closed += 1
    return closed, total

def setting(name, default):
    try:
        v = float(read_json(USERDATA, DEFAULT_DATA).get("settings", {}).get(name, default))
        return v if 0 <= v <= 1e6 else default
    except (TypeError, ValueError, AttributeError):
        return default

# ---------- S&P 500 list (downloaded once a day, cached on disk) ----------
SP_LOCK = threading.Lock()
SP = {"tickers": None, "meta": {}, "date": None, "tried": 0.0}
SP_MIN, SP_MAX = 495, 510

def download_sp500():
    req = urllib.request.Request(SP500_URL, headers={"User-Agent": "Mozilla/5.0"})
    try:
        with urllib.request.urlopen(req, timeout=10) as r:
            text = r.read().decode("utf-8")
    except (urllib.error.URLError, OSError, ValueError):
        return None
    tickers, meta = [], {}
    for r in csv.DictReader(io.StringIO(text)):
        sym = (r.get("Symbol") or "").strip().upper()
        if SYM_RE.match(sym) and sym not in meta:
            tickers.append(sym)
            meta[sym] = [(r.get("Security") or "").strip(), (r.get("GICS Sector") or "").strip(),
                         (r.get("GICS Sub-Industry") or "").strip()]
    return (tickers, meta) if SP_MIN <= len(tickers) <= SP_MAX else None

def sp500_list(allow_network=False):
    with SP_LOCK:
        if SP["tickers"] is None:
            c = read_json(SP500_CACHE, {})
            t = c.get("tickers")
            if isinstance(t, list) and SP_MIN <= len(t) <= SP_MAX:
                SP.update(tickers=t, meta=c.get("meta") or {}, date=c.get("date"))
        today = to_ny(now_utc()).strftime("%Y-%m-%d")
        if allow_network and SP["date"] != today and time.time() - SP["tried"] > 600:
            SP["tried"] = time.time()
            got = download_sp500()
            if got:
                SP.update(tickers=got[0], meta=got[1], date=today)
                write_json(SP500_CACHE, {"date": today, "tickers": got[0], "meta": got[1]})
        return SP["tickers"] or SP500_FALLBACK

# ---------- Market-wide numbers, Multi-Source Fundamentals (Yahoo + Nasdaq + SEC + Finviz) & Daily Index Ranking ----------
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
SEC_UA = "MyChartsApp/1.0 (contact@mycharts.local)"
Y_SESS_LOCK = threading.Lock()
Y_SESS = {"opener": None, "crumb": None, "t": 0.0}

def http_json(url, headers=None, timeout=15):
    hdrs = {"User-Agent": UA, "Accept": "application/json, text/plain, */*"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, headers=hdrs)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8"))

def http_text(url, headers=None, timeout=15):
    hdrs = {"User-Agent": UA}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, headers=hdrs)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read().decode("utf-8", "replace")

def fred_yield_rows(sym):
    series = FRED_YIELD_SERIES.get(sym)
    if not series:
        raise ApiError("סדרת תשואות לא נתמכת")
    def load():
        url = "https://fred.stlouisfed.org/graph/fredgraph.csv?" + urllib.parse.urlencode({"id": series})
        try:
            rows = list(csv.reader(io.StringIO(http_text(url, timeout=20))))
        except (urllib.error.URLError, OSError, ValueError) as e:
            raise ApiError("לא התקבלו נתוני %s מ-FRED (%s)" % (sym, e))
        if not rows or len(rows[0]) < 2:
            raise ApiError("FRED החזיר נתוני %s בפורמט לא צפוי" % sym)
        value_col = rows[0].index(series) if series in rows[0] else 1
        out = []
        for row in rows[1:]:
            if len(row) <= value_col or not row[0] or row[value_col] in ("", "."):
                continue
            try:
                day = datetime.strptime(row[0], "%Y-%m-%d").replace(tzinfo=timezone.utc)
                value = float(row[value_col])
            except (ValueError, TypeError):
                continue
            if math.isfinite(value):
                out.append((day, value))
        if len(out) < 2:
            raise ApiError("FRED לא החזיר מספיק נתונים עבור %s" % sym)
        return out
    return cached(("fred-yield-rows", series), 300, load)

def treasury_yield_rows(sym):
    """Official daily Treasury par-yield observations, used when the FRED feed is unavailable."""
    col = {"US02Y": "2 Yr", "US03Y": "3 Yr"}.get(sym)
    if not col:
        raise ApiError("סדרת תשואות לא נתמכת")
    def load():
        rows_by_day = {}
        years = (now_utc().year, now_utc().year - 1)
        failures = []
        for year in years:
            url = ("https://home.treasury.gov/resource-center/data-chart-center/interest-rates/"
                   "daily-treasury-rates.csv/%d/all?%s" % (year, urllib.parse.urlencode({
                       "type": "daily_treasury_yield_curve",
                       "field_tdr_date_value": year,
                       "page": "",
                       "_format": "csv"})))
            try:
                rows = list(csv.DictReader(io.StringIO(http_text(url, timeout=20))))
                for row in rows:
                    date_text = (row.get("Date") or row.get("date") or "").strip()
                    value_text = (row.get(col) or "").strip()
                    if not date_text or not value_text or value_text == "-":
                        continue
                    try:
                        day = datetime.strptime(date_text, "%m/%d/%Y").replace(tzinfo=timezone.utc)
                        value = float(value_text.replace(",", ""))
                    except (ValueError, TypeError):
                        continue
                    if math.isfinite(value):
                        rows_by_day[day] = value
            except (urllib.error.URLError, OSError, ValueError, csv.Error) as e:
                failures.append(str(e))
        out = sorted(rows_by_day.items())
        if len(out) < 2:
            raise ApiError("משרד האוצר לא החזיר נתוני %s%s" %
                           (sym, (" (%s)" % failures[-1]) if failures else ""))
        return out
    return cached(("treasury-yield-rows", sym), 300, load)

def yield_rows(sym):
    """Prefer the official Treasury download, with FRED as a fallback."""
    try:
        return treasury_yield_rows(sym)
    except Exception as treasury_error:
        try:
            return fred_yield_rows(sym)
        except Exception as fred_error:
            raise ApiError("לא התקבלו נתוני %s מ-Treasury או FRED (Treasury: %s; FRED: %s)" %
                           (sym, treasury_error, fred_error))

def fred_yield_quote(sym):
    rows = yield_rows(sym)
    return {"last": rows[-1][1], "prev": rows[-2][1], "ext": None,
            "extPrice": None, "phase": session_phase(), "live": False,
            "date": rows[-1][0].strftime("%Y-%m-%d")}

def close_only_rows(points, tf):
    """Candles for series that only publish a daily close (Treasury yields, S5FI).
    The open of every candle is the previous candle's close, so bodies connect like on TradingView
    instead of collapsing into flat dashes (open = high = low = close)."""
    order, groups = [], {}
    for day, value in points:
        if tf == "W":
            key = day - timedelta(days=day.weekday())
        elif tf == "M":
            key = day.replace(day=1)
        elif tf == "Y":
            key = day.replace(month=1, day=1)
        else:
            key = day
        if key not in groups:
            groups[key] = []
            order.append(key)
        groups[key].append(float(value))
    rows, prev = [], None
    for key in order:
        vals = groups[key]
        o = prev if prev is not None else vals[0]
        c = vals[-1]
        rows.append({"t": iso(key), "o": o, "h": max(vals + [o]), "l": min(vals + [o]), "c": c, "v": 0})
        prev = c
    return rows

def fred_yield_candles(sym, tf):
    if tf not in ("D", "W", "M", "Y"):
        raise ApiError("נתוני %s זמינים בתדירות יומית, שבועית, חודשית ושנתית בלבד" % sym)
    return to_candles(close_only_rows(yield_rows(sym), tf), tf)

def yahoo_session(force=False):
    with Y_SESS_LOCK:
        if not force and Y_SESS["opener"] and Y_SESS["crumb"] and time.time() - Y_SESS["t"] < 36000:
            return Y_SESS["opener"], Y_SESS["crumb"]
        cj = http.cookiejar.CookieJar()
        op = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(cj))
        op.addheaders = [("User-Agent", UA)]
        def get_crumb():
            for yhost in ("https://query1.finance.yahoo.com", "https://query2.finance.yahoo.com"):
                try:
                    c = op.open(yhost + "/v1/test/getcrumb", timeout=6).read().decode("utf-8").strip()
                    if c and "<" not in c:
                        return c
                except Exception:
                    pass
            return ""
        # fc.yahoo.com sets the cookies we need (its 404 is fine); only if that fails, load the heavier finance page
        for host, timeout in (("https://fc.yahoo.com", 4), ("https://finance.yahoo.com", 6)):
            try:
                op.open(host, timeout=timeout).read()
            except Exception:
                pass
            crumb = get_crumb()
            if crumb:
                break
        Y_SESS.update(opener=op, crumb=crumb, t=time.time())
        return op, crumb

def yahoo_get_json(url):
    for attempt in (0, 1):
        op, crumb = yahoo_session(force=attempt == 1)
        sep = "&" if "?" in url else "?"
        full = f"{url}{sep}crumb={urllib.parse.quote(crumb)}" if crumb else url
        try:
            with op.open(full, timeout=15) as r:
                return json.loads(r.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            if e.code == 401 and attempt == 0:
                continue
            raise

def yahoo_batch_quotes(symbols):
    """Fetch marketCap & basic quote fields for hundreds of symbols in batches of 180."""
    out = {}
    for i in range(0, len(symbols), 180):
        chunk = [yahoo_ticker(s) for s in symbols[i:i + 180]]
        for yhost in ("https://query1.finance.yahoo.com", "https://query2.finance.yahoo.com"):
            try:
                d = yahoo_get_json(yhost + "/v7/finance/quote?symbols=" + urllib.parse.quote(",".join(chunk)))
                rows = (d.get("quoteResponse") or {}).get("result") or []
                for q in rows:
                    sym = (q.get("symbol") or "").upper()
                    out[sym] = q
                if rows:
                    break
            except Exception:
                pass
    return out

def nasdaq_screener_mcaps():
    """Fetch Market Cap for all US stocks (NYSE + NASDAQ + AMEX) in 1 fast request."""
    try:
        d = http_json("https://api.nasdaq.com/api/screener/stocks?tableonly=true&limit=6000&download=true",
                      headers={"Origin": "https://www.nasdaq.com", "Referer": "https://www.nasdaq.com/"}, timeout=20)
        rows = ((d.get("data") or {}).get("rows") or [])
        out = {}
        for r in rows:
            sym = (r.get("symbol") or "").strip().upper().replace("/", ".")
            mc = r.get("marketCap")
            if sym and mc:
                try:
                    val = float(str(mc).replace(",", "").replace("$", ""))
                    if val > 0:
                        out[sym] = val
                except ValueError:
                    pass
        return out
    except Exception:
        return {}

def _raw(obj):
    return obj.get("raw") if isinstance(obj, dict) else obj

def _fnum(s):
    if s is None or s in ("", "-", "N/A", "NA"):
        return None
    s = str(s).strip().replace(",", "").replace("$", "")
    mult = 1.0
    if s.endswith("%"):
        s = s[:-1]
    elif s.endswith("T"):
        mult, s = 1e12, s[:-1]
    elif s.endswith("B"):
        mult, s = 1e9, s[:-1]
    elif s.endswith("M"):
        mult, s = 1e6, s[:-1]
    elif s.endswith("K"):
        mult, s = 1e3, s[:-1]
    try:
        return float(s) * mult
    except ValueError:
        return None

def parse_yahoo_summary(res):
    if not res:
        return {}, [], [], {}
    pr = res.get("price") or {}
    sd = res.get("summaryDetail") or {}
    ks = res.get("defaultKeyStatistics") or {}
    fd = res.get("financialData") or {}
    ap = res.get("assetProfile") or {}
    cal = ((res.get("calendarEvents") or {}).get("earnings") or {})
    cal_all = res.get("calendarEvents") or {}
    mc = _raw(pr.get("marketCap")) or _raw(sd.get("marketCap"))
    rev = _raw(fd.get("totalRevenue"))
    ps = (mc / rev) if (mc and rev) else _raw(sd.get("priceToSalesTrailing12Months"))
    edates = cal.get("earningsDate") or []
    ets = _raw(edates[0]) if edates else None
    days = None
    if ets:
        today_mid = datetime.now(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0).timestamp()
        days = max(0, round((ets - today_mid) / 86400))
    pct = lambda v: v * 100 if v is not None else None
    ex_ts = _raw(sd.get("exDividendDate"))
    fund = {
        "marketCap": mc, "enterpriseValue": _raw(ks.get("enterpriseValue")),
        "revenue": rev, "grossProfit": _raw(fd.get("grossProfits")),
        "ebitda": _raw(fd.get("ebitda")), "netIncome": _raw(ks.get("netIncomeToCommon")),
        "ps": ps, "pe": _raw(sd.get("trailingPE")),
        "forwardPe": _raw(sd.get("forwardPE")) or _raw(ks.get("forwardPE")),
        "peg": _raw(ks.get("pegRatio")), "pb": _raw(ks.get("priceToBook")),
        "evToRev": _raw(ks.get("enterpriseToRevenue")), "evToEbitda": _raw(ks.get("enterpriseToEbitda")),
        "eps": _raw(ks.get("trailingEps")), "forwardEps": _raw(ks.get("forwardEps")),
        "bookValue": _raw(ks.get("bookValue")),
        "roe": pct(_raw(fd.get("returnOnEquity"))), "roa": pct(_raw(fd.get("returnOnAssets"))),
        "grossMargin": pct(_raw(fd.get("grossMargins"))),
        "operatingMargin": pct(_raw(fd.get("operatingMargins"))),
        "profitMargin": pct(_raw(fd.get("profitMargins"))),
        "debtToEquity": _raw(fd.get("debtToEquity")),
        "currentRatio": _raw(fd.get("currentRatio")), "quickRatio": _raw(fd.get("quickRatio")),
        "totalCash": _raw(fd.get("totalCash")), "totalDebt": _raw(fd.get("totalDebt")),
        "operatingCashflow": _raw(fd.get("operatingCashflow")), "freeCashflow": _raw(fd.get("freeCashflow")),
        "revenueGrowth": pct(_raw(fd.get("revenueGrowth"))),
        "earningsGrowth": pct(_raw(fd.get("earningsGrowth"))),
        "dividendYield": pct(_raw(sd.get("dividendYield"))),
        "dividendRate": _raw(sd.get("dividendRate")),
        "payoutRatio": pct(_raw(sd.get("payoutRatio"))),
        "exDividendDate": datetime.fromtimestamp(ex_ts, tz=timezone.utc).strftime("%Y-%m-%d") if ex_ts else None,
        "beta": _raw(sd.get("beta")) or _raw(ks.get("beta")),
        "high52": _raw(sd.get("fiftyTwoWeekHigh")), "low52": _raw(sd.get("fiftyTwoWeekLow")),
        "sharesOut": _raw(ks.get("sharesOutstanding")), "floatShares": _raw(ks.get("floatShares")),
        "shortFloat": pct(_raw(ks.get("shortPercentOfFloat"))), "shortRatio": _raw(ks.get("shortRatio")),
        "insiderOwn": pct(_raw(ks.get("heldPercentInsiders"))), "instOwn": pct(_raw(ks.get("heldPercentInstitutions"))),
        "targetPrice": _raw(fd.get("targetMeanPrice")), "targetHigh": _raw(fd.get("targetHighPrice")),
        "targetLow": _raw(fd.get("targetLowPrice")), "analysts": _raw(fd.get("numberOfAnalystOpinions")),
        "recommendation": fd.get("recommendationKey"),
        "employees": ap.get("fullTimeEmployees"), "website": ap.get("website"),
        "country": ap.get("country"), "description": ap.get("longBusinessSummary"),
        "earningsTs": ets, "daysToEarnings": days,
        "earningsDate": datetime.fromtimestamp(ets, tz=timezone.utc).strftime("%Y-%m-%d") if ets else None,
        "avgVol": _raw(sd.get("averageVolume")), "volume": _raw(sd.get("regularMarketVolume")),
        "fiftyDayAvg": _raw(sd.get("fiftyDayAverage")), "twoHundredDayAvg": _raw(sd.get("twoHundredDayAverage")),
        "fiveYearAvgDivYield": _raw(sd.get("fiveYearAvgDividendYield")),
        "dividendDate": datetime.fromtimestamp(_raw(cal_all.get("dividendDate")), tz=timezone.utc).strftime("%Y-%m-%d") if _raw(cal_all.get("dividendDate")) else None,
    }
    # Quarterly financial statements
    stmts = []
    inc = ((res.get("incomeStatementHistoryQuarterly") or {}).get("incomeStatementHistory") or [])
    bal = ((res.get("balanceSheetHistoryQuarterly") or {}).get("balanceSheetStatements") or [])
    cf = ((res.get("cashflowStatementHistoryQuarterly") or {}).get("cashflowStatements") or [])
    bal_by_d = {(b.get("endDate") or {}).get("fmt"): b for b in bal}
    cf_by_d = {(c.get("endDate") or {}).get("fmt"): c for c in cf}
    for row in inc[:8]:
        dt = (row.get("endDate") or {}).get("fmt")
        b, c = bal_by_d.get(dt, {}), cf_by_d.get(dt, {})
        ocf = _raw(c.get("totalCashFromOperatingActivities"))
        capex = _raw(c.get("capitalExpenditures"))
        fcf = (ocf + capex) if (ocf is not None and capex is not None and capex < 0) else ((ocf - capex) if (ocf is not None and capex is not None) else None)
        stmts.append({
            "period": dt, "revenue": _raw(row.get("totalRevenue")), "grossProfit": _raw(row.get("grossProfit")),
            "operatingIncome": _raw(row.get("operatingIncome")), "netIncome": _raw(row.get("netIncome")),
            "assets": _raw(b.get("totalAssets")), "liabilities": _raw(b.get("totalLiab")),
            "equity": _raw(b.get("totalStockholderEquity")), "cash": _raw(b.get("cash")),
            "ocf": ocf, "fcf": fcf,
        })
    # Earnings history + upcoming
    earn_list = []
    eh = ((res.get("earningsHistory") or {}).get("history") or [])
    fin_q = {q.get("date"): q for q in (((res.get("earnings") or {}).get("financialsChart") or {}).get("quarterly") or [])}
    eq_list = (((res.get("earnings") or {}).get("earningsChart") or {}).get("quarterly") or [])
    for h in eh:
        qt = (h.get("quarter") or {}).get("fmt")
        act, est = _raw(h.get("epsActual")), _raw(h.get("epsEstimate"))
        diff = _raw(h.get("epsDifference"))
        sp = _raw(h.get("surprisePercent"))
        if qt:
            earn_list.append({
                "t": qt, "quarter": (h.get("period") or ""), "epsActual": act, "epsEst": est,
                "epsDiff": diff, "epsSurprisePct": sp * 100 if sp is not None else None,
                "beat": (act >= est) if (act is not None and est is not None) else None, "future": False
            })
    if not earn_list and eq_list:
        for q in eq_list:
            act, est = _raw(q.get("actual")), _raw(q.get("estimate"))
            fq = fin_q.get(q.get("date")) or {}
            earn_list.append({
                "t": q.get("date"), "quarter": q.get("date"), "epsActual": act, "epsEst": est,
                "epsDiff": (act - est) if (act is not None and est is not None) else None,
                "epsSurprisePct": ((act - est) / abs(est) * 100) if (act is not None and est) else None,
                "revActual": _raw(fq.get("revenue")),
                "beat": (act >= est) if (act is not None and est is not None) else None, "future": False
            })
    if ets:
        earn_list.append({
            "t": datetime.fromtimestamp(ets, tz=timezone.utc).strftime("%Y-%m-%d"),
            "quarter": "Next", "epsActual": None,
            "epsEst": _raw(cal.get("earningsAverage")),
            "revEst": _raw(cal.get("revenueAverage")),
            "beat": None, "future": True
        })
    # Analyst forecasts (EPS + revenue), rating distribution and recent rating changes
    ratings = []
    for t in ((res.get("recommendationTrend") or {}).get("trend") or [])[:4]:
        ratings.append({"period": t.get("period"), "strongBuy": t.get("strongBuy"), "buy": t.get("buy"),
                        "hold": t.get("hold"), "sell": t.get("sell"), "strongSell": t.get("strongSell")})
    forecast = []
    for t in ((res.get("earningsTrend") or {}).get("trend") or []):
        ee = t.get("earningsEstimate") or {}
        re_ = t.get("revenueEstimate") or {}
        forecast.append({
            "period": t.get("period"), "endDate": t.get("endDate"),
            "epsAvg": _raw(ee.get("avg")), "epsLow": _raw(ee.get("low")), "epsHigh": _raw(ee.get("high")),
            "epsAnalysts": _raw(ee.get("numberOfAnalysts")), "epsGrowth": pct(_raw(ee.get("growth"))),
            "yearAgoEps": _raw(ee.get("yearAgoEps")),
            "revAvg": _raw(re_.get("avg")), "revLow": _raw(re_.get("low")), "revHigh": _raw(re_.get("high")),
            "revAnalysts": _raw(re_.get("numberOfAnalysts")), "revGrowth": pct(_raw(re_.get("growth"))),
            "yearAgoRev": _raw(re_.get("yearAgoRevenue")),
        })
    upgrades = []
    for u in ((res.get("upgradeDowngradeHistory") or {}).get("history") or [])[:15]:
        ts = u.get("epochGradeDate")
        upgrades.append({"date": datetime.fromtimestamp(ts, tz=timezone.utc).strftime("%Y-%m-%d") if ts else None,
                         "firm": u.get("firm"), "action": u.get("action"), "from": u.get("fromGrade"),
                         "to": u.get("toGrade"), "pt": u.get("currentPriceTarget"),
                         "ptAction": u.get("priceTargetAction")})
    extra = {"forecast": forecast, "ratings": ratings, "upgrades": upgrades}
    return fund, stmts, earn_list, extra

def nasdaq_eps_and_summary(sym):
    """Fetch historical & upcoming EPS + summary from official Nasdaq public API."""
    if is_yahoo_sym(sym):
        return {}, []
    hdrs = {"Origin": "https://www.nasdaq.com", "Referer": "https://www.nasdaq.com/"}
    fund, earns = {}, []
    try:
        d = http_json(f"https://api.nasdaq.com/api/quote/{urllib.parse.quote(sym)}/eps", headers=hdrs, timeout=10)
        rows = (((d.get("data") or {}).get("earningsPerShare") or []))
        for r in rows:
            dt_raw = r.get("dateReported") or ""
            dt_iso = None
            for fmt in ("%m/%d/%Y", "%Y-%m-%d", "%b %d, %Y"):
                try:
                    dt_iso = datetime.strptime(dt_raw.strip(), fmt).strftime("%Y-%m-%d")
                    break
                except ValueError:
                    pass
            if not dt_iso:
                continue
            act, est = _fnum(r.get("eps")), _fnum(r.get("consensusForecast"))
            surp = _fnum(r.get("percentageSurprise"))
            earns.append({
                "t": dt_iso, "quarter": r.get("fiscalQuarterEnding") or "",
                "epsActual": act, "epsEst": est,
                "epsDiff": round(act - est, 3) if (act is not None and est is not None) else None,
                "epsSurprisePct": surp,
                "beat": (act >= est) if (act is not None and est is not None) else None,
                "future": act is None
            })
    except Exception:
        pass
    try:
        d = http_json(f"https://api.nasdaq.com/api/quote/{urllib.parse.quote(sym)}/summary?assetclass=stocks", headers=hdrs, timeout=10)
        sd = (d.get("data") or {}).get("summaryData") or {}
        g = lambda k: (sd.get(k) or {}).get("value")
        fund = {
            "marketCap": _fnum(g("MarketCap")), "pe": _fnum(g("PERatio")), "forwardPe": _fnum(g("ForwardPE1Yr")),
            "eps": _fnum(g("EarningsPerShare")), "targetPrice": _fnum(g("OneYrTarget")),
            "dividendYield": _fnum(g("Yield")), "exDividendDate": g("ExDividendDate") if g("ExDividendDate") != "N/A" else None,
        }
        hl = g("FiftyTwoWeekHighLow") or ""
        if "/" in hl:
            parts = hl.split("/")
            fund["high52"] = _fnum(parts[0])
            fund["low52"] = _fnum(parts[1])
    except Exception:
        pass
    return {k: v for k, v in fund.items() if v is not None}, earns

def sec_cik_map():
    def load():
        d = http_json("https://www.sec.gov/files/company_tickers.json", headers={"User-Agent": SEC_UA}, timeout=15)
        return {v["ticker"].upper(): str(v["cik_str"]).zfill(10) for v in d.values() if v.get("ticker")}
    try:
        return cached(("sec_ciks",), 86400, load)
    except Exception:
        return {}

def _sec_ttm_and_latest(facts, ns, tags):
    """Extract latest point and TTM sum from SEC XBRL companyfacts."""
    for tag in tags:
        units = ((facts.get(ns) or {}).get(tag) or {}).get("units") or {}
        arr = units.get("USD") or units.get("USD/shares") or units.get("shares") or []
        if not arr:
            continue
        # Quarterly / annual flow or instant
        q_items = [x for x in arr if x.get("form") in ("10-Q", "10-K") and x.get("val") is not None and x.get("end")]
        if not q_items:
            continue
        # Instant items (Balance sheet / shares)
        if not any(x.get("start") for x in q_items[-6:]):
            q_items.sort(key=lambda x: (x.get("end", ""), x.get("filed", "")))
            return q_items[-1]["val"], None, q_items[-1]["end"]
        # Duration items: look for ~90-day quarterly slices
        quarters = {}
        annuals = {}
        for x in q_items:
            try:
                d1 = datetime.strptime(x["start"], "%Y-%m-%d")
                d2 = datetime.strptime(x["end"], "%Y-%m-%d")
                days = (d2 - d1).days
            except Exception:
                continue
            if 75 <= days <= 105:
                quarters[x["end"]] = x["val"]
            elif 340 <= days <= 380:
                annuals[x["end"]] = x["val"]
        if len(quarters) >= 4:
            keys_s = sorted(quarters.keys())[-4:]
            return quarters[keys_s[-1]], sum(quarters[k] for k in keys_s), keys_s[-1]
        if annuals:
            k = sorted(annuals.keys())[-1]
            return annuals[k], annuals[k], k
    return None, None, None

def _sec_q_map(facts, ns, tags):
    """Return {end_date: val} for 10-Q/10-K quarterly durations (~90d) or balance instants."""
    for tag in tags:
        units = ((facts.get(ns) or {}).get(tag) or {}).get("units") or {}
        arr = units.get("USD") or []
        q_items = [x for x in arr if x.get("form") in ("10-Q", "10-K") and x.get("val") is not None and x.get("end")]
        if not q_items:
            continue
        out = {}
        is_inst = not any(x.get("start") for x in q_items[-6:])
        for x in q_items:
            if is_inst:
                out[x["end"]] = x["val"]
            else:
                try:
                    days = (datetime.strptime(x["end"], "%Y-%m-%d") - datetime.strptime(x["start"], "%Y-%m-%d")).days
                except Exception:
                    continue
                if 75 <= days <= 105:
                    out[x["end"]] = x["val"]
        if out:
            return out
    return {}

def sec_fundamentals(sym, last_price=None):
    if is_yahoo_sym(sym):
        return {}, []
    ciks = sec_cik_map()
    cik = ciks.get(sym.replace(".", "-")) or ciks.get(sym)
    if not cik:
        return {}, []
    def load():
        d = http_json(f"https://data.sec.gov/api/xbrl/companyfacts/CIK{cik}.json", headers={"User-Agent": SEC_UA}, timeout=15)
        facts = d.get("facts") or {}
        shares, _, _ = _sec_ttm_and_latest(facts, "dei", ["EntityCommonStockSharesOutstanding"])
        if not shares:
            shares, _, _ = _sec_ttm_and_latest(facts, "us-gaap", ["CommonStockSharesOutstanding", "WeightedAverageNumberOfDilutedSharesOutstanding"])
        _, rev, _ = _sec_ttm_and_latest(facts, "us-gaap", ["RevenueFromContractWithCustomerExcludingAssessedTax", "Revenues", "SalesRevenueNet", "RevenueFromContractWithCustomerIncludingAssessedTax"])
        _, gp, _ = _sec_ttm_and_latest(facts, "us-gaap", ["GrossProfit"])
        _, op_inc, _ = _sec_ttm_and_latest(facts, "us-gaap", ["OperatingIncomeLoss"])
        _, net_inc, _ = _sec_ttm_and_latest(facts, "us-gaap", ["NetIncomeLoss", "ProfitLoss"])
        _, eps, _ = _sec_ttm_and_latest(facts, "us-gaap", ["EarningsPerShareDiluted", "EarningsPerShareBasic"])
        eq, _, _ = _sec_ttm_and_latest(facts, "us-gaap", ["StockholdersEquity", "StockholdersEquityIncludingPortionAttributableToNoncontrollingInterest"])
        assets, _, _ = _sec_ttm_and_latest(facts, "us-gaap", ["Assets"])
        cash, _, _ = _sec_ttm_and_latest(facts, "us-gaap", ["CashAndCashEquivalentsAtCarryingValue", "CashCashEquivalentsRestrictedCashAndRestrictedCashEquivalents"])
        debt, _, _ = _sec_ttm_and_latest(facts, "us-gaap", ["LongTermDebtNoncurrent", "LongTermDebt", "DebtCurrent"])
        liab, _, _ = _sec_ttm_and_latest(facts, "us-gaap", ["Liabilities"])
        cur_a, _, _ = _sec_ttm_and_latest(facts, "us-gaap", ["AssetsCurrent"])
        cur_l, _, _ = _sec_ttm_and_latest(facts, "us-gaap", ["LiabilitiesCurrent"])
        _, ocf, _ = _sec_ttm_and_latest(facts, "us-gaap", ["NetCashProvidedByUsedInOperatingActivities"])
        _, capex, _ = _sec_ttm_and_latest(facts, "us-gaap", ["PaymentsToAcquirePropertyPlantAndEquipment"])
        fcf = (ocf - abs(capex)) if (ocf is not None and capex is not None) else None
        out = {"sharesOut": shares, "revenue": rev, "grossProfit": gp, "netIncome": net_inc, "eps": eps,
               "totalCash": cash, "totalDebt": debt, "operatingCashflow": ocf, "freeCashflow": fcf}
        if cur_a and cur_l and cur_l > 0:
            out["currentRatio"] = cur_a / cur_l
        if rev:
            if gp is not None:
                out["grossMargin"] = gp / rev * 100
            if op_inc is not None:
                out["operatingMargin"] = op_inc / rev * 100
            if net_inc is not None:
                out["profitMargin"] = net_inc / rev * 100
        if net_inc is not None and eq and eq > 0:
            out["roe"] = net_inc / eq * 100
        if net_inc is not None and assets and assets > 0:
            out["roa"] = net_inc / assets * 100
        if debt is not None and eq and eq > 0:
            out["debtToEquity"] = debt / eq * 100
        if eq and shares and shares > 0:
            out["bookValue"] = eq / shares

        # Build last 8 quarterly statements from SEC XBRL
        qm_rev = _sec_q_map(facts, "us-gaap", ["RevenueFromContractWithCustomerExcludingAssessedTax", "Revenues", "SalesRevenueNet"])
        qm_gp = _sec_q_map(facts, "us-gaap", ["GrossProfit"])
        qm_op = _sec_q_map(facts, "us-gaap", ["OperatingIncomeLoss"])
        qm_ni = _sec_q_map(facts, "us-gaap", ["NetIncomeLoss", "ProfitLoss"])
        qm_as = _sec_q_map(facts, "us-gaap", ["Assets"])
        qm_lb = _sec_q_map(facts, "us-gaap", ["Liabilities"])
        qm_eq = _sec_q_map(facts, "us-gaap", ["StockholdersEquity"])
        qm_ca = _sec_q_map(facts, "us-gaap", ["CashAndCashEquivalentsAtCarryingValue"])
        qm_ocf = _sec_q_map(facts, "us-gaap", ["NetCashProvidedByUsedInOperatingActivities"])
        qm_cap = _sec_q_map(facts, "us-gaap", ["PaymentsToAcquirePropertyPlantAndEquipment"])
        periods = sorted(set(qm_rev.keys()) | set(qm_ni.keys()), reverse=True)[:8]
        stmts = []
        for p in periods:
            oc, cp = qm_ocf.get(p), qm_cap.get(p)
            stmts.append({
                "period": p, "revenue": qm_rev.get(p), "grossProfit": qm_gp.get(p),
                "operatingIncome": qm_op.get(p), "netIncome": qm_ni.get(p),
                "assets": qm_as.get(p), "liabilities": qm_lb.get(p), "equity": qm_eq.get(p),
                "cash": qm_ca.get(p), "ocf": oc, "fcf": (oc - abs(cp)) if (oc is not None and cp is not None) else None
            })
        return {k: v for k, v in out.items() if v is not None}, stmts
    try:
        raw_out, stmts = cached(("sec_f2", cik), 21600, load)
        out = dict(raw_out)
        if last_price and out.get("sharesOut"):
            out["marketCap"] = out["sharesOut"] * last_price
        if out.get("marketCap") and out.get("revenue"):
            out["ps"] = out["marketCap"] / out["revenue"]
        if last_price and out.get("eps") and out["eps"] != 0:
            out["pe"] = last_price / out["eps"]
        return out, stmts
    except Exception:
        return {}, []

def finviz_fundamentals(sym):
    if is_yahoo_sym(sym):
        return {}
    t = yahoo_ticker(sym)
    def load():
        html = http_text(f"https://finviz.com/quote.ashx?t={urllib.parse.quote(t)}", timeout=10)
        pairs = re.findall(r"<td[^>]*class=\"[^\"]*snapshot-td2[^\"]*\"[^>]*>([\s\S]*?)</td>\s*<td[^>]*class=\"[^\"]*snapshot-td2[^\"]*\"[^>]*>([\s\S]*?)</td>", html)
        if not pairs:
            pairs = re.findall(r"<td[^>]*>([^<]{2,30})</td>\s*<td[^>]*><b>([^<]{1,40})</b></td>", html)
        kv = {re.sub(r"<[^>]+>", "", k).strip(): re.sub(r"<[^>]+>", "", v).strip() for k, v in pairs}
        out = {
            "marketCap": _fnum(kv.get("Market Cap")), "revenue": _fnum(kv.get("Sales")),
            "netIncome": _fnum(kv.get("Income")), "pe": _fnum(kv.get("P/E")), "forwardPe": _fnum(kv.get("Forward P/E")),
            "peg": _fnum(kv.get("PEG")), "ps": _fnum(kv.get("P/S")), "pb": _fnum(kv.get("P/B")),
            "eps": _fnum(kv.get("EPS (ttm)")), "forwardEps": _fnum(kv.get("EPS next Y")),
            "roe": _fnum(kv.get("ROE")), "roa": _fnum(kv.get("ROA")), "roi": _fnum(kv.get("ROI")),
            "grossMargin": _fnum(kv.get("Gross Margin")), "operatingMargin": _fnum(kv.get("Oper. Margin")),
            "profitMargin": _fnum(kv.get("Profit Margin")), "debtToEquity": _fnum(kv.get("Debt/Eq")),
            "currentRatio": _fnum(kv.get("Current Ratio")), "quickRatio": _fnum(kv.get("Quick Ratio")),
            "dividendYield": _fnum(kv.get("Dividend %")) or _fnum(kv.get("Dividend Est.")),
            "payoutRatio": _fnum(kv.get("Payout")), "beta": _fnum(kv.get("Beta")),
            "targetPrice": _fnum(kv.get("Target Price")), "shortFloat": _fnum(kv.get("Short Float")),
            "shortRatio": _fnum(kv.get("Short Ratio")), "insiderOwn": _fnum(kv.get("Insider Own")),
            "instOwn": _fnum(kv.get("Inst Own")), "employees": _fnum(kv.get("Employees")),
            "revenueGrowth": _fnum(kv.get("Sales Q/Q")), "earningsGrowth": _fnum(kv.get("EPS Q/Q")),
            "epsNext5Y": _fnum(kv.get("EPS next 5Y")), "salesPast5Y": _fnum(kv.get("Sales past 5Y")),
            "sharesOut": _fnum(kv.get("Shs Outstand")), "floatShares": _fnum(kv.get("Shs Float")),
            "avgVol": _fnum(kv.get("Avg Volume")), "relVol": _fnum(kv.get("Rel Volume")),
            "perfWeek": _fnum(kv.get("Perf Week")), "perfMonth": _fnum(kv.get("Perf Month")),
            "perfQuarter": _fnum(kv.get("Perf Quarter")), "perfHalfY": _fnum(kv.get("Perf Half Y")),
            "perfYear": _fnum(kv.get("Perf Year")), "perfYtd": _fnum(kv.get("Perf YTD")),
        }
        r52 = kv.get("52W Range") or ""
        if "-" in r52:
            pts = r52.split("-")
            out["low52"], out["high52"] = _fnum(pts[0]), _fnum(pts[1])
        return {k: v for k, v in out.items() if v is not None}
    try:
        return cached(("finviz2", t), 3600, load)
    except Exception:
        return {}

def yahoo_perf_divs(sym):
    """Performance (1W/1M/3M/6M/YTD/1Y, adjusted close) and dividend history from the Yahoo daily chart."""
    ticker = yahoo_ticker(sym)
    def load():
        res = yahoo_fetch_chart(ticker, "1d", "5y", events="div")
        ts = res.get("timestamp") or []
        qi = res.get("indicators") or {}
        q = (qi.get("quote") or [{}])[0]
        adj = ((qi.get("adjclose") or [{}])[0].get("adjclose") or [])
        closes = q.get("close") or []
        dates, vals = [], []
        for i, t in enumerate(ts):
            if i >= len(closes) or closes[i] is None:
                continue
            v = adj[i] if i < len(adj) and adj[i] is not None else closes[i]
            if v is None:
                continue
            dates.append(datetime.fromtimestamp(t, tz=timezone.utc).strftime("%Y-%m-%d"))
            vals.append(float(v))
        perf = {}
        if len(vals) >= 2:
            cur, last_day = vals[-1], datetime.strptime(dates[-1], "%Y-%m-%d")
            def ret(days=None, ytd=False):
                if ytd:
                    yr = dates[-1][:4] + "-01-01"
                    ix = next((i for i, d in enumerate(dates) if d >= yr), None)
                    if ix is None or ix == 0:
                        return None
                    base = vals[ix - 1]
                else:
                    target = (last_day - timedelta(days=days)).strftime("%Y-%m-%d")
                    ix = next((i for i in range(len(dates) - 1, -1, -1) if dates[i] <= target), None)
                    if ix is None:
                        return None
                    base = vals[ix]
                return round((cur / base - 1) * 100, 2) if base else None
            perf = {"w1": ret(days=7), "m1": ret(days=30), "m3": ret(days=91),
                    "m6": ret(days=182), "ytd": ret(ytd=True), "y1": ret(days=365)}
        divs = []
        ev = (res.get("events") or {}).get("dividends") or {}
        for v in sorted(ev.values(), key=lambda x: x.get("date", 0))[-15:]:
            try:
                divs.append({"t": datetime.fromtimestamp(v["date"], tz=timezone.utc).strftime("%Y-%m-%d"),
                             "amount": round(float(v.get("amount", 0)), 4)})
            except (KeyError, TypeError, ValueError):
                pass
        return {"perf": perf, "dividends": divs}
    try:
        return cached(("yperf", ticker), 600, load)
    except Exception:
        return {"perf": {}, "dividends": []}

def yahoo_fundamentals_bundle(sym, last_price=None):
    ticker = yahoo_ticker(sym)
    def load():
        res_box = {"y": ({}, [], [], {}), "nq": ({}, []), "fv": {}, "sec": ({}, []), "pd": {}}
        def run_y():
            mods = "price,summaryDetail,defaultKeyStatistics,financialData,calendarEvents,earnings,earningsHistory,incomeStatementHistoryQuarterly,balanceSheetHistoryQuarterly,cashflowStatementHistoryQuarterly,assetProfile,earningsTrend,recommendationTrend,upgradeDowngradeHistory"
            for yhost in ("https://query1.finance.yahoo.com", "https://query2.finance.yahoo.com"):
                try:
                    d = yahoo_get_json(f"{yhost}/v10/finance/quoteSummary/{urllib.parse.quote(ticker)}?modules={mods}")
                    res = ((d.get("quoteSummary") or {}).get("result") or [None])[0]
                    if res:
                        res_box["y"] = parse_yahoo_summary(res)
                        break
                except Exception:
                    pass
        def run_nq():
            res_box["nq"] = nasdaq_eps_and_summary(sym)
        def run_fv():
            res_box["fv"] = finviz_fundamentals(sym)
        def run_sec():
            res_box["sec"] = sec_fundamentals(sym, last_price)
        def run_pd():
            res_box["pd"] = yahoo_perf_divs(sym)
        threads = [threading.Thread(target=fn, daemon=True) for fn in (run_y, run_nq, run_fv, run_sec, run_pd)]
        for t in threads:
            t.start()
        for t in threads:
            t.join(timeout=9)

        y_fund, y_stmts, y_earns, y_extra = res_box["y"]
        pd = res_box["pd"] or {}
        nq_fund, nq_earns = res_box["nq"]
        fv_fund = res_box["fv"]
        sec_fund, sec_stmts = res_box["sec"]

        # Merge all 4 sources cleanly
        merged = {}
        for src in (sec_fund, fv_fund, nq_fund, y_fund):
            for k, v in (src or {}).items():
                if v is not None:
                    merged[k] = v
        stmts = y_stmts or sec_stmts
        earns_by_t = {}
        for e in (nq_earns + y_earns):
            if not e.get("t"):
                continue
            cur = earns_by_t.get(e["t"], {})
            for k, v in e.items():
                if v is not None:
                    cur[k] = v
            earns_by_t[e["t"]] = cur
        earns = sorted(earns_by_t.values(), key=lambda x: x["t"])
        if not merged.get("daysToEarnings"):
            fut = [e for e in earns if e.get("future")]
            if fut:
                try:
                    dt = datetime.strptime(fut[0]["t"], "%Y-%m-%d").replace(tzinfo=timezone.utc)
                    today_mid = datetime.now(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0)
                    merged["daysToEarnings"] = max(0, (dt - today_mid).days)
                    merged["earningsDate"] = fut[0]["t"]
                except Exception:
                    pass
        try:
            ciks = sec_cik_map()
            cik = ciks.get(sym.replace(".", "-")) or ciks.get(sym)
            if cik:
                merged["cik"] = cik
        except Exception:
            pass
        res = {"complete": bool(y_fund) and bool(pd.get("perf")), "fund": merged, "statements": stmts, "earnings": earns,
               "forecast": y_extra.get("forecast") or [], "ratings": y_extra.get("ratings") or [],
               "upgrades": y_extra.get("upgrades") or [], "performance": pd.get("perf") or {},
               "dividends": pd.get("dividends") or []}
        return res
    key = ("bundle2", ticker)
    hit = CACHE.get(key)
    if hit and time.time() - hit[0] < (3600 if hit[1].get("complete") else 15):
        return hit[1]
    return cached(key, 0, load)

def yahoo_fundamentals(sym, last_price=None):
    return yahoo_fundamentals_bundle(sym, last_price)["fund"]

def yahoo_events(sym):
    ticker = yahoo_ticker(sym)
    def load():
        divs, splits = [], []
        try:
            url = f"{YAHOO}/v8/finance/chart/{urllib.parse.quote(ticker)}?range=10y&interval=1d&events=div,splits"
            d = http_json(url, timeout=12)
            ev = ((d.get("chart") or {}).get("result") or [{}])[0].get("events") or {}
            for v in (ev.get("dividends") or {}).values():
                divs.append({"t": datetime.fromtimestamp(v["date"], tz=timezone.utc).strftime("%Y-%m-%d"), "type": "div", "val": round(float(v.get("amount", 0)), 3)})
            for v in (ev.get("splits") or {}).values():
                splits.append({"t": datetime.fromtimestamp(v["date"], tz=timezone.utc).strftime("%Y-%m-%d"), "type": "split", "val": v.get("splitRatio", "")})
        except Exception:
            pass
        earns = yahoo_fundamentals_bundle(sym).get("earnings") or []
        return {"events": sorted(divs + splits, key=lambda x: x["t"]), "earnings": earns}
    hit = CACHE.get(("yevents2", ticker))
    ttl = 3600 if (hit and (hit[1].get("events") or hit[1].get("earnings"))) else 30
    return cached(("yevents2", ticker), ttl, load)

# ---------- Daily Updated S&P 500, QQQ, 11 Sectors, IPOs, Splits, Renames & Logos ----------
LISTS_LOCK = threading.Lock()
SYS_CACHE = {"date": None, "qqq": None, "mcaps": {}, "tried": 0.0}
INTEL_LOCK = threading.Lock()
INTEL = {"date": None, "tried": 0.0, "ipos": [], "splits": [], "updates": [], "cik_map": {}, "names": {}}
KNOWN_RENAMES = {"FB": "META", "SQ": "XYZ", "TWTR": "X", "ANTM": "ELV", "PKI": "RVTY", "RE": "EG", "FLT": "CPAY", "PXD": "XOM", "DFS": "COF"}
ETF_BADGES = {
    "SPY": ("#1d4ed8", "SPDR", "S&P 500"), "VOO": ("#991b1b", "VAN", "S&P 500"), "RSP": ("#0f766e", "INV", "EW S&P"),
    "QQQ": ("#0369a1", "INV", "QQQ"), "DIA": ("#1e3a8a", "SPDR", "DOW"), "IWM": ("#374151", "iShr", "R2000"),
    "GLD": ("#b45309", "GOLD", "ETF"), "SLV": ("#475569", "SLV", "ETF"),
    "XLK": ("#0284c7", "XLK", "TECH"), "XLF": ("#15803d", "XLF", "FIN"), "XLV": ("#dc2626", "XLV", "HLTH"),
    "XLY": ("#7c3aed", "XLY", "CONS"), "XLC": ("#4f46e5", "XLC", "COMM"), "XLI": ("#ea580c", "XLI", "IND"),
    "XLP": ("#0d9488", "XLP", "STPL"), "XLE": ("#ca8a04", "XLE", "ENRG"), "XLU": ("#2563eb", "XLU", "UTIL"),
    "XLRE": ("#be185d", "XLRE", "REIT"), "XLB": ("#65a30d", "XLB", "MAT"),
}

def _load_intel():
    if INTEL["date"] is None:
        c = read_json(INTEL_CACHE, {})
        if c:
            INTEL.update(date=c.get("date"), ipos=c.get("ipos") or [], splits=c.get("splits") or [],
                         updates=c.get("updates") or [], cik_map=c.get("cik_map") or {}, names=c.get("names") or {})

def _save_intel():
    write_json(INTEL_CACHE, {k: INTEL[k] for k in ("date", "ipos", "splits", "updates", "cik_map", "names")})

def fetch_ipos():
    """Fetch recent & same-day IPOs from Nasdaq IPO Calendar."""
    hdrs = {"Origin": "https://www.nasdaq.com", "Referer": "https://www.nasdaq.com/"}
    ym = to_ny(now_utc()).strftime("%Y-%m")
    out = []
    try:
        d = http_json(f"https://api.nasdaq.com/api/ipo/calendar?date={ym}", headers=hdrs, timeout=12)
        data = d.get("data") or {}
        for bucket in ("priced", "upcoming", "filed"):
            rows = ((data.get(bucket) or {}).get("rows") or [])
            for r in rows:
                sym = (r.get("proposedTickerSymbol") or "").strip().upper()
                if not sym or not SYM_RE.match(sym):
                    continue
                out.append({
                    "symbol": sym, "name": (r.get("companyName") or "").strip(),
                    "status": bucket, "date": (r.get("pricedDate") or r.get("expectedPriceDate") or r.get("filedDate") or ""),
                    "price": r.get("proposedSharePrice") or r.get("dollarValueOfSharesOffered") or "",
                    "exchange": r.get("proposedExchange") or ""
                })
    except Exception:
        pass
    return out

def fetch_splits_calendar():
    """Fetch recent & upcoming stock splits from Nasdaq Splits Calendar."""
    hdrs = {"Origin": "https://www.nasdaq.com", "Referer": "https://www.nasdaq.com/"}
    out = []
    try:
        d = http_json("https://api.nasdaq.com/api/calendar/splits", headers=hdrs, timeout=12)
        rows = ((d.get("data") or {}).get("rows") or [])
        for r in rows[:40]:
            sym = (r.get("symbol") or "").strip().upper()
            if sym and SYM_RE.match(sym):
                out.append({"symbol": sym, "name": (r.get("name") or "").strip(),
                            "ratio": (r.get("ratio") or "").strip(),
                            "exDate": (r.get("executionDate") or "").strip()})
    except Exception:
        pass
    return out

def sec_company_map():
    """Return ({ticker: (cik, title)}, {cik: (ticker, title)}) from SEC EDGAR."""
    def load():
        d = http_json("https://www.sec.gov/files/company_tickers.json", headers={"User-Agent": SEC_UA}, timeout=15)
        by_sym, by_cik = {}, {}
        for v in d.values():
            sym = (v.get("ticker") or "").strip().upper()
            cik = str(v.get("cik_str") or "").zfill(10)
            title = (v.get("title") or "").strip()
            if sym:
                by_sym[sym] = (cik, title)
                by_cik[cik] = (sym, title)
        return by_sym, by_cik
    try:
        return cached(("sec_full",), 43200, load)
    except Exception:
        return {}, {}

def invalidate_symbol_bars(sym):
    for k in list(CACHE.keys()):
        if isinstance(k, tuple) and len(k) >= 2 and k[1] in (sym, yahoo_ticker(sym)):
            CACHE.pop(k, None)

def refresh_intel(force=False):
    today = to_ny(now_utc()).strftime("%Y-%m-%d")
    with INTEL_LOCK:
        _load_intel()
        if not force and INTEL["date"] == today and time.time() - INTEL["tried"] < 1800:
            return
        INTEL["tried"] = time.time()
    ipos = fetch_ipos()
    splits = fetch_splits_calendar()
    by_sym, by_cik = sec_company_map()
    with INTEL_LOCK:
        updates = list(INTEL["updates"])
        old_ipos = {x["symbol"] for x in INTEL["ipos"]}
        for x in ipos:
            if x["status"] == "priced" and x["symbol"] not in old_ipos:
                updates.insert(0, {"date": today, "type": "ipo", "msg": f"הנפקה חדשה: {x['symbol']} ({x['name']})"})
        old_splits = {(x["symbol"], x["exDate"]) for x in INTEL["splits"]}
        for x in splits:
            if (x["symbol"], x["exDate"]) not in old_splits:
                updates.insert(0, {"date": today, "type": "split", "msg": f"פיצול מניה: {x['symbol']} ({x['ratio']}) בתאריך {x['exDate']}"})
                invalidate_symbol_bars(x["symbol"])
        # Detect ticker/company name changes across SEC CIKs
        old_ciks = dict(INTEL["cik_map"])
        names = dict(INTEL["names"])
        if by_cik:
            for cik, (new_sym, new_title) in by_cik.items():
                names[new_sym] = new_title
                prev = old_ciks.get(cik)
                if prev and prev[0] != new_sym:
                    updates.insert(0, {"date": today, "type": "rename", "old": prev[0], "new": new_sym,
                                       "msg": f"שינוי טיקר: {prev[0]} ← {new_sym} ({new_title})"})
                elif prev and prev[1] != new_title and new_sym in ("MSTR", "NVDA", "AAPL", "META", "XYZ"):
                    updates.insert(0, {"date": today, "type": "name", "symbol": new_sym,
                                       "msg": f"עדכון שם חברה: {new_sym} ← {new_title}"})
            INTEL["cik_map"] = {cik: list(v) for cik, v in by_cik.items()}
        if ipos:
            INTEL["ipos"] = ipos
        if splits:
            INTEL["splits"] = splits
        INTEL["names"] = names
        INTEL["updates"] = updates[:40]
        INTEL["date"] = today
        _save_intel()

CUSTOM_LOGO_SVGS = {
    "BTC": (
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">'
        '<circle cx="32" cy="32" r="30" fill="#f7931a"/>'
        '<text x="32" y="44" text-anchor="middle" fill="#fff" font-family="Segoe UI,Arial,sans-serif" font-weight="900" font-size="36">₿</text>'
        '</svg>'
    ),
}

# Real logo sources: Parqet (stocks, ETFs, crypto), spothq cryptocurrency-icons (crypto), nvstly/icons (stocks & indices)
LOGO_TTL = 1209600  # 14 days - cached PNG logos are refreshed automatically after this time
CRYPTO_LOGO_IDS = {
    "BTC": "btc", "ETH": "eth", "USDT": "usdt", "BNB": "bnb", "SOL": "sol", "XRP": "xrp", "ADA": "ada",
    "DOGE": "doge", "DOT": "dot", "LINK": "link", "LTC": "ltc", "AVAX": "avax", "MATIC": "matic",
    "TRX": "trx", "ATOM": "atom", "UNI": "uni", "XLM": "xlm", "ETC": "etc", "BCH": "bch", "SHIB": "shib",
    "NEAR": "near", "APT": "apt", "ARB": "arb", "OP": "op", "FIL": "fil", "AAVE": "aave", "SUI": "sui",
}
ETF_ALIASES = {"GLD", "ACWI"}       # ALIASES entries that are real funds with issuer logos
NVSTLY_INDEX_ICONS = {"SPX", "NDX", "DJI"}  # index icons available in the open ticker icon set

def _png_dims(raw):
    if len(raw) > 24 and raw[:4] == b"\x89PNG":
        try:
            return struct.unpack(">II", raw[16:24])
        except Exception:
            pass
    return 0, 0

def _logo_download(url):
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=6) as r:
            return r.read()
    except Exception:
        return None

def _crypto_coin(sym_u):
    """Map BTCUSD / ETHUSD / BTC / ETH ... to (coin ticker, icon id)."""
    if sym_u in CRYPTO_LOGO_IDS:
        return sym_u, CRYPTO_LOGO_IDS[sym_u]
    if sym_u.endswith("USD") and sym_u[:-3] in CRYPTO_LOGO_IDS:
        base = sym_u[:-3]
        return base, CRYPTO_LOGO_IDS[base]
    return None, None

def _logo_sources(sym_u):
    """Ordered list of PNG logo URLs for the symbol (empty for indices/commodities/rates/forex)."""
    coin, cid = _crypto_coin(sym_u)
    urls = []
    if coin:
        urls.append(f"https://assets.parqet.com/logos/symbol/{urllib.parse.quote(coin)}?format=png")
        urls.append(f"https://cdn.jsdelivr.net/gh/spothq/cryptocurrency-icons@master/128/color/{cid}.png")
    elif sym_u in ETF_ALIASES:
        urls.append(f"https://assets.parqet.com/logos/symbol/{urllib.parse.quote(sym_u)}?format=png")
    elif sym_u not in ALIASES:
        for t in dict.fromkeys((sym_u, yahoo_ticker(sym_u))):
            urls.append(f"https://assets.parqet.com/logos/symbol/{urllib.parse.quote(t)}?format=png")
    # Open ticker icon set as an extra fallback for equities and the main indices
    if (not coin and sym_u not in ALIASES) or sym_u in NVSTLY_INDEX_ICONS:
        for t in dict.fromkeys((sym_u, yahoo_ticker(sym_u) if sym_u not in NVSTLY_INDEX_ICONS else sym_u)):
            urls.append(f"https://cdn.jsdelivr.net/gh/nvstly/icons@main/ticker_icons/{urllib.parse.quote(t)}.png")
    return urls

def get_logo(sym):
    """Return (bytes, content_type) for company/ETF/index/crypto logo. PNG logos are cached and refreshed automatically."""
    sym_u = sym.upper()
    os.makedirs(LOGOS_DIR, exist_ok=True)
    safe = re.sub(r"[^A-Z0-9._-]", "_", sym_u)
    png_p = os.path.join(LOGOS_DIR, safe + ".png")
    stale_raw = None
    if os.path.isfile(png_p):
        try:
            with open(png_p, "rb") as f:
                cached_raw = f.read()
            w, h = _png_dims(cached_raw)
            if w >= 48 and h >= 48:
                if time.time() - os.path.getmtime(png_p) < LOGO_TTL:
                    return cached_raw, "image/png"
                stale_raw = cached_raw
        except Exception:
            pass

    for url in _logo_sources(sym_u):
        raw = _logo_download(url)
        if not raw:
            continue
        w, h = _png_dims(raw)
        if w >= 48 and h >= 48:
            try:
                with open(png_p, "wb") as f:
                    f.write(raw)
            except Exception:
                pass
            return raw, "image/png"

    if stale_raw:
        return stale_raw, "image/png"
    if sym_u in CUSTOM_LOGO_SVGS:
        return CUSTOM_LOGO_SVGS[sym_u].encode("utf-8"), "image/svg+xml"

    # Clean institutional SVG emblem fallback (tailored for ETFs, Crypto, Indices, Commodities, Equities)
    if sym in ETF_BADGES:
        col, top, sub = ETF_BADGES[sym]
        svg = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">'
               f'<circle cx="32" cy="32" r="30" fill="{col}" stroke="#ffffff33" stroke-width="2"/>'
               f'<text x="32" y="29" text-anchor="middle" fill="#fff" font-family="Segoe UI,Arial" font-weight="800" font-size="14">{top}</text>'
               f'<text x="32" y="45" text-anchor="middle" fill="#e2e8f0" font-family="Segoe UI,Arial" font-weight="600" font-size="10">{sub}</text></svg>')
    elif sym in ALIASES:
        sec = ALIASES[sym][2]
        col = {"Crypto": "#f59e0b", "Commodities": "#ca8a04", "Index": "#2563eb", "Currency": "#059669", "Rates": "#4f46e5", "Forex": "#0d9488"}.get(sec, "#374151")
        lbl = sym[:4]
        svg = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">'
               f'<circle cx="32" cy="32" r="30" fill="{col}"/>'
               f'<text x="32" y="38" text-anchor="middle" fill="#fff" font-family="Segoe UI,Arial" font-weight="800" font-size="16">{lbl}</text></svg>')
    else:
        palette = ["#2563eb", "#089981", "#7c3aed", "#db2777", "#ea580c", "#0284c7", "#4f46e5"]
        col = palette[zlib.crc32(sym.encode()) % len(palette)]
        lbl = sym[:4]
        fs = 20 if len(lbl) <= 2 else (16 if len(lbl) == 3 else 13)
        svg = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">'
               f'<circle cx="32" cy="32" r="30" fill="{col}"/>'
               f'<text x="32" y="{32 + fs//3}" text-anchor="middle" fill="#fff" font-family="Segoe UI,Arial" font-weight="800" font-size="{fs}">{lbl}</text></svg>')
    return svg.encode("utf-8"), "image/svg+xml"

def download_qqq():
    try:
        html = http_text(QQQ_WIKI_URL, timeout=12)
    except Exception:
        return None
    tables = re.findall(r"<table[^>]*class=\"[^\"]*wikitable[^\"]*\"[^>]*>([\s\S]*?)</table>", html)
    for tbl in tables:
        if "Ticker" not in tbl and "Symbol" not in tbl:
            continue
        rows = re.findall(r"<tr[^>]*>([\s\S]*?)</tr>", tbl)
        syms = []
        for row in rows[1:]:
            cells = re.findall(r"<t[dh][^>]*>([\s\S]*?)</t[dh]>", row)
            if not cells:
                continue
            txt = re.sub(r"<[^>]+>", "", cells[0]).strip().upper()
            if not SYM_RE.match(txt) and len(cells) > 1:
                txt = re.sub(r"<[^>]+>", "", cells[1]).strip().upper()
            if SYM_RE.match(txt) and txt not in syms:
                syms.append(txt)
        if 95 <= len(syms) <= 110:
            return syms
    return None

def refresh_system_lists(force=False):
    sp500_list(allow_network=True)
    today = to_ny(now_utc()).strftime("%Y-%m-%d")
    with LISTS_LOCK:
        old_sp = set(sp500_list(allow_network=False))
        old_qqq = set(SYS_CACHE["qqq"] or [])
        if not SYS_CACHE["qqq"]:
            c = read_json(LISTS_CACHE, {})
            if isinstance(c.get("qqq"), list) and len(c["qqq"]) >= 90:
                SYS_CACHE.update(date=c.get("date"), qqq=c["qqq"], mcaps=c.get("mcaps") or {})
        if force or (SYS_CACHE["date"] != today and time.time() - SYS_CACHE["tried"] > 300) or len(SYS_CACHE["mcaps"]) < 50:
            SYS_CACHE["tried"] = time.time()
            q = download_qqq() or SYS_CACHE["qqq"] or list(QQQ_FALLBACK)
            sp = list(sp500_list(allow_network=False))
            # Track S&P 500 & QQQ constituent changes
            with INTEL_LOCK:
                _load_intel()
                upds = list(INTEL["updates"])
                if old_sp and len(sp) >= 495:
                    add_sp, rem_sp = sorted(set(sp) - old_sp), sorted(old_sp - set(sp))
                    if add_sp or rem_sp:
                        upds.insert(0, {"date": today, "type": "etf", "msg": f"עדכון S&P 500: נכנסו {','.join(add_sp) or '—'} | יצאו {','.join(rem_sp) or '—'}"})
                if old_qqq and len(q) >= 95:
                    add_q, rem_q = sorted(set(q) - old_qqq), sorted(old_qqq - set(q))
                    if add_q or rem_q:
                        upds.insert(0, {"date": today, "type": "etf", "msg": f"עדכון QQQ: נכנסו {','.join(add_q) or '—'} | יצאו {','.join(rem_q) or '—'}"})
                INTEL["updates"] = upds[:40]
                _save_intel()
            all_syms = list(dict.fromkeys(sp + q))
            mcaps = dict(SYS_CACHE["mcaps"])
            # Primary: Nasdaq screener (all 6000 US stocks Market Cap in 1 call)
            nq_mc = nasdaq_screener_mcaps()
            for s in all_syms:
                if s in nq_mc:
                    mcaps[s] = nq_mc[s]
            # Secondary: Yahoo batch quote for any missing symbols
            missing = [s for s in all_syms if s not in mcaps]
            if missing:
                y_q = yahoo_batch_quotes(missing)
                for s in missing:
                    qd = y_q.get(yahoo_ticker(s).upper())
                    if qd and qd.get("marketCap"):
                        mcaps[s] = qd["marketCap"]
            if mcaps:
                SYS_CACHE.update(date=today, qqq=q, mcaps=mcaps)
                write_json(LISTS_CACHE, {"date": today, "qqq": q, "mcaps": mcaps})
            elif not SYS_CACHE["qqq"]:
                SYS_CACHE["qqq"] = q

def get_system_lists(force=False):
    if force:
        refresh_system_lists(force=True)
    else:
        with LISTS_LOCK:
            if not SYS_CACHE["qqq"]:
                c = read_json(LISTS_CACHE, {})
                if isinstance(c.get("qqq"), list) and len(c["qqq"]) >= 90:
                    SYS_CACHE.update(date=c.get("date"), qqq=c["qqq"], mcaps=c.get("mcaps") or {})
        if not SYS_CACHE["qqq"]:
            SYS_CACHE["qqq"] = list(QQQ_FALLBACK)
        if len(SYS_CACHE["mcaps"]) < 50 and time.time() - SYS_CACHE["tried"] > 60:
            threading.Thread(target=refresh_system_lists, daemon=True).start()
    sp = list(sp500_list(allow_network=False))
    qqq = list(SYS_CACHE["qqq"] or QQQ_FALLBACK)
    mcaps = SYS_CACHE.get("mcaps") or {}
    meta = SP.get("meta") or {}
    rank_sp = {s: i for i, s in enumerate(SP500_FALLBACK)}
    rank_q = {s: i for i, s in enumerate(QQQ_FALLBACK)}
    sort_mcap = lambda arr, fb: sorted(arr, key=lambda s: (-mcaps.get(s, 0), fb.get(s, 9999)))

    sp_sorted = sort_mcap(sp, rank_sp)
    qqq_sorted = sort_mcap(qqq, rank_q)
    out = [
        {"id": "sys_sp500", "name": f"📌 S&P 500 ({len(sp_sorted)} · לפי שווי שוק)", "color": "#2962ff", "symbols": sp_sorted, "system": True},
        {"id": "sys_qqq", "name": f"📌 QQQ - Nasdaq 100 ({len(qqq_sorted)} · לפי שווי שוק)", "color": "#089981", "symbols": qqq_sorted, "system": True},
        {"id": "sys_sectors", "name": "📌 11 הסקטורים (SPDR ETFs)", "color": "#ff9800", "symbols": [etf for _, etf, _ in SECTOR_DEFS], "system": True},
    ]
    SECTOR_FALLBACK = {
        "Information Technology": ["NVDA","AAPL","MSFT","AVGO","ORCL","AMD","CRM","ADBE","CSCO","ACN","IBM","INTU","QCOM","TXN","AMAT","NOW","PANW","MU","LRCX","KLAC","INTC","ADI","ANET","CRWD","APH","SNPS","CDNS","PLTR"],
        "Financials": ["BRK.B","JPM","V","MA","BAC","WFC","GS","MS","AXP","SPGI","BLK","C","SCHW","CB","MMC","PGR","COF","ICE","CME","AON","MCO","USB","PNC","TFC","AFL","MET","TRV","ALL"],
        "Health Care": ["LLY","UNH","JNJ","ABBV","MRK","TMO","ABT","DHR","ISRG","AMGN","PFE","SYK","VRTX","BSX","BMY","GILD","ELV","MDT","CI","REGN","CVS","MCK","HCA","ZTS","BDX","HUM"],
        "Consumer Discretionary": ["AMZN","TSLA","HD","MCD","LOW","BKNG","TJX","SBUX","NKE","CMG","MAR","ORLY","AZO","GM","F","ROST","DHI","ABNB","LEN","YUM","HLT","EBAY","TSCO","DRI","ULTA"],
        "Communication Services": ["META","GOOGL","GOOG","NFLX","TMUS","DIS","CMCSA","VZ","T","CHTR","EA","TTWO","LYV","OMC","FOXA","FOX","NWS","NWSA"],
        "Industrials": ["GE","CAT","RTX","HON","UNP","ETN","BA","LMT","DE","UPS","ADP","TT","PH","GEV","GD","NOC","ITW","EMR","MMM","CSX","WM","FDX","NSC","CTAS","CARR","URI","PCAR"],
        "Consumer Staples": ["WMT","COST","PG","KO","PEP","PM","MDLZ","MO","CL","TGT","KR","SYY","KMB","GIS","HSY","KDP","KHC","STZ","ADM","MNST","CHD","CLX"],
        "Energy": ["XOM","CVX","COP","EOG","SLB","MPC","PSX","VLO","WMB","OKE","KMI","OXY","HAL","DVN","FANG","TRGP","EQT","APA"],
        "Utilities": ["NEE","SO","DUK","CEG","SRE","AEP","D","VST","EXC","PEG","XEL","ED","PCG","WEC","EIX","AWK","ES","DTE","ETR","PPL"],
        "Real Estate": ["PLD","AMT","EQIX","WELL","SPG","DLR","O","PSA","CCI","VICI","CBRE","EXR","AVB","EQR","IRM","SBAC","VTR","MAA"],
        "Materials": ["LIN","SHW","APD","FCX","ECL","NEM","CTVA","CRH","VMC","MLM","NUE","DD","DOW","PPG","STLD","IFF","ALB","BALL"],
    }
    for gics, etf, title in SECTOR_DEFS:
        sec_syms = [s for s in sp_sorted if (meta.get(s) or ["", ""])[1] == gics]
        if not sec_syms:
            sec_syms = [s for s in SECTOR_FALLBACK.get(gics, [])]
        out.append({"id": "sys_" + etf.lower(), "name": "📌 " + title, "color": "#5c00ff",
                    "symbols": [etf] + sec_syms, "system": True})
    with INTEL_LOCK:
        _load_intel()
        ipo_syms = [x["symbol"] for x in INTEL["ipos"] if x.get("status") == "priced"] or [x["symbol"] for x in INTEL["ipos"]]
    if ipo_syms:
        out.insert(3, {"id": "sys_ipos", "name": f"🆕 הנפקות חדשות (IPOs · {len(ipo_syms)})", "color": "#00e2ff",
                       "symbols": ipo_syms, "system": True})
    return {"lists": out, "mcaps": mcaps, "date": SYS_CACHE.get("date") or SP.get("date")}

def fetch_vix():
    req = urllib.request.Request(YAHOO + "/v8/finance/chart/%5EVIX?range=5d&interval=1d", headers={"User-Agent": UA})
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            data = json.loads(r.read().decode("utf-8"))
    except (urllib.error.URLError, OSError, ValueError) as e:
        raise ApiError("VIX: אין תקשורת עם Yahoo (%s)" % e)
    try:
        res = data["chart"]["result"][0]
        price = res["meta"].get("regularMarketPrice")
        if price is None:
            price = [c for c in res["indicators"]["quote"][0]["close"] if c is not None][-1]
        price = float(price)
    except (KeyError, IndexError, TypeError, ValueError):
        raise ApiError("VIX: תשובה לא צפויה מ-Yahoo")
    if not 5 <= price <= 200:
        raise ApiError("VIX: ערך לא סביר (%s)" % price)
    return round(price, 2), {}

# ---------- S5FI: S&P 500 Stocks Above 50-Day Average (official daily index, no key needed) ----------
# Source: Investing.com historical-data API (instrument 1225324). It is the official S&P Dow Jones
# index that TradingView / StockCharts / Barchart show as S5FI; daily history starts 2007-01-02.
S5FI_INVESTING_ID = 1225324
S5FI_FIRST_DAY = "2007-01-01"
S5FI_CACHE = os.path.join(BASE, "s5fi_cache.json")
S5FI_LOCK = threading.Lock()
S5FI_URL = "https://api.investing.com/api/financialdata/historical/%d"
S5FI_REFERER = "https://www.investing.com/indices/s-p-500-stocks-above-50-day-average-historical-data"
# the API answers 403 to older browser strings (the shared UA above), so use a current Chrome one
S5FI_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0 Safari/537.36"

def _s5fi_num(raw, text):
    for v in (raw, text):
        if v is None or v == "":
            continue
        try:
            x = float(str(v).replace(",", ""))
            if math.isfinite(x):
                return x
        except ValueError:
            pass
    return None

def investing_s5fi(start, end):
    """Official S5FI daily rows for the date range (YYYY-MM-DD). Returns {day: (o, h, l, c)}."""
    url = S5FI_URL % S5FI_INVESTING_ID + "?" + urllib.parse.urlencode(
        {"start-date": start, "end-date": end, "time-frame": "Daily", "add-missing-rows": "false"})
    req = urllib.request.Request(url, headers={"User-Agent": S5FI_UA, "Accept": "application/json",
                                               "domain-id": "www", "Referer": S5FI_REFERER})
    try:
        with urllib.request.urlopen(req, timeout=25) as r:
            data = json.loads(r.read().decode("utf-8"))
    except (urllib.error.URLError, OSError, ValueError) as e:
        raise ApiError("S5FI: אין תקשורת עם Investing.com (%s)" % e)
    out = {}
    for item in data.get("data") or []:
        try:
            day = datetime.fromtimestamp(float(item["rowDateRaw"]), timezone.utc).strftime("%Y-%m-%d")
        except (KeyError, TypeError, ValueError, OSError):
            try:
                day = datetime.strptime(item["rowDate"], "%b %d, %Y").strftime("%Y-%m-%d")
            except (KeyError, TypeError, ValueError):
                continue
        o = _s5fi_num(item.get("last_openRaw"), item.get("last_open"))
        h = _s5fi_num(item.get("last_maxRaw"), item.get("last_max"))
        l = _s5fi_num(item.get("last_minRaw"), item.get("last_min"))
        c = _s5fi_num(item.get("last_closeRaw"), item.get("last_close"))
        if c is None:
            continue
        o = c if o is None else o
        h = max(o, c) if h is None else max(h, o, c)
        l = min(o, c) if l is None else min(l, o, c)
        out[day] = (o, h, l, c)
    return out

def s5fi_rows():
    """All daily S5FI rows {day: (o, h, l, c)}. Saved in s5fi_cache.json; one small request refreshes it."""
    ny = to_ny(now_utc())
    mins = ny.hour * 60 + ny.minute
    ttl = 60 if ny.weekday() < 5 and 240 <= mins < 1260 else 900
    with S5FI_LOCK:
        c = read_json(S5FI_CACHE, {})
        rows = c.get("rows") if isinstance(c.get("rows"), dict) else {}
        if rows and isinstance(c.get("t"), (int, float)) and time.time() - c["t"] < ttl:
            return rows
        try:
            if len(rows) > 100:
                last = max(rows)
                start = (datetime.strptime(last, "%Y-%m-%d") - timedelta(days=7)).strftime("%Y-%m-%d")
                got = investing_s5fi(start, ny.strftime("%Y-%m-%d"))
            else:
                # the API returns at most 5000 rows per request, so the full history needs two ranges
                got = {}
                for a, b in ((S5FI_FIRST_DAY, "2015-12-31"), ("2015-01-01", ny.strftime("%Y-%m-%d"))):
                    got.update(investing_s5fi(a, b))
            if len(got) < 100:
                raise ApiError("S5FI: תשובה חסרה מ-Investing.com (%d שורות)" % len(got))
            rows.update(got)
            write_json(S5FI_CACHE, {"t": time.time(), "rows": rows})
        except ApiError:
            if not rows:          # no saved data to fall back on
                raise
        return rows

def s5fi_candles(tf):
    if tf not in ("D", "W", "M", "Y"):
        raise ApiError("S5FI זמין בתדירות יומית, שבועית, חודשית ושנתית בלבד")
    rows = s5fi_rows()
    days = sorted(rows)
    if tf == "D":
        raw = [{"t": iso(datetime.strptime(d, "%Y-%m-%d")), "o": rows[d][0], "h": rows[d][1],
                "l": rows[d][2], "c": rows[d][3], "v": 0} for d in days]
        return to_candles(raw, tf)
    points = [(datetime.strptime(d, "%Y-%m-%d"), rows[d][3]) for d in days]
    return to_candles(close_only_rows(points, tf), tf)

def compute_s5fi():
    """Latest official S5FI value: percent of S&P 500 stocks above their 50-day average."""
    rows = s5fi_rows()
    days = sorted(rows)
    if len(days) < 2:
        raise ApiError("S5FI: אין מספיק נתונים")
    return round(rows[days[-1]][3], 2), {"previous": round(rows[days[-2]][3], 2), "date": days[-1]}

MARKET = {}
MKT_LOCK = threading.Lock()
_started = []

def _set(name, fn):
    old = MARKET.get(name) or {}
    try:
        val, extra = fn()
        MARKET[name] = dict({"value": val, "t": time.time(), "error": None}, **extra)
    except Exception as e:   # hide stale breadth data; retain the last good VIX value
        msg = str(e) if isinstance(e, ApiError) else "תקלה: %r" % e
        MARKET[name] = {"value": None if name == "s5fi" else old.get("value"),
                        "t": old.get("t"), "error": msg,
                        "valid": old.get("valid"), "total": old.get("total"),
                        "previous": old.get("previous"), "previousValid": old.get("previousValid")}

def refresh_market():
    if not MKT_LOCK.acquire(blocking=False):
        return
    try:
        _set("s5fi", compute_s5fi)
        _set("vix", fetch_vix)
    finally:
        MKT_LOCK.release()

def market_loop():
    while True:
        try:
            refresh_market()
            refresh_system_lists()
        except Exception:
            pass
        time.sleep(20 if in_session(to_ny(now_utc())) else 300)

def lists_loop():
    while True:
        try:
            refresh_system_lists()
            refresh_intel()
        except Exception:
            pass
        time.sleep(1800)

def refresh_logos():
    """Pre-fetch missing logos and refresh stale ones for the user's lists and the market symbols."""
    syms = set(MARKET_SYMBOLS) | set(ALIASES.keys()) | {"BTCUSD", "ETHUSD", "SOLUSD"}
    try:
        ud = read_json(USERDATA, {})
        if isinstance(ud, dict):
            for l in (ud.get("lists") or []):
                for s in (l.get("symbols") or []):
                    if isinstance(s, str):
                        syms.add(s.upper())
    except Exception:
        pass
    for s in sorted(syms):
        if not SYM_RE.match(s):
            continue
        try:
            get_logo(s)
        except Exception:
            pass
        time.sleep(0.1)

def logos_loop():
    while True:
        try:
            refresh_logos()
        except Exception:
            pass
        time.sleep(6 * 3600)

def warm_yahoo():
    """Open the Yahoo session at startup, so the first request from the app is fast."""
    try:
        yahoo_session()
        yahoo_get_json("https://query1.finance.yahoo.com/v7/finance/quote?symbols=SPY,AAPL")
    except Exception:
        pass

def start_workers():
    if not _started:
        _started.append(1)
        threading.Thread(target=market_loop, daemon=True).start()
        threading.Thread(target=lists_loop, daemon=True).start()
        threading.Thread(target=logos_loop, daemon=True).start()
        threading.Thread(target=warm_yahoo, daemon=True).start()
        demo_trader.start_background()

# ---------- Symbol info table ----------
ASSET_NAMES = {}

def asset_name(sym):
    if sym not in ASSET_NAMES and all(keys()):
        try:
            d = api_get("/v2/assets/" + sym, {}, host=TRADING)
            name = re.sub(r"\s+(Class [A-Z] )?(Common Stock|Ordinary Shares?)$", "", d.get("name") or "")
            if name:
                ASSET_NAMES[sym] = name
        except ApiError:
            pass
    return ASSET_NAMES.get(sym, "")

def search_symbols(query, limit=30):
    """Search known symbols (watchlists + macro aliases + S&P 500 metadata + cached asset names)."""
    q = (query or "").strip().upper()
    sp = sp500_list(allow_network=False)
    sp_set = set(sp)
    meta = SP.get("meta") or {}
    seen, pool = set(), []
    for lst in read_json(USERDATA, DEFAULT_DATA).get("lists", []):
        for s in lst.get("symbols", []):
            if s not in seen:
                seen.add(s)
                pool.append(s)
    for s in ALIASES:
        if s not in seen:
            seen.add(s)
            pool.append(s)
    sector_map = {etf: title for _, etf, title in SECTOR_DEFS}
    for _, etf, _ in SECTOR_DEFS:
        if etf not in seen:
            seen.add(etf)
            pool.append(etf)
    for s in sp:
        if s not in seen:
            seen.add(s)
            pool.append(s)
    for s in (SYS_CACHE.get("qqq") or QQQ_FALLBACK):
        if s not in seen:
            seen.add(s)
            pool.append(s)
    with INTEL_LOCK:
        _load_intel()
        ipo_map = {x["symbol"]: x for x in INTEL["ipos"]}
        intel_names = dict(INTEL["names"])
    for s in ipo_map:
        if s not in seen:
            seen.add(s)
            pool.append(s)
    scored = []
    for idx, s in enumerate(pool):
        if s in ALIASES:
            name, sector = ALIASES[s][1], ALIASES[s][2]
        elif s in sector_map:
            name, sector = sector_map[s], "Sector ETF"
        elif s in ipo_map:
            name, sector = ipo_map[s].get("name") or intel_names.get(s, ""), "IPO (" + (ipo_map[s].get("date") or "New") + ")"
        else:
            m = meta.get(s)
            name = intel_names.get(s) or (m[0] if m else "") or ASSET_NAMES.get(s, "")
            sector = m[1] if m else ""
        if not q:
            scored.append((0, idx, s, name, sector))
        else:
            su, nu, sec_u = s.upper(), name.upper(), sector.upper()
            if su == q:
                rank = 0
            elif su.startswith(q):
                rank = 1
            elif q in su:
                rank = 2
            elif nu.startswith(q):
                rank = 3
            elif q in nu or q in sec_u:
                rank = 4
            else:
                continue
            scored.append((rank, idx, s, name, sector))
    scored.sort(key=lambda x: (x[0], x[1]))
    return [{"symbol": s, "name": n, "sector": sec, "in_sp500": s in sp_set}
            for _, _, s, n, sec in scored[:limit]]

def get_info(sym):
    cs = get_bars_smart(sym, "D")
    if len(cs) < 20:
        raise ApiError("אין מספיק נתונים לחישוב")
    gap_min = setting("gapMin", 0.5)
    gap_look = int(setting("gapLookback", 1500))
    def build():
        closes = [c["c"] for c in cs]
        last = closes[-1]
        atr = atr14(cs)
        closed, total = gap_close_stats(cs, gap_min, min(gap_look, 3000))
        sp = sp500_list(allow_network=False)
        m = SP["meta"].get(sym)
        al = ALIASES.get(sym)
        with INTEL_LOCK:
            _load_intel()
            iname = INTEL["names"].get(sym, "")
        fund = yahoo_fundamentals(sym, last_price=last) if (not is_yahoo_sym(sym) or sym in ALIASES) else {}
        return {"symbol": sym, "name": (al[1] if al else "") or iname or (m[0] if m else "") or asset_name(sym),
                "sector": (al[2] if al else "") or (m[1] if m else ""), "industry": m[2] if m else "",
                "close": last, "atr": atr, "atr_pct": atr / last * 100 if atr else None,
                "rsi": rsi14(closes), "sma150": sma_last(closes, 150), "sma200": sma_last(closes, 200),
                "gap": {"closed": closed, "total": total}, "in_sp500": sym in sp, "bars": len(cs),
                "fund": fund, "renamedTo": KNOWN_RENAMES.get(sym)}
    return cached(("info", sym, gap_min, gap_look, len(cs), cs[-1]["c"]), 15, build)

def ai_analyze(sym, question=""):
    info = get_info(sym)
    fd = info.get("fund") or {}
    gk = gemini_key()
    ctx = (f"Symbol: {sym} ({info.get('name','')}), Sector: {info.get('sector','')}, Price: ${info.get('close')}, "
           f"ATR14: {info.get('atr_pct'):.2f}% if info.get('atr_pct') else N/A, RSI14: {info.get('rsi')}, "
           f"SMA150: {info.get('sma150')}, SMA200: {info.get('sma200')}, GapClose5Y: {info.get('gap')}, "
           f"InSP500: {info.get('in_sp500')}, Fundamentals: MarketCap={fd.get('marketCap')}, Rev={fd.get('revenue')}, "
           f"PE={fd.get('pe')}, FwdPE={fd.get('forwardPe')}, PS={fd.get('ps')}, ROE={fd.get('roe')}, "
           f"ProfitMargin={fd.get('profitMargin')}, DebtEq={fd.get('debtToEquity')}, Target={fd.get('targetPrice')}, "
           f"DaysToEarnings={fd.get('daysToEarnings')}.")
    if gk:
        try:
            prompt = f"אתה אנליסט מניות מקצועי. ענה בעברית קצרה, מדויקת ומבוססת נתונים.\nנתוני המניה:\n{ctx}\nשאלת המשתמש: {question or 'תן סקירה טכנית ופנדמנטלית מלאה כולל נקודות חוזקה וסיכון.'}"
            req = urllib.request.Request(
                f"https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash:generateContent?key={urllib.parse.quote(gk)}",
                data=json.dumps({"contents": [{"parts": [{"text": prompt}]}]}).encode("utf-8"),
                headers={"Content-Type": "application/json"}, method="POST"
            )
            with urllib.request.urlopen(req, timeout=20) as r:
                d = json.loads(r.read().decode("utf-8"))
            txt = (((d.get("candidates") or [{}])[0].get("content") or {}).get("parts") or [{}])[0].get("text")
            if txt:
                return {"answer": txt, "mode": "gemini"}
        except Exception:
            pass
    # Deterministic local analysis fallback (always works free, zero API key)
    c = info["close"]
    lines = [f"📊 ניתוח חכם עבור {sym} ({info.get('name','')}) — מחיר נוכחי ${c:.2f}:"]
    if info.get("sma150"):
        diff150 = (c / info["sma150"] - 1) * 100
        lines.append(f"• מגמה מול SMA 150: {'מעל' if diff150 >= 0 else 'מתחת'} ב-{abs(diff150):.1f}%.")
    if info.get("sma200"):
        diff200 = (c / info["sma200"] - 1) * 100
        lines.append(f"• מגמה מול SMA 200: {'מעל' if diff200 >= 0 else 'מתחת'} ב-{abs(diff200):.1f}%.")
    if info.get("rsi") is not None:
        r = info["rsi"]
        st = "מומנטום מאוזן" if 35 <= r <= 65 else ("אזור קניית-יתר" if r > 70 else ("אזור מכירת-יתר" if r < 30 else "מומנטום"))
        lines.append(f"• RSI (14): {r:.1f} ({st}).")
    if info.get("atr_pct") is not None:
        lines.append(f"• תנודתיות ATR (14): {info['atr_pct']:.2f}% (${info['atr']:.2f} ליום).")
    gp = info.get("gap") or {}
    if gp.get("total"):
        lines.append(f"• סטטיסטיקת סגירת גאפים ב-5 שנים: {gp['closed']}/{gp['total']} ({gp['closed']/gp['total']*100:.1f}%).")
    if fd.get("pe") or fd.get("roe") or fd.get("targetPrice"):
        parts = []
        if fd.get("pe"): parts.append(f"P/E {fd['pe']:.1f}x")
        if fd.get("forwardPe"): parts.append(f"Fwd P/E {fd['forwardPe']:.1f}x")
        if fd.get("roe"): parts.append(f"ROE {fd['roe']:.1f}%")
        if fd.get("targetPrice"): parts.append(f"מחיר יעד אנליסטים ${fd['targetPrice']:.2f}")
        lines.append("• פנדמנטלי: " + " | ".join(parts) + ".")
    if fd.get("daysToEarnings") is not None:
        lines.append(f"• מועד דו״ח רווחים הבא: בעוד {fd['daysToEarnings']} ימים ({fd.get('earningsDate','')}).")
    return {"answer": "\n".join(lines), "mode": "local"}

# ---------- Web server ----------
class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def send(self, code, body, ctype="application/json; charset=utf-8"):
        if not isinstance(body, bytes):
            body = json.dumps(body, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def local_only(self):
        return self.headers.get("Host", "") in ("127.0.0.1:%d" % PORT, "localhost:%d" % PORT)

    def do_GET(self):
        if not self.local_only():
            return self.send(403, {"error": "forbidden"})
        u = urllib.parse.urlparse(self.path)
        q = dict(urllib.parse.parse_qsl(u.query))
        try:
            if u.path == "/":
                with open(os.path.join(BASE, "index.html"), "rb") as f:
                    return self.send(200, f.read(), "text/html; charset=utf-8")
            if u.path in LIB_FILES:
                with open(os.path.join(BASE, "lib", LIB_FILES[u.path]), "rb") as f:
                    return self.send(200, f.read(), "application/javascript; charset=utf-8")
            if u.path in ("/favicon.ico", "/icon.ico", "/icon.png"):
                icon_file, icon_type = ("icon.png", "image/png") if u.path == "/icon.png" else ("icon.ico", "image/x-icon")
                icon_path = os.path.join(BASE, icon_file)
                if os.path.isfile(icon_path):
                    with open(icon_path, "rb") as f:
                        return self.send(200, f.read(), icon_type)
            if u.path == "/api/state":
                return self.send(200, {"data": load_user_data(), "freeLive": not all(keys())})
            if u.path == "/api/bars":
                sym, tf, ext = q.get("symbol", "").upper(), q.get("tf", "D"), q.get("ext") == "1"
                if not SYM_RE.match(sym) or tf not in TF:
                    return self.send(400, {"error": "סימול לא נתמך"})
                return self.send(200, {"candles": get_bars_smart(sym, tf, ext=ext)})
            if u.path == "/api/quotes":
                syms = [s.strip().upper() for s in q.get("symbols", "").split(",") if SYM_RE.match(s.strip().upper())]
                if not syms:
                    return self.send(200, {"quotes": {}, "phase": session_phase()})
                return self.send(200, {"quotes": get_quotes(syms), "phase": session_phase()})
            if u.path == "/api/info":
                sym = q.get("symbol", "").upper()
                if not SYM_RE.match(sym):
                    return self.send(400, {"error": "סימול לא נתמך בשלב הזה"})
                return self.send(200, get_info(sym))
            if u.path == "/api/market":
                return self.send(200, MARKET)
            if u.path == "/api/demo":
                return self.send(200, demo_trader.api_snapshot())
            if u.path == "/api/search":
                return self.send(200, {"results": search_symbols(q.get("q", ""))})
            if u.path == "/api/fundamentals":
                sym = q.get("symbol", "").upper()
                if not SYM_RE.match(sym):
                    return self.send(400, {"error": "סימול לא נתמך"})
                b = yahoo_fundamentals_bundle(sym)
                return self.send(200, {"symbol": sym, "fund": b["fund"], "statements": b["statements"], "earnings": b["earnings"],
                                        "forecast": b.get("forecast") or [], "ratings": b.get("ratings") or [],
                                        "upgrades": b.get("upgrades") or [], "performance": b.get("performance") or {},
                                        "dividends": b.get("dividends") or []})
            if u.path == "/api/events":
                sym = q.get("symbol", "").upper()
                if not SYM_RE.match(sym):
                    return self.send(400, {"error": "סימול לא נתמך"})
                return self.send(200, yahoo_events(sym))
            if u.path == "/api/system_lists":
                return self.send(200, get_system_lists(force=q.get("refresh") == "1"))
            if u.path == "/api/logo":
                sym = q.get("symbol", "").upper()
                if not SYM_RE.match(sym):
                    return self.send(404, {"error": "invalid"})
                raw, ctype = get_logo(sym)
                self.send_response(200)
                self.send_header("Content-Type", ctype)
                self.send_header("Content-Length", str(len(raw)))
                self.send_header("Cache-Control", "public, max-age=86400")
                self.end_headers()
                return self.wfile.write(raw)
            if u.path == "/api/updates":
                if q.get("refresh") == "1":
                    refresh_intel(force=True)
                with INTEL_LOCK:
                    _load_intel()
                    return self.send(200, {
                        "date": INTEL["date"], "updates": INTEL["updates"],
                        "ipos": INTEL["ipos"][:25], "splits": INTEL["splits"][:25],
                        "renames": KNOWN_RENAMES
                    })
            if u.path == "/api/ai":
                sym = q.get("symbol", "").upper()
                if not SYM_RE.match(sym):
                    return self.send(400, {"error": "סימול לא נתמך"})
                return self.send(200, ai_analyze(sym, q.get("q", "")))
            self.send(404, {"error": "not found"})
        except ApiError as e:
            self.send(502, {"error": str(e)})
        except Exception as e:
            self.send(500, {"error": "תקלה פנימית: %r" % e})

    def do_POST(self):
        # the custom header blocks other websites from posting to this local server
        if not self.local_only() or self.headers.get("X-App") != "mycharts":
            return self.send(403, {"error": "forbidden"})
        try:
            n = int(self.headers.get("Content-Length", 0))
            max_len = 15000000 if self.path == "/api/screenshot" else 2000000
            if n > max_len:
                return self.send(413, {"error": "too large"})
            body = json.loads(self.rfile.read(n).decode("utf-8"))
            if self.path == "/api/data":
                if not isinstance(body.get("lists"), list) or not isinstance(body.get("drawings"), dict):
                    return self.send(400, {"error": "bad data"})
                old = read_json(USERDATA, {})
                def _count(d):
                    if not isinstance(d, dict) or not isinstance(d.get("lists"), list):
                        return 0
                    return sum(len([x for x in l.get("symbols") or [] if isinstance(x, str)])
                               for l in d["lists"] if isinstance(l, dict))
                if _count(old) >= 5 and _count(body) == 0:
                    return self.send(409, {"error": "השמירה נדחתה: היא הייתה מוחקת את כל הרשימות. הנתונים הקודמים נשמרו."})
                write_json(USERDATA, body, backup=True)
            elif self.path == "/api/screenshot":
                import base64, re
                data_url = str(body.get("dataUrl", ""))
                if not data_url.startswith("data:image/png;base64,"):
                    return self.send(400, {"error": "bad image data"})
                raw_png = base64.b64decode(data_url.split(",", 1)[1])
                req_dir = str(body.get("dir", "")).strip()
                out_dir = os.path.expanduser(req_dir) if req_dir else os.path.join(os.path.expanduser("~"), "Pictures", "MyCharts")
                try:
                    os.makedirs(out_dir, exist_ok=True)
                except Exception:
                    out_dir = os.path.join(BASE, "screenshots")
                    os.makedirs(out_dir, exist_ok=True)
                fname = re.sub(r"[^A-Za-z0-9._-]", "_", str(body.get("filename", "chart.png"))) or "chart.png"
                if not fname.lower().endswith(".png"):
                    fname += ".png"
                out_path = os.path.join(out_dir, fname)
                with open(out_path, "wb") as f:
                    f.write(raw_png)
                return self.send(200, {"ok": True, "path": os.path.abspath(out_path)})
            elif self.path == "/api/keys":
                k, s = str(body.get("key", "")).strip(), str(body.get("secret", "")).strip()
                gk = str(body.get("gemini_key", "")).strip()
                old = read_json(CONFIG, {})
                new_cfg = {"key": k or old.get("key", ""), "secret": s or old.get("secret", "")}
                if gk or "gemini_key" in body:
                    new_cfg["gemini_key"] = gk
                elif old.get("gemini_key"):
                    new_cfg["gemini_key"] = old["gemini_key"]
                write_json(CONFIG, new_cfg)
                CACHE.clear()
                threading.Thread(target=refresh_market, daemon=True).start()
                if new_cfg.get("key") and new_cfg.get("secret") and (k or s):
                    try:
                        api_get("/v2/stocks/snapshots", {"symbols": "SPY", "feed": "iex"})
                    except ApiError as e:
                        write_json(CONFIG, old)
                        return self.send(502, {"error": str(e)})
            else:
                return self.send(404, {"error": "not found"})
            self.send(200, {"ok": True})
        except Exception as e:
            self.send(500, {"error": "תקלה פנימית: %r" % e})

def main():
    url = "http://127.0.0.1:%d/" % PORT
    try:
        srv = ThreadingHTTPServer(("127.0.0.1", PORT), Handler)
    except OSError:
        print("The app is probably already running:", url)
        webbrowser.open(url)
        return
    start_workers()
    print("MyCharts is running:", url)
    print("Keep this window open. Close it to stop the app.")
    if "--no-browser" not in sys.argv:
        threading.Timer(0.8, webbrowser.open, [url]).start()
    srv.serve_forever()

if __name__ == "__main__":
    main()
