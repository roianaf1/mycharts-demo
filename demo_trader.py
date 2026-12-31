# -*- coding: utf-8 -*-
"""Demo trading model for MyCharts (paper money, no real orders).

Rules (agreed with the user):
- Start: first trading day on/after 2027-01-01. Main capital 10,000 USD, max 5 positions,
  2,000 USD per position (fractional shares).
- Scan: US stocks, market cap >= 2B, listed >= 1 year.
- Buy (real time only, regular session only): price crosses up through SMA150, at most 1% above it,
  SMA150 today > SMA150 5 trading days ago, last 5 days not all within 1% of SMA150 ("boring stock"),
  no earnings report in the next 7 days (unknown date = no buy).
- Sell: stop at SMA150 - 0.5%; after the stock is up >= 5% the stop moves to entry - 1.5*ATR14(entry);
  take profit at (3-year max premium above SMA150) - 1 percentage point above the current SMA150;
  earnings: sell ~15:50 ET on the last session before a before-open report, or on the report day
  for an after-close report.
- VOO: separate "extra money" wallet (default 10,000 USD). Same rule as the shared Market Sentiment
  app: in the last 10 minutes before the close, buy 1 VOO share (max once per day) if ANY of:
  F&G <= 9, VIX >= 30, SPY has 3+ consecutive red daily candles, or S5FI < 20
  (S5FI = % of S&P 500 stocks with last price above their 50-day SMA).
- Costs: commission = 0.01 USD per share, minimum 1.50 USD, maximum 1.8% of the trade value.
  On a profitable stock sale, VAT of 25% of the gross profit is deducted. P&L in the journal is net.
- If the PC was off: completed days are caught up from daily bars. Existing positions get stops,
  targets, earnings exits and VOO buys. New stock positions are NOT opened on historical data.
"""
import base64
import bisect
import hashlib
import json
import os
import re
import shutil
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta, timezone
from math import floor

BASE = os.path.dirname(os.path.abspath(__file__))
STATE_PATH = os.environ.get("DEMO_STATE_PATH") or os.path.join(BASE, "demo_state.json")
CACHE_PATH = os.environ.get("DEMO_CACHE_PATH") or os.path.join(BASE, "demo_cache.json")
BACKUP_DIR = os.path.join(BASE, "backups")

START_DATE = os.environ.get("DEMO_START", "2027-01-01")
START_CAPITAL = 10000.0
VOO_EXTRA = float(os.environ.get("DEMO_VOO_EXTRA", "10000"))
MAX_POSITIONS = 5
SLOT = START_CAPITAL / MAX_POSITIONS          # 2,000 per position
SMA_N = 150
SMA_UP_LOOKBACK = 5
ENTRY_MAX_PREMIUM = 0.01                       # at most 1% above SMA150
CANDIDATE_MAX_BELOW = 0.12                     # technical pre-filter: last close up to 12% below SMA
STOP_BELOW_SMA = 0.005                         # stop = SMA150 - 0.5%
ATR_ACTIVATE_GAIN = 0.05                       # after +5% use ATR stop
ATR_MULT = 1.5
ATR_N = 14
RESIST_YEARS_DAYS = 365 * 3
RESIST_GIVEBACK = 1.0                          # sell 1 percentage point below the 3y max premium
MIN_TARGET_PCT = 0.25
ANNOY_DAYS = 5
ANNOY_BAND = 0.01
EARNINGS_BLOCK_DAYS = 7
VOO_OFFSET_MIN = 10                            # 10 minutes before close
FG_GREEN_MAX = 9                               # VOO app signals (Market Sentiment)
VIX_GREEN_MIN = 30
SPY_GREEN_MIN = 3
S5FI_GREEN_MAX = 20
S5FI_SMA_N = 50
S5FI_MIN_VALID = 450
S5FI_REFRESH_SEC = 150                         # live S5FI refresh inside the 10-min window
FG_URL = "https://production.dataviz.cnn.io/index/fearandgreed/graphdata"
FG_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
}
_SIG_TTL = 25
_FG_LIVE = {"t": 0.0, "v": None, "day": None}
_VIX_LIVE = {"t": 0.0, "v": None}
_VIX_DAILY = {"t": 0.0, "m": {}}
_S5FI_LIVE = {"day": None, "t": 0.0, "pct": None, "valid": 0}
DAY_FINAL_DELAY_MIN = 20                       # wait after close before using today's daily bar
MIN_MCAP = 2e9
MIN_LISTED_DAYS = 365
MAIN_HOST = os.environ.get("DEMO_ALPACA_TRADING") or "https://paper-api.alpaca.markets"
DATA_HOST = os.environ.get("DEMO_ALPACA_DATA") or "https://data.alpaca.markets"
HIST_DAYS_NEW = 560                            # calendar days of history for a new symbol
HIST_TRIM_BARS = 320
TICK_SEC = int(os.environ.get("DEMO_TICK", "10"))          # idle / closed market check
LIVE_TICK_SEC = int(os.environ.get("DEMO_LIVE_TICK", "3"))  # regular session: near real time
ROLE_POLL_SEC = 10
GH_REPO = os.environ.get("DEMO_GH_REPO") or "roianaf1/mycharts-demo"
GH_API = "https://api.github.com"
LEASE_SEC = 120                                # PC heartbeat to the shared repo
LEASE_TTL = 300                                # the lease stays valid this long after a heartbeat
SYNC_PULL_SEC = 30                             # how often the PC checks GitHub for a newer state
EX_SYMS = {"NASDAQ", "NYSE", "AMEX"}
SYM_FILTER = re.compile(r"^[A-Z]{1,5}([.-][A-Z])?$")
NAME_EXCLUDE = re.compile(r"\b(preferred|warrant|warrants|rights?|notes?\s+due|when[-\s]?issued)\b", re.I)

LOCK = threading.RLock()
CACHE_LOCK = threading.Lock()
YAHOO_QUOTE_LOCK = threading.Lock()
_CAL = {}
_EARN_CACHE = {}
_STARTED = []
_CACHE_MEM = {"key": None, "c": None}
_TRADER_ROLE = {"f": None}
_LIVE_FLAG = {"live": False}
_SYNC = {"digest": None, "t_hb": 0.0, "t_pull": 0.0, "lease_sha": None, "state_sha": None, "err": ""}
_CACHE_READY = {"day": None}
_CACHE_FAIL = {"comp": None, "t": 0.0, "msg": ""}


class DemoError(Exception):
    pass


# ---------------------------------------------------------------- time helpers
def nth_sunday(year, month, n):
    d = datetime(year, month, 1)
    return d + timedelta(days=(6 - d.weekday()) % 7 + 7 * (n - 1))


def to_ny(dt_utc):
    start = nth_sunday(dt_utc.year, 3, 2).replace(hour=7, tzinfo=timezone.utc)
    end = nth_sunday(dt_utc.year, 11, 1).replace(hour=6, tzinfo=timezone.utc)
    hours = -4 if start <= dt_utc < end else -5
    return (dt_utc + timedelta(hours=hours)).replace(
        tzinfo=timezone(timedelta(hours=hours), "EDT" if hours == -4 else "EST"))


def now_utc():
    return datetime.now(timezone.utc)


def ziso(dt=None):
    return (dt or now_utc()).strftime("%Y-%m-%dT%H:%M:%SZ")


def ny_stamp(dt=None):
    return to_ny(dt or now_utc()).strftime("%Y-%m-%d %H:%M")


def parse_iso(s):
    try:
        return datetime.strptime(s[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc)
    except Exception:
        return now_utc()


def now_minutes_ny(ny):
    return ny.hour * 60 + ny.minute


# ---------------------------------------------------------------- json / state
def _read_json(path, default):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return default
    except (ValueError, OSError):
        try:
            os.replace(path, path + ".damaged")
        except OSError:
            pass
        return default


def _atomic_write(path, obj):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(obj, f, ensure_ascii=False, separators=(",", ":"))
    os.replace(tmp, path)


def _backup(path, prefix, keep=40):
    try:
        if not os.path.isfile(path):
            return
        os.makedirs(BACKUP_DIR, exist_ok=True)
        dst = os.path.join(BACKUP_DIR, prefix + "." + time.strftime("%Y%m%d-%H%M%S") + ".bak")
        if not os.path.exists(dst):
            shutil.copy2(path, dst)
        names = sorted(f for f in os.listdir(BACKUP_DIR) if f.startswith(prefix + ".") and f.endswith(".bak"))
        for old in names[:-keep]:
            try:
                os.remove(os.path.join(BACKUP_DIR, old))
            except OSError:
                pass
    except OSError:
        pass


def new_state():
    return {
        "version": 1,
        "created": ziso(),
        "start_date": START_DATE,
        "trade_start": None,
        "main": {"start": START_CAPITAL, "cash": START_CAPITAL},
        "voo": {"start": VOO_EXTRA, "cash": VOO_EXTRA, "shares": 0, "cost": 0.0, "checked": [],
                "signals": None},
        "positions": [],
        "journal": [],
        "events": [],
        "done_days": {},
        "live_date": None,
        "plan_date": None,
        "plan": [],
        "plan_built": None,
        "marks": {},
        "sold_today": {"date": None, "syms": []},
        "next_id": 1,
        "status": "המודל מאותחל",
        "status_kind": "idle",
        "last_tick": None,
        "errors": [],
    }


def load_state():
    with LOCK:
        st = _read_json(STATE_PATH, None)
        if not isinstance(st, dict) or "main" not in st:
            st = new_state()
            _atomic_write(STATE_PATH, st)
            return st
        # small migrations / defaults
        base = new_state()
        for k, v in base.items():
            st.setdefault(k, v)
        st["voo"].setdefault("checked", [])
        if st["voo"].get("checked_date") and st["voo"]["checked_date"] not in st["voo"]["checked"]:
            st["voo"]["checked"].append(st["voo"]["checked_date"])
        st["voo"].setdefault("signals", None)
        st["main"].setdefault("start", START_CAPITAL)
        return st


def save_state(st, backup=False):
    with LOCK:
        if backup:
            _backup(STATE_PATH, "demo_state.json")
        try:
            _atomic_write(STATE_PATH, st)
        except OSError:
            time.sleep(0.3)
            _atomic_write(STATE_PATH, st)


def _cache_key():
    try:
        s = os.stat(CACHE_PATH)
        return (CACHE_PATH, s.st_mtime_ns, s.st_size)
    except OSError:
        return None


def load_cache():
    """Keep the market cache in memory; reload from disk only when the file changed."""
    key = _cache_key()
    if key is not None and _CACHE_MEM["key"] == key and _CACHE_MEM["c"] is not None:
        return _CACHE_MEM["c"]
    c = _read_json(CACHE_PATH, None)
    if not isinstance(c, dict):
        c = {}
    c.setdefault("hist", {})
    c.setdefault("symbols", [])
    c.setdefault("voo", {})
    c.setdefault("spy", {})
    c.setdefault("earn", {})
    c.setdefault("res", {})
    if key is not None:
        _CACHE_MEM.update(key=key, c=c)
    return c


def save_cache(c):
    try:
        _atomic_write(CACHE_PATH, c)
        _CACHE_MEM.update(key=_cache_key(), c=c)
    except OSError as e:
        log_error_state("לא ניתן לשמור את מאגר המניות: %s" % e)


def event(st, msg):
    ev = st.setdefault("events", [])
    ev.append({"ts": ziso(), "et": ny_stamp(), "msg": msg})
    del ev[:-150]


def log_error_state(msg):
    try:
        st = load_state()
        errs = st.setdefault("errors", [])
        errs.append({"ts": ziso(), "msg": str(msg)[:400]})
        del errs[:-30]
        save_state(st)
    except Exception:
        pass


def set_status(st, text, kind="idle", save=True):
    st["status"] = text
    st["status_kind"] = kind
    if save:
        save_state(st)


# ---------------------------------------------------------------- Alpaca / HTTP
def _headers(host_kind):
    k = os.environ.get("ALPACA_KEY") or os.environ.get("APCA_API_KEY_ID") or ""
    s = os.environ.get("ALPACA_SECRET") or os.environ.get("APCA_API_SECRET_KEY") or ""
    if not k or not s:
        try:
            import server
            k, s = server.keys()
        except Exception:
            k, s = "", ""
    h = {"User-Agent": "MyChartsDemo/1.0", "Accept": "application/json"}
    if k and s:
        h["APCA-API-KEY-ID"] = k
        h["APCA-API-SECRET-KEY"] = s
    return h


def alpaca_get(host, path, params):
    url = host + path + ("?" + urllib.parse.urlencode(params) if params else "")
    req = urllib.request.Request(url, headers=_headers("data" if host == DATA_HOST else "trading"))
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            return json.loads(r.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        body = e.read().decode("utf-8", "replace")[:300]
        raise DemoError("Alpaca %s %s: %s" % (e.code, path, body))
    except (urllib.error.URLError, OSError, ValueError) as e:
        raise DemoError("Alpaca: אין תקשורת (%s)" % e)


def api_symbol(sym):
    """Alpaca data uses dots for share classes (BRK.B); assets/quotes use BRK-B."""
    return sym.replace("-", ".")


def yahoo_symbol(sym):
    return sym.replace(".", "-")


def _raw_num(v):
    if isinstance(v, dict):
        v = v.get("raw")
    try:
        return float(v)
    except (TypeError, ValueError):
        return None


# ---------------------------------------------------------------- market calendar
FALLBACK_HOLIDAYS = {
    "2026-01-01", "2026-01-19", "2026-02-16", "2026-04-03", "2026-05-25", "2026-06-19", "2026-07-03",
    "2026-09-07", "2026-11-26", "2026-12-25",
    "2027-01-01", "2027-01-18", "2027-02-15", "2027-03-26", "2027-05-31", "2027-06-18", "2027-07-05",
    "2027-09-06", "2027-11-25", "2027-12-24",
    "2028-01-17", "2028-02-21", "2028-04-14", "2028-05-29", "2028-06-19", "2028-07-04", "2028-09-04",
    "2028-11-23", "2028-12-25",
}


def _fallback_calendar(start_d, end_d):
    out = {}
    d = date.fromisoformat(start_d)
    end = date.fromisoformat(end_d)
    while d <= end:
        if d.weekday() < 5 and d.isoformat() not in FALLBACK_HOLIDAYS:
            out[d.isoformat()] = {"open": 570, "close": 960}
        d += timedelta(days=1)
    return out


def get_calendar(start_d, end_d):
    key = (start_d, end_d)
    hit = _CAL.get(key)
    if hit and time.time() - hit[0] < 3600:
        return hit[1]
    cal = None
    try:
        rows = alpaca_get(MAIN_HOST, "/v2/calendar", {"start": start_d, "end": end_d})
        if isinstance(rows, list) and rows:
            cal = {}
            for r in rows:
                try:
                    oh, om = [int(x) for x in r.get("open", "09:30").split(":")]
                    ch, cm = [int(x) for x in r.get("close", "16:00").split(":")]
                    cal[r["date"]] = {"open": oh * 60 + om, "close": ch * 60 + cm}
                except Exception:
                    continue
    except Exception:
        cal = None
    if not cal:
        cal = _fallback_calendar(start_d, end_d)
    _CAL[key] = (time.time(), cal)
    return cal


def calendar_for(ny):
    d = ny.date()
    return get_calendar((d - timedelta(days=45)).isoformat(), (d + timedelta(days=20)).isoformat())


def trade_start_day(cal):
    for d in sorted(cal):
        if d >= START_DATE:
            return d
    return None


def latest_completed_day(cal, ny):
    today = ny.date().isoformat()
    m = now_minutes_ny(ny)
    best = None
    for d in sorted(cal):
        if d < today:
            best = d
        elif d == today and m >= cal[d]["close"] + DAY_FINAL_DELAY_MIN:
            best = d
    return best


def next_trading_day(cal, d):
    for k in sorted(cal):
        if k > d:
            return k
    return None


def prev_trading_day(cal, d):
    best = None
    for k in sorted(cal):
        if k < d:
            best = k
    return best


# ---------------------------------------------------------------- data fetching
def fetch_assets():
    rows = alpaca_get(MAIN_HOST, "/v2/assets", {"status": "active", "asset_class": "us_equity"})
    out = []
    for a in rows or []:
        sym = (a.get("symbol") or "").strip().upper()
        if not sym:
            continue
        if a.get("tradable") and a.get("exchange") in EX_SYMS and SYM_FILTER.match(sym):
            out.append({"symbol": sym, "name": (a.get("name") or "").strip()})
    return out


def _yi_quote_chunk(tickers):
    try:
        import server
        d = server.yahoo_get_json("https://query1.finance.yahoo.com/v7/finance/quote?symbols="
                                  + urllib.parse.quote(",".join(tickers)))
        return (d.get("quoteResponse") or {}).get("result") or []
    except Exception:
        return []


def fetch_yahoo_quotes(assets):
    """Threaded v7 quote batches for market cap + quote type."""
    by_ticker = {yahoo_symbol(a["symbol"]).upper(): a["symbol"] for a in assets}
    tickers = list(by_ticker.keys())
    chunks = [tickers[i:i + 150] for i in range(0, len(tickers), 150)]
    rows = []
    with ThreadPoolExecutor(max_workers=6) as ex:
        for res in ex.map(_yi_quote_chunk, chunks):
            rows.extend(res)
    out = {}
    for q in rows:
        t = (q.get("symbol") or "").upper()
        sym = by_ticker.get(t) or by_ticker.get(yahoo_symbol(t).upper())
        if sym:
            out[sym] = q
    return out


def _bars_chunk(chunk, start_iso, end_iso):
    todo = {api_symbol(s): s for s in chunk}   # alpaca ticker -> canonical
    out = {}
    while todo:
        keys = list(todo.keys())
        try:
            token = None
            got = {}
            while True:
                p = {"symbols": ",".join(keys), "timeframe": "1Day", "start": start_iso, "end": end_iso,
                     "adjustment": "split", "feed": os.environ.get("DEMO_FEED", "sip"), "limit": 10000}
                if token:
                    p["page_token"] = token
                d = alpaca_get(DATA_HOST, "/v2/stocks/bars", p)
                for tk, bs in (d.get("bars") or {}).items():
                    got.setdefault(tk, []).extend(bs or [])
                token = d.get("next_page_token")
                if not token:
                    break
            for tk, bs in got.items():
                sym = todo.get(tk) or todo.get(tk.replace(".", "-"))
                if not sym:
                    continue
                clean = []
                for b in bs:
                    try:
                        clean.append({"d": (b.get("t") or "")[:10], "o": float(b["o"]), "h": float(b["h"]),
                                      "l": float(b["l"]), "c": float(b["c"]), "v": float(b.get("v") or 0)})
                    except (KeyError, TypeError, ValueError):
                        continue
                clean = [x for x in clean if x["d"]]
                if clean:
                    out[sym] = clean
            return out
        except DemoError as e:
            m = re.search(r"invalid symbol:\s*([^\"}\s]+)", str(e))
            if m and m.group(1) in todo:
                todo.pop(m.group(1), None)
                continue
            raise


def fetch_bars_multi(symbols, start_date, end_date, include_end=False, workers=4):
    """Daily split-adjusted bars. end_date is exclusive unless include_end."""
    symbols = list(dict.fromkeys(symbols))
    if not symbols:
        return {}, []
    end_d = date.fromisoformat(end_date) + (timedelta(days=1) if include_end else timedelta(0))
    start_iso = start_date + "T00:00:00Z"
    end_dt = datetime(end_d.year, end_d.month, end_d.day, tzinfo=timezone.utc)
    # Free Alpaca: SIP data must be older than 15 minutes. Clamp the request window so the
    # final bar of a completed day is still included (its timestamp is 05:00 UTC).
    cap = now_utc() - timedelta(minutes=16)
    if end_dt > cap:
        end_dt = cap
    end_iso = end_dt.strftime("%Y-%m-%dT%H:%M:%SZ")
    chunks = [symbols[i:i + 100] for i in range(0, len(symbols), 100)]
    out, errs = {}, []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(_bars_chunk, ch, start_iso, end_iso): ch for ch in chunks}
        for f in futs:
            try:
                out.update(f.result())
            except Exception as e:
                errs.append({"symbols": futs[f][:5], "error": str(e)[:200]})
    return out, errs


def _parse_snap_ts(t):
    try:
        return datetime.strptime(str(t)[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc)
    except Exception:
        return None


def fetch_live_prices(syms, ny=None):
    """Latest regular-session prices during the session (Alpaca IEX snapshots, Yahoo fallback)."""
    syms = list(dict.fromkeys(s for s in syms if s))
    out = {}
    if not syms:
        return out
    ny = ny or to_ny(now_utc())
    today = ny.date().isoformat()
    try:
        for i in range(0, len(syms), 100):
            chunk = syms[i:i + 100]
            api_map = {api_symbol(s): s for s in chunk}
            d = alpaca_get(DATA_HOST, "/v2/stocks/snapshots",
                           {"symbols": ",".join(api_map.keys()), "feed": os.environ.get("DEMO_QUOTE_FEED", "iex")})
            for tk, sn in (d.get("snapshots") or d or {}).items():
                sym = api_map.get(tk) or api_map.get(tk.replace(".", "-"))
                if not sym or not isinstance(sn, dict):
                    continue
                price = None
                lt = sn.get("latestTrade") or {}
                t = _parse_snap_ts(lt.get("t"))
                if t and lt.get("p") and to_ny(t).date().isoformat() == today:
                    price = float(lt["p"])
                if price is None:
                    mb = sn.get("minuteBar") or {}
                    t = _parse_snap_ts(mb.get("t"))
                    if t and mb.get("c") and to_ny(t).date().isoformat() == today:
                        price = float(mb["c"])
                if price is None:
                    db = sn.get("dailyBar") or {}
                    t = _parse_snap_ts(db.get("t"))
                    if t and db.get("c") and to_ny(t).date().isoformat() == today:
                        price = float(db["c"])
                if price:
                    out[sym] = price
    except Exception:
        out = {}
    missing = [s for s in syms if s not in out]
    if missing:
        try:
            import server
            q = server.get_quotes(missing)
            for s, v in (q or {}).items():
                if v and v.get("last"):
                    out[s] = float(v["last"])
        except Exception:
            pass
    return out


# ---------------------------------------------------------------- earnings (Yahoo calendarEvents)
def _earnings_one(sym):
    try:
        import server
        url = ("https://query1.finance.yahoo.com/v10/finance/quoteSummary/%s?modules=calendarEvents"
               % urllib.parse.quote(yahoo_symbol(sym)))
        d = server.yahoo_get_json(url)
        res = ((d.get("quoteSummary") or {}).get("result") or [None])[0]
        if not res:
            return None
        cal = res.get("calendarEvents") or {}
        e = cal.get("earnings") or {}
        items = e.get("earningsDate") or []
        if not items:
            return None
        it = items[0]
        raw = _raw_num(it)
        if raw is None:
            return None
        dt = datetime.fromtimestamp(raw, timezone.utc)
        nydt = to_ny(dt)
        fmt = it.get("fmt") if isinstance(it, dict) else None
        dstr = fmt or nydt.strftime("%Y-%m-%d")
        mins = nydt.hour * 60 + nydt.minute
        if int(raw) % 86400 == 0:
            timing = "unknown"
        elif mins < 12 * 60:
            timing = "pre"
        else:
            timing = "post"
        return {"date": dstr, "timing": timing, "est": bool(e.get("isEarningsDateEstimate")), "raw": raw}
    except Exception:
        return None


def fetch_earnings_many(syms, cache=None, today=None):
    """Return {sym: {date, timing, est, fetched}}. Cache per day in cache['earn']."""
    today = today or to_ny(now_utc()).date().isoformat()
    out = {}
    todo = []
    for s in dict.fromkeys(syms):
        hit = _EARN_CACHE.get((s, today))
        if hit is None and cache is not None:
            ce = (cache.get("earn") or {}).get(s)
            if ce and ce.get("fetched") == today:
                hit = ce.get("info")
                _EARN_CACHE[(s, today)] = hit
        if (s, today) in _EARN_CACHE:
            out[s] = _EARN_CACHE[(s, today)]
        else:
            todo.append(s)
    if todo:
        with ThreadPoolExecutor(max_workers=6) as ex:
            res = list(ex.map(_earnings_one, todo))
        for s, r in zip(todo, res):
            _EARN_CACHE[(s, today)] = r
            out[s] = r
            if cache is not None:
                cache.setdefault("earn", {})[s] = {"fetched": today, "info": r}
    return out


# ---------------------------------------------------------------- indicators
def sma_list(closes, n=SMA_N):
    out = [None] * len(closes)
    if len(closes) < n:
        return out
    s = sum(closes[:n])
    out[n - 1] = s / n
    for i in range(n, len(closes)):
        s += closes[i] - closes[i - n]
        out[i] = s / n
    return out


def atr14_from_bars(bars):
    if not bars or len(bars) < 2:
        return None
    tr = []
    prev_c = None
    for b in bars:
        if prev_c is None:
            tr.append(b["h"] - b["l"])
        else:
            tr.append(max(b["h"] - b["l"], abs(b["h"] - prev_c), abs(b["l"] - prev_c)))
        prev_c = b["c"]
    # Wilder RMA(14)
    n = ATR_N
    if len(tr) < n:
        return sum(tr) / len(tr) if tr else None
    v = sum(tr[:n]) / n
    for x in tr[n:]:
        v = (v * (n - 1) + x) / n
    return v


def closes_before(h, day):
    """Return (dates, closes) strictly before day."""
    if not h:
        return [], []
    ds = h.get("d") or []
    cs = h.get("c") or []
    i = bisect.bisect_left(ds, day)
    return ds[:i], cs[:i]


def sma_for(cache, sym, day):
    h = (cache.get("hist") or {}).get(sym)
    if not h:
        return None
    _, c = closes_before(h, day)
    if len(c) < SMA_N:
        return None
    return sum(c[-SMA_N:]) / SMA_N


def is_annoying(c, n=ANNOY_DAYS, band=ANNOY_BAND):
    """Last n closes all within band (+/-1%) of their own SMA150."""
    if len(c) < SMA_N - 1 + n:
        return False
    for j in range(-n, 0):
        end = len(c) + j + 1
        s = sum(c[end - SMA_N:end]) / SMA_N
        if s <= 0 or abs(c[len(c) + j] / s - 1) > band:
            return False
    return True


def max_premium_3y(bars, asof_day):
    """Max % above SMA150 over the trailing 3 years (bars strictly before asof_day)."""
    ds = [b["d"] for b in bars if b["d"] < asof_day]
    cs = [b["c"] for b in bars if b["d"] < asof_day]
    if len(cs) < SMA_N + 20:
        return None
    sm = sma_list(cs)
    cutoff = (date.fromisoformat(asof_day) - timedelta(days=RESIST_YEARS_DAYS)).isoformat()
    best = None
    for i in range(SMA_N - 1, len(cs)):
        if ds[i] < cutoff or sm[i] is None or sm[i] <= 0:
            continue
        p = (cs[i] / sm[i] - 1) * 100
        if best is None or p > best:
            best = p
    return best


# ---------------------------------------------------------------- VOO signals (Market Sentiment rules)
def fetch_fg_live():
    """CNN Fear & Greed current score (same source as the Market Sentiment app). None on error."""
    now = time.time()
    day = to_ny(now_utc()).date().isoformat()
    if _FG_LIVE["day"] == day and now - _FG_LIVE["t"] < _SIG_TTL:
        return _FG_LIVE["v"]
    v = None
    try:
        import requests
        r = requests.get(FG_URL + "/" + day, headers=FG_HEADERS, timeout=10)
        r.raise_for_status()
        score = (r.json().get("fear_and_greed") or {}).get("score")
        if score is not None:
            v = round(float(score), 2)
    except Exception:
        v = None
    _FG_LIVE.update(t=now, v=v, day=day)
    return v


def fetch_vix_live():
    """VIX live level (Yahoo ^VIX via server.get_quotes). None on error."""
    now = time.time()
    if now - _VIX_LIVE["t"] < _SIG_TTL:
        return _VIX_LIVE["v"]
    v = None
    try:
        import server
        q = server.get_quotes(["VIX"]) or {}
        x = (q.get("VIX") or {}).get("last")
        if x is not None:
            v = round(float(x), 2)
    except Exception:
        v = None
    _VIX_LIVE.update(t=now, v=v)
    return v


def vix_daily_closes(force=False):
    """{date: VIX daily close} for the last ~3 months (Yahoo ^VIX daily bars)."""
    now = time.time()
    if not force:
        age = now - _VIX_DAILY["t"]
        if _VIX_DAILY["m"] and age < 600:
            return _VIX_DAILY["m"]
        if not _VIX_DAILY["m"] and age < 30:      # do not repeat a failed request on every tick
            return _VIX_DAILY["m"]
    m = {}
    try:
        import server
        res = server.yahoo_fetch_chart("^VIX", "1d", "3mo")
        q = ((res.get("indicators") or {}).get("quote") or [{}])[0]
        for ts, c in zip(res.get("timestamp") or [], q.get("close") or []):
            if c is None:
                continue
            d = to_ny(datetime.fromtimestamp(ts, timezone.utc)).date().isoformat()
            m[d] = round(float(c), 2)
    except Exception:
        m = {}
    _VIX_DAILY["t"] = now
    if m:                       # keep the last good map when the request fails
        _VIX_DAILY["m"] = m
    return _VIX_DAILY["m"]


def _sp500_tickers():
    try:
        import server
        return list(server.sp500_list(allow_network=True) or [])
    except Exception:
        return []


def compute_s5fi(cache, day, live=None):
    """S5FI = % of S&P 500 stocks whose last close is above their 50-day SMA.
    live: {sym: live price} to use as today's close (session); None = use daily closes up to 'day'.
    Returns (pct, valid_count); pct is None when fewer than S5FI_MIN_VALID stocks are valid."""
    tickers = _sp500_tickers()
    if len(tickers) < S5FI_MIN_VALID:
        return None, 0
    hist = cache.get("hist") or {}
    valid = above = 0
    n = S5FI_SMA_N
    for sym in tickers:
        h = hist.get(sym)
        if not h:
            continue
        ds, cs = h.get("d") or [], h.get("c") or []
        if live is not None:
            px = live.get(sym)
            i = bisect.bisect_left(ds, day)
            if not px or i < n - 1:
                continue
            # skip a stock with a stale series or a bad live price instead of mixing it into the index
            if (date.fromisoformat(day) - date.fromisoformat(ds[i - 1])).days > 7:
                continue
            if not 0.5 * cs[i - 1] < px < 1.5 * cs[i - 1]:
                continue
            series = cs[i - (n - 1):i] + [float(px)]
        else:
            i = bisect.bisect_right(ds, day) - 1
            if i < n - 1 or ds[i] != day:
                continue
            series = cs[i - n + 1:i + 1]
        if len(series) < n:
            continue
        sma = sum(series) / float(n)
        if sma <= 0:
            continue
        valid += 1
        if series[-1] > sma:
            above += 1
    if valid < S5FI_MIN_VALID:
        return None, valid
    return round(above * 100.0 / valid, 2), valid


def s5fi_live(cache, day):
    """Live S5FI, refreshed at most every S5FI_REFRESH_SEC (like the shared app)."""
    now = time.time()
    if _S5FI_LIVE["day"] == day and now - _S5FI_LIVE["t"] < S5FI_REFRESH_SEC:
        return _S5FI_LIVE["pct"], _S5FI_LIVE["valid"]
    pct, valid = None, 0
    tickers = _sp500_tickers()
    if tickers:
        prices = fetch_live_prices(tickers, to_ny(now_utc()))
        pct, valid = compute_s5fi(cache, day, live=prices)
    # retry sooner after a failed calculation
    _S5FI_LIVE.update(day=day, t=now if pct is not None else now - S5FI_REFRESH_SEC + 30,
                      pct=pct, valid=valid)
    return pct, valid


def _red_streak(closes):
    """Consecutive red daily candles (close < previous close) ending at the last close."""
    if len(closes) < 2 or closes[-1] >= closes[-2]:
        return 0
    n = 0
    i = len(closes) - 1
    while i >= 1 and closes[i] < closes[i - 1]:
        n += 1
        i -= 1
    return n


def spy_red_streak_live(cache, day, live_price):
    """SPY red streak including today's live price as today's forming candle."""
    if not live_price or live_price <= 0:
        return None
    h = cache.get("spy") or {}
    ds, cs = h.get("d") or [], h.get("c") or []
    i = bisect.bisect_left(ds, day)
    if i < 1:
        return None
    return _red_streak(list(cs[:i]) + [float(live_price)])


def spy_red_streak_daily(cache, day):
    """SPY red streak at the close of 'day' from daily bars."""
    h = cache.get("spy") or {}
    ds, cs = h.get("d") or [], h.get("c") or []
    try:
        i = ds.index(day)
    except ValueError:
        return None
    if i < 1:
        return None
    return _red_streak(list(cs[:i + 1]))


def build_voo_signals(fg, vix, spy_streak, s5fi):
    """Green signals (any one is enough to buy VOO once per day). None values are not green."""
    green = []
    if fg is not None and fg <= FG_GREEN_MAX:
        green.append({"code": "F&G", "desc": "F&G %.2f ≤ %d" % (fg, FG_GREEN_MAX)})
    if vix is not None and vix >= VIX_GREEN_MIN:
        green.append({"code": "VIX", "desc": "VIX %.2f ≥ %d" % (vix, VIX_GREEN_MIN)})
    if spy_streak is not None and spy_streak >= SPY_GREEN_MIN:
        green.append({"code": "SPY", "desc": "SPY %d נרות אדומים ברצף (≥ %d)" % (spy_streak, SPY_GREEN_MIN)})
    if s5fi is not None and s5fi < S5FI_GREEN_MAX:
        green.append({"code": "S5FI", "desc": "S5FI %.2f%% < %d%%" % (s5fi, S5FI_GREEN_MAX)})
    vals = {
        "fg": round(fg, 2) if fg is not None else None,
        "vix": round(vix, 2) if vix is not None else None,
        "spy_streak": int(spy_streak) if spy_streak is not None else None,
        "s5fi": round(s5fi, 2) if s5fi is not None else None,
    }
    return {"values": vals, "green": green}


def _voo_checked(st, day):
    return day in (st["voo"].get("checked") or [])


def _voo_mark_checked(st, day):
    ck = st["voo"].setdefault("checked", [])
    if day not in ck:
        ck.append(day)
    del ck[:-60]


def _voo_record(st, day, when, mode, sig, fg_skipped=False):
    """Save the signal snapshot for the dashboard; return the green-signal description."""
    st["voo"]["signals"] = {"date": day, "time": when, "mode": mode, "values": sig["values"],
                            "green": sig["green"], "s5fi_valid": sig.get("s5fi_valid", 0)}
    if fg_skipped:
        st["voo"]["signals"]["fg_skipped"] = True
    return "; ".join(g["desc"] for g in sig["green"])


def _voo_buy(st, price, day, when, src, desc, label):
    if not price:
        event(st, "%s: אות ירוק ל-VOO אבל אין מחיר — הקנייה לא בוצעה." % label)
        return
    if buy_voo(st, price, day, when, src, desc):
        event(st, "%s: VOO קניית מניה אחת במחיר $%.2f — %s." % (label, price, desc))


def voo_live_check(st, cache, day, prices):
    """Check the four VOO signals live, inside the last 10 minutes before the close.
    No green: the snapshot is saved and the check repeats on the next tick (and at the close)."""
    if _voo_checked(st, day):
        return
    s5fi, valid = s5fi_live(cache, day)
    sig = build_voo_signals(fetch_fg_live(), fetch_vix_live(),
                            spy_red_streak_live(cache, day, prices.get("SPY")), s5fi)
    sig["s5fi_valid"] = valid
    desc = _voo_record(st, day, ny_stamp(), "live", sig)
    if not sig["green"] or not prices.get("VOO"):
        return
    _voo_mark_checked(st, day)
    _voo_buy(st, prices["VOO"], day, ny_stamp(), "live", desc, "זמן אמת")


def voo_daily_eval(cache, day, today=None):
    """VOO signals from closing data. F&G is available only for the current day after the close;
    older missed days are judged by VIX close, SPY red streak and S5FI close."""
    is_today = bool(today and day == today)
    fg = fetch_fg_live() if is_today else None
    vixm = vix_daily_closes()
    if is_today and day not in vixm:          # today's VIX close may be missing from a cached map
        vixm = vix_daily_closes(force=True)
    s5fi, valid = compute_s5fi(cache, day, live=None)
    sig = build_voo_signals(fg, vixm.get(day), spy_red_streak_daily(cache, day), s5fi)
    sig["s5fi_valid"] = valid
    sig["fg_skipped"] = not is_today
    return sig


def _voo_apply_daily(st, cache, day, today, when, src, label):
    """Close-based VOO decision, max once per day (safety net and catch-up)."""
    if _voo_checked(st, day):
        return
    sig = voo_daily_eval(cache, day, today)
    desc = _voo_record(st, day, when, "daily", sig, fg_skipped=sig.get("fg_skipped", False))
    _voo_mark_checked(st, day)
    if not sig["green"]:
        return
    vh = cache.get("voo") or {}
    try:
        price = vh["c"][vh["d"].index(day)]
    except (KeyError, ValueError):
        price = None
    _voo_buy(st, price, day, when, src, desc, label)


# ---------------------------------------------------------------- universe cache
def refresh_cache(cache, comp, today, keep_syms=None):
    """Refresh universe (market cap, names, listing age) and daily closes through comp.
    keep_syms: symbols still held; they stay in the cache even if they leave the 2B list."""
    assets = fetch_assets()
    quotes = fetch_yahoo_quotes(assets)
    eligible = []
    for a in assets:
        sym = a["symbol"]
        q = quotes.get(sym) or {}
        if (q.get("quoteType") or "").upper() != "EQUITY":
            continue
        mc = _raw_num(q.get("marketCap")) or 0.0
        if mc < MIN_MCAP:
            continue
        name = q.get("shortName") or q.get("longName") or a["name"] or sym
        if NAME_EXCLUDE.search(" ".join([q.get("shortName") or "", q.get("longName") or ""])):
            continue
        eligible.append({"symbol": sym, "name": name, "mcap": mc})
    old_hist = cache.get("hist") or {}
    old_info = {x["symbol"]: x for x in (cache.get("symbols") or [])}
    elig_syms = {x["symbol"] for x in eligible}
    for s in (keep_syms or []):
        if s not in elig_syms and s in old_info:
            eligible.append(old_info[s])
            elig_syms.add(s)
    syms = [x["symbol"] for x in eligible]
    # bars: new symbols get HIST_DAYS_NEW; existing get recent days
    new_syms = [s for s in syms if s not in old_hist or not (old_hist.get(s) or {}).get("d")]
    start_new = (date.fromisoformat(comp) - timedelta(days=HIST_DAYS_NEW)).isoformat()
    start_inc = (date.fromisoformat(comp) - timedelta(days=12)).isoformat()
    if len(eligible) < 400:
        raise DemoError("רשימת המניות מ-Yahoo חלקית (%d מניות); ננסה שוב אוטומטית" % len(eligible))
    bars_new, err_new = fetch_bars_multi(new_syms, start_new, comp, include_end=True)
    bars_inc, err_inc = fetch_bars_multi([s for s in syms if s not in new_syms], start_inc, comp, include_end=True)
    if err_new or err_inc:
        raise DemoError("טעינת מחירי מניות נכשלה בחלק מהקבוצות (%d); ננסה שוב אוטומטית" % (len(err_new) + len(err_inc)))
    hist = {}
    symbols = []
    for item in eligible:
        sym = item["symbol"]
        old = old_hist.get(sym) or {}
        old_d, old_c = old.get("d") or [], old.get("c") or []
        old_map = dict(zip(old_d, old_c))
        listed = old_info.get(sym, {}).get("listed")
        if sym in bars_new:
            bs = bars_new[sym]
            d = [b["d"] for b in bs]
            c = [b["c"] for b in bs]
            # listing date: first bar; if data starts at window start, it is "old"
            if not listed:
                listed = "old" if (d and d[0] <= (date.fromisoformat(start_new) + timedelta(days=10)).isoformat()) else d[0]
            if listed is None:
                listed = "old"
        elif old_d:
            d, c = list(old_d), list(old_c)
            bs = bars_inc.get(sym) or []
            # detect split-adjusted mismatch on overlap
            ratios = []
            for b in bs:
                if b["d"] in old_map and old_map[b["d"]] > 0:
                    ratios.append(b["c"] / old_map[b["d"]])
            if len(ratios) >= 3:
                ratios.sort()
                med = ratios[len(ratios) // 2]
                if med < 0.97 or med > 1.03:
                    # split or adjustment: refetch full history for this symbol (fail the whole refresh on error; no mixed data)
                    full, _ferr = fetch_bars_multi([sym], start_new, comp, include_end=True)
                    if not full.get(sym):
                        raise DemoError("טעינת היסטוריה לאחר פיצול נכשלה (%s); ננסה שוב אוטומטית" % sym)
                    bs = full[sym]
                    d = [b["d"] for b in bs]
                    c = [b["c"] for b in bs]
                    listed = "old" if (d and d[0] <= (date.fromisoformat(start_new) + timedelta(days=10)).isoformat()) else d[0]
                    old_map = {}
            m = dict(zip(d, c))
            for b in bs:
                m[b["d"]] = b["c"]
            merged_d = sorted(m.keys())
            if len(merged_d) > HIST_TRIM_BARS:
                merged_d = merged_d[-HIST_TRIM_BARS:]
            d = merged_d
            c = [m[x] for x in merged_d]
        else:
            # no bars at all
            if sym in old_info and listed:
                pass
            continue
        if d and len(d) >= 1:
            hist[sym] = {"d": d, "c": c}
            symbols.append({**item, "listed": listed or "old"})
    # VOO and SPY histories (VOO for the buy price, SPY for the red-candle signal)
    for key, ticker in (("voo", "VOO"), ("spy", "SPY")):
        old = cache.get(key) or {}
        m = dict(zip(old.get("d") or [], old.get("c") or []))
        bs, _ = fetch_bars_multi([ticker], start_inc if m else start_new, comp, include_end=True)
        for b in bs.get(ticker) or []:
            m[b["d"]] = b["c"]
        ds = sorted(m.keys())[-HIST_TRIM_BARS:]
        cache[key] = {"d": ds, "c": [m[x] for x in ds]}
    cache["hist"] = hist
    cache["symbols"] = symbols
    cache["updated_for"] = comp
    cache["universe_date"] = today
    cache["res"] = {s: v for s, v in (cache.get("res") or {}).items() if s in hist}
    cache["earn"] = {s: v for s, v in (cache.get("earn") or {}).items() if s in hist}
    save_cache(cache)
    _CACHE_READY["day"] = comp
    return {"symbols": len(symbols), "errors": len(err_new) + len(err_inc)}


def cache_needs_refresh(cache, comp):
    if not cache.get("symbols") or not cache.get("hist") or not cache.get("voo") or not cache.get("spy"):
        return True
    if cache.get("updated_for") != comp:
        return True
    if cache.get("universe_date") != to_ny(now_utc()).date().isoformat():
        return True
    return False


# ---------------------------------------------------------------- trading helpers
def commission_for(qty, amount):
    """0.01 USD per share (fractional too), min 1.50, max 1.8% of trade value."""
    qty = float(qty or 0)
    amount = float(amount or 0)
    per_share = 0.01 * qty
    cap = 0.018 * amount
    fee = max(1.5, min(per_share, cap))
    return round(fee, 2)


def add_journal(st, kind, sym, qty, price, amount, reason, src, cash_after, extra=None, when=None):
    entry = {"id": st.get("next_id", 1), "ts": ziso(), "when": when or ny_stamp(), "kind": kind, "symbol": sym,
             "qty": round(qty, 6), "price": round(price, 4), "amount": round(amount, 2), "reason": reason,
             "src": src, "cash_after": round(cash_after, 2), "fee": 0.0, "vat": 0.0}
    if extra:
        entry.update(extra)
    st["next_id"] = st.get("next_id", 1) + 1
    st.setdefault("journal", []).append(entry)
    return entry


def _mark_sold(st, day, sym):
    st.setdefault("sold_today", {"date": day, "syms": []})
    if st["sold_today"].get("date") != day:
        st["sold_today"] = {"date": day, "syms": []}
    if sym not in st["sold_today"]["syms"]:
        st["sold_today"]["syms"].append(sym)


def _sold_today(st, day, sym):
    return st.get("sold_today", {}).get("date") == day and sym in (st.get("sold_today", {}).get("syms") or [])


def _size_buy(price, cash):
    """Shares (fractional), trade value and commission for a new position, including commission in cash."""
    budget = min(SLOT, cash)
    if price <= 0 or budget <= 0:
        return 0.0, 0.0, 0.0
    qty = budget / price
    for _ in range(8):
        qty = floor(qty * 1e6) / 1e6
        amount = round(qty * price, 2)
        fee = commission_for(qty, amount)
        if amount + fee <= cash + 1e-9:
            return qty, amount, fee
        qty = max(0.0, (cash - fee) / price)
    return 0.0, 0.0, 0.0


def open_position(st, sym, price, day, when, src, sma, atr_entry, target_pct, max_prem, earn, reason):
    cash = st["main"]["cash"]
    if price <= 0 or cash < 1:
        return None
    qty, amount, fee = _size_buy(price, cash)
    if qty <= 0 or amount <= 0:
        return None
    st["main"]["cash"] = round(cash - amount - fee, 2)
    pos = {"id": st.get("next_id", 1), "symbol": sym, "qty": qty, "entry_price": round(price, 4),
           "entry_when": when, "entry_date": day, "cost": amount, "buy_fee": fee, "sma_entry": round(sma, 4),
           "atr_entry": round(atr_entry, 4) if atr_entry else None, "target_pct": round(target_pct, 3),
           "max_prem": round(max_prem, 3) if max_prem is not None else None, "atr_active": False,
           "peak": round(price, 4), "earn_date": (earn or {}).get("date"),
           "earn_timing": (earn or {}).get("timing"), "stop_now": round(sma * (1 - STOP_BELOW_SMA), 4),
           "target_now": round(sma * (1 + target_pct / 100.0), 4), "reason": reason, "src": src}
    add_journal(st, "buy", sym, qty, price, amount, reason, src, st["main"]["cash"],
                {"entry_price": pos["entry_price"], "fee": fee}, when=when)
    st["positions"].append(pos)
    return pos


def close_position(st, pos, price, day, when, src, reason):
    qty = pos["qty"]
    price = round(price, 4)
    proceeds = round(qty * price, 2)
    sell_fee = commission_for(qty, proceeds)
    buy_fee = float(pos.get("buy_fee") or 0.0)
    gross = round(proceeds - pos["cost"], 2)
    vat = round(gross * 0.25, 2) if gross > 0 else 0.0
    net_proceeds = round(proceeds - sell_fee - vat, 2)
    pnl = round(gross - buy_fee - sell_fee - vat, 2)
    basis = pos["cost"] + buy_fee
    pnl_pct = round(pnl / basis * 100, 2) if basis else 0.0
    st["main"]["cash"] = round(st["main"]["cash"] + net_proceeds, 2)
    st["positions"] = [p for p in st["positions"] if p.get("id") != pos.get("id")]
    add_journal(st, "sell", pos["symbol"], qty, price, proceeds, reason, src, st["main"]["cash"],
                {"pnl": pnl, "pnl_pct": pnl_pct, "gross_pnl": gross, "fee": sell_fee, "vat": vat,
                 "buy_fee": buy_fee, "entry_price": pos["entry_price"],
                 "entry_when": pos.get("entry_when"), "entry_date": pos.get("entry_date")}, when=when)
    _mark_sold(st, day, pos["symbol"])
    return pnl


def buy_voo(st, price, day, when, src, desc):
    price = round(price, 4)
    if price <= 0:
        return False
    fee = commission_for(1, price)
    total = round(price + fee, 2)
    if st["voo"]["cash"] + 1e-9 < total:
        event(st, "אין מספיק מזומן בקופת VOO לקניית מניה ועמלה (%s)." % desc)
        return False
    st["voo"]["cash"] = round(st["voo"]["cash"] - total, 2)
    st["voo"]["shares"] = int(st["voo"].get("shares") or 0) + 1
    st["voo"]["cost"] = round(float(st["voo"].get("cost") or 0) + total, 2)
    add_journal(st, "voo_buy", "VOO", 1, price, price,
                "VOO: כלל האפליקציה — %s" % desc, src, st["voo"]["cash"],
                {"fee": fee}, when=when)
    return True


# ---------------------------------------------------------------- live plan
def _candidate_prefilter(st, cache, day):
    held = {p["symbol"] for p in st.get("positions", [])}
    today_d = date.fromisoformat(day)
    out = []
    for item in cache.get("symbols") or []:
        sym = item["symbol"]
        if sym in held:
            continue
        listed = item.get("listed") or "old"
        if listed != "old":
            try:
                if (today_d - date.fromisoformat(listed)).days < MIN_LISTED_DAYS:
                    continue
            except ValueError:
                continue
        h = (cache.get("hist") or {}).get(sym)
        if not h:
            continue
        _, c = closes_before(h, day)
        if len(c) < SMA_N + SMA_UP_LOOKBACK + 1:
            continue
        sma_now = sum(c[-SMA_N:]) / SMA_N
        sma_prev = sum(c[-SMA_N - SMA_UP_LOOKBACK:-SMA_UP_LOOKBACK]) / SMA_N
        if not (sma_now > sma_prev):
            continue
        prev = c[-1]
        if not (prev < sma_now and prev >= sma_now * (1 - CANDIDATE_MAX_BELOW)):
            continue
        if is_annoying(c):
            continue
        out.append({"symbol": sym, "name": item.get("name", ""), "sma": round(sma_now, 4),
                    "prev_close": round(prev, 4), "dist": sma_now - prev})
    return out


def _earnings_block_ok(e, day):
    if not e or not e.get("date"):
        return False, "תאריך דיווח לא ידוע"
    try:
        ed = date.fromisoformat(e["date"])
    except ValueError:
        return False, "תאריך דיווח לא תקין"
    dd = date.fromisoformat(day)
    if ed < dd:
        return False, "אין תאריך דיווח עתידי"
    if (ed - dd).days <= EARNINGS_BLOCK_DAYS:
        return False, "דיווח תוצאות בעוד %d ימים" % (ed - dd).days
    return True, ""


def build_live_plan(st, cache, day):
    prelim = _candidate_prefilter(st, cache, day)
    if not prelim:
        return []
    syms = [p["symbol"] for p in prelim]
    earn = fetch_earnings_many(syms, cache, day)
    cache_dirty = True
    keep = []
    for p in prelim:
        e = earn.get(p["symbol"])
        ok, _why = _earnings_block_ok(e, day)
        if not ok:
            continue
        p["earn"] = e
        keep.append(p)
    if not keep:
        if cache_dirty:
            save_cache(cache)
        return []
    start = (date.fromisoformat(day) - timedelta(days=RESIST_YEARS_DAYS + 420)).isoformat()
    bars, _errs = fetch_bars_multi([p["symbol"] for p in keep], start, day, include_end=False)
    plan = []
    for p in keep:
        sym = p["symbol"]
        bs = [b for b in (bars.get(sym) or []) if b["d"] < day]
        if len(bs) < SMA_N + 10:
            continue
        atr = atr14_from_bars(bs[-40:])
        if not atr or atr <= 0:
            continue
        mp = max_premium_3y(bs, day)
        if mp is None:
            continue
        target_pct = max(MIN_TARGET_PCT, mp - RESIST_GIVEBACK)
        plan.append({**p, "atr": round(atr, 4), "max_prem": round(mp, 3),
                     "target_pct": round(target_pct, 3), "bought": False})
    plan.sort(key=lambda x: (x["dist"], x["symbol"]))
    if cache_dirty:
        save_cache(cache)
    return plan


def refresh_position_earnings(st, cache, day):
    syms = [p["symbol"] for p in st.get("positions", [])]
    if not syms:
        return
    earn = fetch_earnings_many(syms, cache, day)
    for p in st.get("positions", []):
        e = earn.get(p["symbol"])
        if e and e.get("date"):
            # keep the known report if it is still upcoming; otherwise take the new one
            cur = p.get("earn_date")
            if not cur or cur < day or (e.get("date") and e["date"] >= day):
                p["earn_date"] = e.get("date")
                p["earn_timing"] = e.get("timing")
        # no upcoming date: mark unknown but do not erase a date that is still today
        elif not p.get("earn_date") or p["earn_date"] < day:
            p["earn_date"] = None
            p["earn_timing"] = None


def _earnings_sell_reason(pos, day, nxt):
    ed = pos.get("earn_date")
    if not ed:
        return None
    timing = pos.get("earn_timing")
    if timing == "post" and ed == day:
        return "מכירה לפני דיווח תוצאות (אחרי המסחר היום)"
    if timing in ("pre", "unknown") and nxt and ed == nxt:
        return "מכירה לפני דיווח תוצאות (לפני המסחר ב-%s)" % ed
    if timing == "pre" and ed == day:
        return "מכירה ביום הדיווח (לפני המסחר, פוספס היום הקודם)"
    if timing == "unknown" and ed == day:
        return "מכירה ביום דיווח תוצאות (שעה לא ידועה)"
    return None


# ---------------------------------------------------------------- live tick
def _prices_for(st, prices, symbols):
    return {s: prices.get(s) for s in symbols if prices.get(s)}


def live_tick(st, cache, cal, ny, day, open_m, close_m, tstart):
    m = now_minutes_ny(ny)
    # start of day: plan + position earnings refresh
    if st.get("live_date") != day:
        st["live_date"] = day
        st["done_days"][day] = "live"
        st["sold_today"] = {"date": day, "syms": []}
        try:
            refresh_position_earnings(st, cache, day)
        except Exception as e:
            event(st, "עדכון תאריכי דיווח נכשל: %s" % e)
        if st.get("plan_date") != day or st.get("plan_built") in (None, "error"):
            st["plan_date"] = day
            st["plan"] = []
            st["plan_built"] = None
            set_status(st, "השוק פתוח — בונה רשימת מועמדות להיום...", "open")
            try:
                st["plan"] = build_live_plan(st, cache, day)
                st["plan_built"] = ziso()
                event(st, "תוכנית יומית: %d מניות מועמדות לקנייה." % len(st["plan"]))
            except Exception as e:
                st["plan"] = []
                st["plan_built"] = "error"
                event(st, "בניית התוכנית נכשלה: %s" % e)
        save_state(st)
    elif st.get("plan_date") != day or st.get("plan_built") in (None, "error"):
        st["plan_date"] = day
        try:
            st["plan"] = build_live_plan(st, cache, day)
            st["plan_built"] = ziso()
            event(st, "תוכנית יומית: %d מניות מועמדות לקנייה." % len(st["plan"]))
        except Exception as e:
            st["plan"] = []
            st["plan_built"] = "error"
            event(st, "בניית התוכנית נכשלה: %s" % e)

    # symbols to price
    need = ["VOO"] + [p["symbol"] for p in st["positions"]] + [p["symbol"] for p in st["plan"] if not p.get("bought")]
    if m >= close_m - VOO_OFFSET_MIN and not _voo_checked(st, day):
        need.append("SPY")
    prices = fetch_live_prices(need, ny)
    for s, p in prices.items():
        st.setdefault("marks", {})[s] = round(p, 4)

    nxt = next_trading_day(cal, day)
    # ---- sells
    for pos in list(st["positions"]):
        sym = pos["symbol"]
        price = prices.get(sym)
        if not price or price <= 0:
            continue
        sma = sma_for(cache, sym, day)
        if sma:
            pos["stop_now"] = round(sma * (1 - STOP_BELOW_SMA), 4)
            pos["target_now"] = round(sma * (1 + pos.get("target_pct", 0) / 100.0), 4)
        pos["peak"] = round(max(float(pos.get("peak") or pos["entry_price"]), price), 4)
        if not pos.get("atr_active") and price >= pos["entry_price"] * (1 + ATR_ACTIVATE_GAIN):
            if pos.get("atr_entry"):
                pos["atr_active"] = True
                event(st, "%s עלתה מעל 5%% מהכניסה — הסטופ עבר ל-1.5×ATR מתחת למחיר הקנייה." % sym)
        if pos.get("atr_active") and pos.get("atr_entry"):
            stop = pos["entry_price"] - ATR_MULT * pos["atr_entry"]
        else:
            stop = pos.get("stop_now")
        reason = None
        if stop and price <= stop:
            reason = ("סטופ לוס: 1.5×ATR מתחת למחיר הקנייה ($%.2f)" % stop) if pos.get("atr_active") else \
                     ("סטופ לוס: 0.5%% מתחת לממוצע 150 ($%.2f)" % stop)
        elif pos.get("target_now") and price >= pos["target_now"]:
            reason = "מימוש רווח: %.2f%% מעל ממוצע 150 (שיא 3 שנים %.2f%%)" % (
                price / sma * 100 - 100 if sma else pos.get("target_pct", 0), pos.get("max_prem") or 0)
        elif m >= close_m - VOO_OFFSET_MIN and not pos.get("earn_check_date") == day:
            er = _earnings_sell_reason(pos, day, nxt)
            if er:
                reason = er
            pos["earn_check_date"] = day
        if reason:
            close_position(st, pos, price, day, ny_stamp(), "live", reason)
            event(st, "מכירה: %s במחיר $%.2f — %s" % (sym, price, reason))

    # ---- buys
    for item in st.get("plan") or []:
        if item.get("bought"):
            continue
        if len(st["positions"]) >= MAX_POSITIONS:
            break
        sym = item["symbol"]
        if any(p["symbol"] == sym for p in st["positions"]) or _sold_today(st, day, sym):
            item["bought"] = True
            continue
        price = prices.get(sym)
        sma = item.get("sma")
        if not price or not sma:
            continue
        if price < sma or price > sma * (1 + ENTRY_MAX_PREMIUM) + 1e-9:
            continue
        prem = (price / sma - 1) * 100
        reason = "חצה את ממוצע 150 (%.2f%% מעל; הממוצע עולה מול לפני 5 ימי מסחר)" % prem
        pos = open_position(st, sym, price, day, ny_stamp(), "live", sma, item.get("atr"),
                            item.get("target_pct", MIN_TARGET_PCT), item.get("max_prem"), item.get("earn"), reason)
        if pos:
            item["bought"] = True
            event(st, "קנייה: %s במחיר $%.2f (%.2f%% מעל ממוצע 150)." % (sym, price, prem))

    # ---- VOO rule from the shared Market Sentiment app (last 10 minutes before the close)
    if m >= close_m - VOO_OFFSET_MIN and not _voo_checked(st, day):
        voo_live_check(st, cache, day, prices)
    set_status(st, "השוק פתוח — המנוע בודק מחירים (%d פוזיציות, %d מועמדות)" % (
        len(st["positions"]), len([x for x in st.get("plan") or [] if not x.get("bought")])), "open", save=False)


# ---------------------------------------------------------------- daily catch-up
def _trading_days_between(cal, start_d, end_d):
    return [d for d in sorted(cal) if start_d <= d <= end_d]


def catch_up_day(st, cache, cal, day, tstart, bars, today=None):
    """Apply exit rules (positions) and VOO buys for a completed missed day, from daily bars."""
    nxt = next_trading_day(cal, day)
    # positions exits
    for pos in list(st["positions"]):
        sym = pos["symbol"]
        b = (bars.get(sym) or {}).get(day)
        if not b:
            continue
        sma = sma_for(cache, sym, day)
        price = None
        reason = None
        if sma:
            pos["stop_now"] = round(sma * (1 - STOP_BELOW_SMA), 4)
            pos["target_now"] = round(sma * (1 + pos.get("target_pct", 0) / 100.0), 4)
        atr_active_before = bool(pos.get("atr_active"))
        stop = (pos["entry_price"] - ATR_MULT * pos["atr_entry"]) if (atr_active_before and pos.get("atr_entry")) else pos.get("stop_now")
        target = pos.get("target_now")
        if stop and b["o"] <= stop:
            price, reason = b["o"], ("סטופ לוס (פתיחה בפער): 1.5×ATR מתחת למחיר הקנייה" if atr_active_before
                                      else "סטופ לוס (פתיחה בפער): 0.5% מתחת לממוצע 150")
        elif stop and b["l"] <= stop:
            price, reason = stop, ("סטופ לוס: 1.5×ATR מתחת למחיר הקנייה ($%.2f)" % stop if atr_active_before
                                   else "סטופ לוס: 0.5%% מתחת לממוצע 150 ($%.2f)" % stop)
        elif target and b["o"] >= target:
            price, reason = b["o"], "מימוש רווח (פתיחה מעל היעד): %.2f%% מעל ממוצע 150" % pos.get("target_pct", 0)
        elif target and b["h"] >= target:
            price, reason = target, "מימוש רווח: %.2f%% מעל ממוצע 150 (שיא 3 שנים %.2f%%)" % (
                pos.get("target_pct", 0), pos.get("max_prem") or 0)
        else:
            er = _earnings_sell_reason(pos, day, nxt)
            if er:
                price, reason = b["c"], er + " (השלמה לפי מחיר סגירה)"
        # peak / ATR stop activation after the day's stop check (conservative)
        pos["peak"] = round(max(float(pos.get("peak") or pos["entry_price"]), b["h"]), 4)
        if not pos.get("atr_active") and pos.get("atr_entry") and b["h"] >= pos["entry_price"] * (1 + ATR_ACTIVATE_GAIN):
            pos["atr_active"] = True
            event(st, "%s עלתה מעל 5%% (לפי שיא היום) — הסטופ עבר ל-1.5×ATR." % sym)
        if price is not None:
            close_position(st, pos, price, day, day + " 16:00", "daily", reason)
            event(st, "השלמה: מכירה %s במחיר $%.2f — %s" % (sym, price, reason))
    # VOO app rule (close-based)
    _voo_apply_daily(st, cache, day, today, day + " 16:00", "daily", "השלמה")


def end_of_day_safety(st, cache, cal, day, tstart):
    """Safety net after the close when live checks did not run (e.g. PC on only during the day).
    Uses today's final close for a missed earnings exit (15:50 rule) and for the VOO app rule."""
    if st.get("live_date") != day or cache.get("updated_for") != day:
        return
    nxt = next_trading_day(cal, day)
    # earnings exits not yet checked today
    for pos in list(st.get("positions", [])):
        if pos.get("earn_check_date") == day:
            continue
        er = _earnings_sell_reason(pos, day, nxt)
        if not er:
            pos["earn_check_date"] = day
            continue
        h = cache["hist"].get(pos["symbol"])
        close_px = None
        if h:
            for d, c in zip(h.get("d") or [], h.get("c") or []):
                if d == day:
                    close_px = c
                    break
        if not close_px:
            continue
        reason = er + " (השלמה לפי מחיר סגירה)"
        close_position(st, pos, close_px, day, day + " 16:00", "daily", reason)
        event(st, "השלמה לאחר הסגירה: מכירה %s במחיר $%.2f — %s" % (pos["symbol"], close_px, reason))
    # VOO check missed at 15:50 (uses today's final close and current F&G)
    if not _voo_checked(st, day):
        _voo_apply_daily(st, cache, day, day, day + " 16:00", "daily", "השלמה לאחר הסגירה")


def process_completed_days(st, cache, cal, tstart, comp):
    """Catch up missed days (exits and VOO from daily bars). A live day that ended without any VOO
    decision (e.g. the PC was turned off before the close) gets the same close-based VOO check."""
    done = st.get("done_days") or {}
    todo = [d for d in _trading_days_between(cal, tstart, comp)
            if d not in done or (done.get(d) == "live" and not _voo_checked(st, d))]
    if not todo:
        return 0
    missed = [d for d in todo if d not in done]
    bars_by_sym = {}
    if missed:
        held = [p["symbol"] for p in st.get("positions", [])]
        need = sorted(set(held) | {"VOO"})
        start = (date.fromisoformat(missed[0]) - timedelta(days=12)).isoformat()
        bars, errs = fetch_bars_multi(need, start, comp, include_end=True)
        bars_by_sym = {s: {b["d"]: b for b in bs} for s, bs in bars.items()}
    # if a held symbol has no bars at all, do not fake exits for it; process VOO and others
    today = to_ny(now_utc()).date().isoformat()
    for d in todo:
        if d in done:      # live day without a VOO decision: evaluate the rule at the close
            _voo_apply_daily(st, cache, d, today, d + " 16:00", "daily", "השלמה לאחר הסגירה")
        else:
            catch_up_day(st, cache, cal, d, tstart, bars_by_sym, today=today)
            st["done_days"][d] = "daily"
        save_state(st)
    if len(missed) > 1:
        event(st, "הושלמו %d ימי מסחר שהוחמצו (המחשב היה כבוי). סטופים/מימושים/קניות VOO הוחלו לפי נתונים יומיים; לא נפתחו פוזיציות חדשות." % len(missed))
        save_state(st)
    return len(missed)


# ---------------------------------------------------------------- cloud sync (PC <-> GitHub Actions)
# One shared demo_state.json lives in the public GitHub repo. While the PC worker runs it keeps a
# lease file (pc_lease.json) fresh, so the cloud workflow skips trading. When the PC is off the
# lease expires and the cloud takes over. On start (and every SYNC_PULL_SEC) the PC adopts the
# repo state when it is newer.
_SYNC_KEYS = ("main", "voo", "positions", "journal", "events", "done_days", "plan_date", "plan",
              "plan_built", "sold_today", "next_id", "errors", "trade_start", "universe_count")


def _gh_token():
    t = (os.environ.get("DEMO_GH_TOKEN") or "").strip()
    if t:
        return t
    try:
        with open(os.path.join(BASE, "github_token.txt"), encoding="utf-8") as f:
            t = f.read().strip()
        if t:
            return t
    except OSError:
        pass
    try:
        c = _read_json(os.path.join(BASE, "config.json"), {})
        return str(c.get("gh_token") or c.get("github_token") or "").strip()
    except Exception:
        return ""


def _gh_req(method, path, payload=None, timeout=20):
    tok = _gh_token()
    if not tok:
        raise DemoError("no GitHub token")
    url = "%s/repos/%s/contents/%s" % (GH_API, GH_REPO, urllib.parse.quote(path))
    if method == "GET":
        url += "?ref=main&t=%d" % int(time.time())
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(url, data=data, method=method, headers={
        "Authorization": "Bearer " + tok,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "MyCharts-Demo",
        "Content-Type": "application/json",
    })
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8") or "{}")


def _gh_get_file(path):
    try:
        d = _gh_req("GET", path)
    except urllib.error.HTTPError as e:
        if e.code == 404:
            return None, None
        raise
    raw = (d.get("content") or "").replace("\n", "")
    return d.get("sha"), base64.b64decode(raw).decode("utf-8")


def _gh_put_file(path, text, sha, message):
    payload = {"message": message, "branch": "main",
               "content": base64.b64encode(text.encode("utf-8")).decode("ascii")}
    if sha:
        payload["sha"] = sha
    d = _gh_req("PUT", path, payload)
    return (d.get("content") or {}).get("sha")


def _sync_digest(st):
    raw = json.dumps({k: (st or {}).get(k) for k in _SYNC_KEYS}, sort_keys=True, ensure_ascii=False)
    return hashlib.sha1(raw.encode("utf-8")).hexdigest()


def _sync_window(utc=None):
    utc = utc or now_utc()
    return utc.weekday() < 5 and 12 <= utc.hour <= 22


def sync_heartbeat(force=False):
    if not _gh_token():
        return False
    now = time.time()
    if not force and now - _SYNC["t_hb"] < LEASE_SEC:
        return True
    body = json.dumps({"owner": "pc", "until": ziso(now_utc() + timedelta(seconds=LEASE_TTL)),
                       "updated": ziso()}, ensure_ascii=False)
    for attempt in range(2):
        try:
            sha, _ = _gh_get_file("pc_lease.json")
            _SYNC["lease_sha"] = _gh_put_file("pc_lease.json", body, sha, "PC worker active")
            _SYNC.update(t_hb=now, err="")
            return True
        except urllib.error.HTTPError as e:
            if e.code == 409 and attempt == 0:
                time.sleep(0.4)
                continue
            _SYNC["err"] = "lease: HTTP %s" % e.code
        except Exception as e:
            _SYNC["err"] = "lease: %s" % str(e)[:120]
            break
    return False


def sync_pull(force=False):
    """Adopt the shared state from GitHub when it is newer than the local one."""
    if not _gh_token():
        return False
    now = time.time()
    if not force and now - _SYNC["t_pull"] < SYNC_PULL_SEC:
        return False
    _SYNC["t_pull"] = now
    try:
        sha, text = _gh_get_file("demo_state.json")
        if not text:
            return False
        remote = json.loads(text)
        if not isinstance(remote, dict) or "main" not in remote:
            return False
        with LOCK:
            local = load_state()
            if _sync_digest(remote) == _sync_digest(local):
                _SYNC.update(state_sha=sha, digest=_sync_digest(local), err="")
                return False
            if str(remote.get("last_tick") or "") > str(local.get("last_tick") or ""):
                _backup(STATE_PATH, "demo_state.json")
                _atomic_write(STATE_PATH, remote)
                adopted = load_state()
                event(adopted, "המצב עודכן מהענן (המחשב היה כבוי או מנותק).")
                save_state(adopted)
                _SYNC.update(state_sha=sha, digest=_sync_digest(adopted), err="")
                return True
            _SYNC["state_sha"] = sha
    except Exception as e:
        _SYNC["err"] = "pull: %s" % str(e)[:120]
    return False


def sync_push(st=None, force=False):
    """Send the local state to GitHub after the accounting changed."""
    if not _gh_token():
        return False
    st = st if st is not None else load_state()
    dg = _sync_digest(st)
    if not force and dg == _SYNC["digest"]:
        return False
    text = json.dumps(st, ensure_ascii=False, separators=(",", ":"))
    for attempt in range(2):
        try:
            sha, remote_text = _gh_get_file("demo_state.json")
            if remote_text:
                try:
                    rem = json.loads(remote_text)
                    if (str(rem.get("last_tick") or "") > str(st.get("last_tick") or "")
                            and _sync_digest(rem) != dg):
                        _SYNC["t_pull"] = 0.0      # cloud wrote a newer state; pull it next tick
                        return False
                except ValueError:
                    pass
            _SYNC["state_sha"] = _gh_put_file("demo_state.json", text, sha, "Update demo trading state")
            _SYNC.update(digest=dg, err="")
            return True
        except urllib.error.HTTPError as e:
            if e.code == 409 and attempt == 0:
                time.sleep(0.5)
                continue
            _SYNC["err"] = "push: HTTP %s" % e.code
        except Exception as e:
            _SYNC["err"] = "push: %s" % str(e)[:120]
            break
    return False


def sync_startup():
    _SYNC.update(digest=None, t_hb=0.0, t_pull=0.0, err="")
    if not _gh_token():
        return
    try:
        sync_pull(force=True)
    except Exception:
        pass
    sync_heartbeat(force=True)


def sync_before_tick():
    if not _gh_token():
        return
    sync_heartbeat()          # lease must stay fresh at all hours while the PC worker runs
    if not _sync_window():
        return
    sync_pull()


def sync_after_tick():
    if not _gh_token() or not _sync_window():
        return
    sync_push()


# ---------------------------------------------------------------- main tick
def tick():
    with LOCK:
        st = load_state()
        _LIVE_FLAG["live"] = False
        cache = load_cache()
        now = now_utc()
        ny = to_ny(now)
        today = ny.date().isoformat()
        cal = calendar_for(ny)
        tstart = trade_start_day(cal)
        st["trade_start"] = tstart
        comp = latest_completed_day(cal, ny)
        # refresh cache before decisions
        try:
            if comp and cache_needs_refresh(cache, comp):
                if _CACHE_FAIL["comp"] == comp and time.time() - _CACHE_FAIL["t"] < 60:
                    st["status"] = "שגיאה בעדכון נתוני שוק: %s (ניסיון חוזר אוטומטי)" % _CACHE_FAIL["msg"][:150]
                    st["status_kind"] = "error"
                    st["last_tick"] = ziso()
                    save_state(st)
                    return
                set_status(st, "מעדכן נתוני שוק ומאגר מניות...", "building")
                keep = [p["symbol"] for p in st.get("positions", [])]
                refresh_cache(cache, comp, today, keep_syms=keep)
                st["universe_count"] = len(cache.get("symbols") or [])
                _CACHE_FAIL.update(comp=None, t=0.0, msg="")
        except Exception as e:
            _CACHE_FAIL.update(comp=comp, t=time.time(), msg=str(e)[:250])
            st["status"] = "שגיאה בעדכון נתוני שוק: %s" % str(e)[:180]
            st["status_kind"] = "error"
            st["last_tick"] = ziso()
            st.setdefault("errors", []).append({"ts": ziso(), "msg": "cache: %s" % str(e)[:300]})
            del st["errors"][:-30]
            save_state(st)
            return
        # catch-up completed days
        if comp and tstart and comp >= tstart:
            try:
                process_completed_days(st, cache, cal, tstart, comp)
            except Exception as e:
                event(st, "השלמת ימים נכשלה: %s" % e)
                save_state(st)
        # live session
        m = now_minutes_ny(ny)
        session = cal.get(today)
        if session and tstart and today >= tstart and m >= session["close"]:
            try:
                end_of_day_safety(st, cache, cal, today, tstart)
            except Exception as e:
                event(st, "בדיקת סוף יום נכשלה: %s" % e)
                save_state(st)
        # prepare today's candidate plan up to 30 minutes before the open
        if (session and tstart and today >= tstart and session["open"] - 30 <= m < session["open"]
                and st.get("done_days", {}).get(today) != "daily"
                and (st.get("plan_date") != today or st.get("plan_built") in (None, "error"))):
            set_status(st, "מכין רשימת מועמדות לפתיחת המסחר...", "building")
            try:
                st["plan_date"] = today
                st["plan"] = build_live_plan(st, cache, today)
                st["plan_built"] = ziso()
                event(st, "תוכנית יומית (לפני הפתיחה): %d מניות מועמדות לקנייה." % len(st["plan"]))
                save_state(st)
            except Exception as e:
                st["plan_built"] = "error"
                event(st, "בניית התוכנית נכשלה: %s" % e)
                save_state(st)
        live = bool(session and tstart and today >= tstart and session["open"] <= m < session["close"]
                    and st.get("done_days", {}).get(today) != "daily")
        _LIVE_FLAG["live"] = live
        if live:
            try:
                live_tick(st, cache, cal, ny, today, session["open"], session["close"], tstart)
            except Exception as e:
                event(st, "שגיאה במסחר חי: %s" % e)
                st["status"] = "שגיאה במסחר חי: %s" % str(e)[:180]
                st["status_kind"] = "error"
        else:
            if not tstart:
                st["status"], st["status_kind"] = "טרם החלה תקופת הניסוי", "idle"
            elif today < tstart:
                st["status"] = "המסחר יתחיל ב-%s (לפי שעון ניו יורק)" % tstart
                st["status_kind"] = "before_start"
            elif session and m < session["open"]:
                st["status"], st["status_kind"] = "השוק טרם נפתח — המסחר מתחיל ב-09:30 (ניו יורק)", "closed"
            elif session and m >= session["close"]:
                st["status"], st["status_kind"] = "השוק נסגר — ממתין לעדכון נתוני סגירה", "closed"
            elif not session:
                st["status"], st["status_kind"] = "השוק סגור (אין מסחר היום)", "closed"
            else:
                st["status"], st["status_kind"] = "השוק סגור", "closed"
        st["last_tick"] = ziso()
        save_state(st)


def acquire_trader_role():
    """Cross-process lock: only one trader runs at a time (the app or the background worker)."""
    if _TRADER_ROLE["f"] is not None:
        return True
    try:
        f = open(STATE_PATH + ".lock", "a+b")
        f.seek(0, os.SEEK_END)
        if f.tell() == 0:
            f.write(b"lock")
            f.flush()
        f.seek(0)
        if os.name == "nt":
            import msvcrt
            msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(f.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        try:
            f.close()
        except Exception:
            pass
        return False
    _TRADER_ROLE["f"] = f
    return True


def tick_loop(interval=None, wait_role=False):
    interval = interval or TICK_SEC
    while not acquire_trader_role():
        if not wait_role:
            return              # another process is already trading (worker or app)
        time.sleep(ROLE_POLL_SEC)
    sync_startup()
    while True:
        try:
            sync_before_tick()
            tick()
            sync_after_tick()
        except Exception as e:
            log_error_state("tick: %s" % e)
        time.sleep(LIVE_TICK_SEC if _LIVE_FLAG["live"] else interval)


def start_background():
    if not _STARTED:
        _STARTED.append(1)
        threading.Thread(target=tick_loop, daemon=True, name="demo-trader").start()


# ---------------------------------------------------------------- API snapshot
def api_snapshot():
    st = load_state()
    marks = st.get("marks") or {}
    positions = []
    pos_value = 0.0
    for p in st.get("positions", []):
        mark = marks.get(p["symbol"]) or p.get("entry_price") or 0
        value = round(p["qty"] * mark, 2)
        pos_value += value
        positions.append({**p, "mark": round(mark, 4), "value": value,
                          "upl": round(value - p["cost"], 2),
                          "upl_pct": round((mark / p["entry_price"] - 1) * 100, 2) if p.get("entry_price") else 0.0})
    eq_main = round(st["main"]["cash"] + pos_value, 2)
    voo_mark = marks.get("VOO") or (st["voo"].get("cost") / st["voo"]["shares"] if st["voo"].get("shares") else None)
    voo_value = round(st["voo"]["cash"] + (st["voo"].get("shares") or 0) * (voo_mark or 0), 2)
    journal = list(reversed(st.get("journal", [])))
    closed = [j for j in journal if j.get("kind") == "sell"]
    summary = {
        "main_start": st["main"]["start"], "main_cash": st["main"]["cash"], "main_equity": eq_main,
        "main_pnl": round(eq_main - st["main"]["start"], 2),
        "main_pnl_pct": round((eq_main / st["main"]["start"] - 1) * 100, 2) if st["main"]["start"] else 0,
        "voo_start": st["voo"]["start"], "voo_cash": st["voo"]["cash"], "voo_shares": st["voo"].get("shares") or 0,
        "voo_mark": round(voo_mark, 4) if voo_mark else None, "voo_equity": voo_value,
        "voo_pnl": round(voo_value - st["voo"]["start"], 2),
        "total_equity": round(eq_main + voo_value, 2),
        "open_positions": len(positions),
        "closed_trades": len(closed),
        "wins": sum(1 for j in closed if (j.get("pnl") or 0) > 0),
        "losses": sum(1 for j in closed if (j.get("pnl") or 0) < 0),
        "realized_pnl": round(sum(j.get("pnl") or 0 for j in closed), 2),
        "fees_paid": round(sum(j.get("fee") or 0 for j in st.get("journal", [])), 2),
        "vat_paid": round(sum(j.get("vat") or 0 for j in st.get("journal", [])), 2),
        "trades_total": len(st.get("journal", [])),
    }
    return {"state": st, "summary": summary, "positions": positions, "journal": journal[:400],
            "now_et": ny_stamp(), "universe_count": st.get("universe_count") or 0}


# ---------------------------------------------------------------- CLI
def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "run-once"
    if cmd == "run-once":
        tick()
        snap = api_snapshot()
        s = snap["summary"]
        print("status:", snap["state"].get("status"))
        print("main equity: %.2f | VOO equity: %.2f | total: %.2f | positions: %d | trades: %d" % (
            s["main_equity"], s["voo_equity"], s["total_equity"], s["open_positions"], s["trades_total"]))
    elif cmd == "loop":
        minutes = float(sys.argv[2]) if len(sys.argv) > 2 else 390
        end = time.time() + minutes * 60
        while time.time() < end:
            try:
                tick()
            except Exception as e:
                print("tick error:", e)
            time.sleep(TICK_SEC)
    elif cmd == "status":
        snap = api_snapshot()
        print(json.dumps({"status": snap["state"].get("status"), "summary": snap["summary"],
                          "positions": [{"symbol": p["symbol"], "qty": p["qty"], "entry": p["entry_price"],
                                         "mark": p["mark"], "upl_pct": p["upl_pct"]} for p in snap["positions"]]},
                         ensure_ascii=False, indent=1))
    elif cmd == "cache":
        st = load_state()
        ny = to_ny(now_utc())
        comp = latest_completed_day(calendar_for(ny), ny)
        cache = load_cache()
        r = refresh_cache(cache, comp, ny.date().isoformat())
        print("cache refreshed:", r)
    else:
        print("usage: demo_trader.py [run-once|loop <minutes>|status|cache]")


if __name__ == "__main__":
    main()
