# -*- coding: utf-8 -*-
"""MyCharts demo trader in the background (no window).
Runs the same model as the app. Starts with Windows (Startup shortcut) and keeps trading
even when the app window is closed. Only one trader runs at a time: the app or this worker.
"""
import io
import os
import sys

BASE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, BASE)
if sys.stdout is None:
    sys.stdout = sys.stderr = io.StringIO()

import demo_trader

if __name__ == "__main__":
    demo_trader.tick_loop(wait_role=True)
