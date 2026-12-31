# -*- coding: utf-8 -*-
"""Opens MyCharts in its own window (no browser, no black console window)."""
import ctypes, io, os, shutil, subprocess, sys, threading, traceback

BASE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, BASE)
UI_ZOOM = 1.18          # display scale, like TradingView zoomed in
if sys.stdout is None:          # pythonw has no console
    sys.stdout = sys.stderr = io.StringIO()

def message(text):
    if os.name == "nt":
        ctypes.windll.user32.MessageBoxW(0, text, "הגרפים שלי", 0x10)
    else:
        print(text)

def log_error():
    with open(os.path.join(BASE, "error.log"), "a", encoding="utf-8") as f:
        f.write(traceback.format_exc() + "\n")

def start_server():
    import server
    srv = server.ThreadingHTTPServer(("127.0.0.1", 0), server.Handler)  # any free port
    server.PORT = srv.server_port
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    server.start_workers()
    return "http://127.0.0.1:%d/" % srv.server_port

def qt_window(url):
    from PySide6.QtCore import QUrl
    from PySide6.QtWidgets import QApplication
    from PySide6.QtWebEngineWidgets import QWebEngineView
    from PySide6.QtWebEngineCore import QWebEngineSettings
    if os.name == "nt":
        try:  # own taskbar identity, so Windows shows the app icon instead of the Python file icon
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("MyCharts.DesktopApp")
        except Exception:
            pass
    app = QApplication(sys.argv)
    from PySide6.QtGui import QIcon
    for icon_name in ("icon.ico", "icon.png"):
        icon_path = os.path.join(BASE, icon_name)
        if os.path.isfile(icon_path):
            app.setWindowIcon(QIcon(icon_path))
            break
    view = QWebEngineView()
    view.settings().setAttribute(QWebEngineSettings.WebAttribute.FullScreenSupportEnabled, True)
    view.page().fullScreenRequested.connect(lambda req: (req.accept(), view.showFullScreen() if req.toggleOn() else view.showMaximized()))
    view.setWindowTitle("הגרפים שלי")
    view.resize(1500, 850)
    view.setZoomFactor(UI_ZOOM)
    view.loadFinished.connect(lambda ok: view.setZoomFactor(UI_ZOOM))
    view.load(QUrl(url))
    view.showMaximized()
    app.exec()

def edge_window(url):
    """Fallback: Microsoft Edge as a plain app window, without address bar or tabs."""
    paths = [shutil.which("msedge")] + [
        os.path.join(os.environ.get(v, ""), r"Microsoft\Edge\Application\msedge.exe")
        for v in ("ProgramFiles(x86)", "ProgramFiles")]
    exe = next((p for p in paths if p and os.path.isfile(p)), None)
    if not exe:
        return False
    subprocess.run([exe, "--app=" + url, "--user-data-dir=" + os.path.join(BASE, "window_profile"),
                    "--no-first-run", "--start-maximized", "--force-device-scale-factor=%s" % UI_ZOOM])
    return True

def main():
    try:
        url = start_server()
        try:
            qt_window(url)
        except ImportError:
            log_error()
            if not edge_window(url):
                message("חסר רכיב החלון. פתח שורת פקודה והרץ:\npy -m pip install PySide6")
    except Exception:
        log_error()
        message("התוכנה לא הצליחה לעלות. הפרטים בקובץ error.log בתיקיית התוכנה.")

if __name__ == "__main__":
    main()
