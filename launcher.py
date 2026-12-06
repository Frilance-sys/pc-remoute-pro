# -*- coding: utf-8 -*-
"""
Пульт ПК — лаунчер сервера (Windows 7, Python 3.7, только стандартная библиотека + Pillow для иконки).

Запуск:  python launcher.py      (или двойной щелчок по launcher.pyw)
server.py должен лежать в той же папке. Логи дублируются в server_log.txt.
"""
import ctypes
import json
import os
import queue
import re
import socket
import subprocess
import sys
import threading
import time
import tkinter as tk
import urllib.request
from tkinter import messagebox

# ---------------------------------------------------------------- НАСТРОЙКИ
PYTHON_EXE = ''     # путь к python.exe со всеми пакетами; пусто = определить автоматически

APP_DIR = os.path.dirname(os.path.abspath(__file__))
SERVER = os.path.join(APP_DIR, 'server.py')
LOG_FILE = os.path.join(APP_DIR, 'server_log.txt')
SETTINGS_FILE = os.path.join(APP_DIR, 'launcher_settings.json')
STARTUP_VBS = os.path.join(os.environ.get('APPDATA', ''), 'Microsoft', 'Windows', 'Start Menu',
                           'Programs', 'Startup', 'PCRemoteLauncher.vbs')
CREATE_NO_WINDOW = 0x08000000

# ---------------------------------------------------------------- ЦВЕТА
BG, PANEL, PANEL2, LINE = '#0e0f12', '#15171c', '#1d2027', '#2c313b'
INK, MUTED = '#ebe8e1', '#8a909b'
AMBER, TEAL, RED, BLUE = '#ffb454', '#4fd1c5', '#ff6b5e', '#6ea8ff'


# ---------------------------------------------------------------- УТИЛИТЫ
def find_python():
    if PYTHON_EXE and os.path.isfile(PYTHON_EXE):
        return PYTHON_EXE
    for rel in (os.path.join('venv', 'Scripts', 'python.exe'), os.path.join('.venv', 'Scripts', 'python.exe')):
        p = os.path.join(APP_DIR, rel)
        if os.path.isfile(p):
            return p
    exe = sys.executable
    if exe.lower().endswith('pythonw.exe'):       # у pythonw нет stdout — берём python.exe
        cand = exe[:-len('pythonw.exe')] + 'python.exe'
        if os.path.isfile(cand):
            return cand
    return exe


def read_port():
    try:
        with open(SERVER, encoding='utf-8') as f:
            m = re.search(r'^PORT\s*=\s*(\d+)', f.read(), re.M)
        return int(m.group(1)) if m else 8000
    except Exception:
        return 8000


def local_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(('8.8.8.8', 80))
        return s.getsockname()[0]
    except Exception:
        try:
            return socket.gethostbyname(socket.gethostname())
        except Exception:
            return '127.0.0.1'
    finally:
        s.close()


def lighten(color, k=0.15):
    r, g, b = (int(color[i:i + 2], 16) for i in (1, 3, 5))
    r, g, b = (min(255, int(c + (255 - c) * k)) for c in (r, g, b))
    return '#%02x%02x%02x' % (r, g, b)


def make_qr_image(data, box=10, border=3):
    """Генерит QR-картинку. Сначала пробует локально через qrcode (если стоит),
    иначе качает с публичного API. Возвращает PIL.Image или None."""
    data = str(data)
    # 1) если в окружении есть qrcode + pillow — оффлайн
    try:
        import qrcode
        qr = qrcode.QRCode(version=None, error_correction=qrcode.constants.ERROR_CORRECT_M,
                           box_size=box, border=border)
        qr.add_data(data)
        qr.make(fit=True)
        return qr.make_image(fill_color='black', back_color='white').convert('RGB')
    except Exception:
        pass
    # 2) публичный API (нужен интернет на ПК)
    try:
        from urllib.parse import quote
        api = 'https://api.qrserver.com/v1/create-qr-code/?size=320x320&margin=8&data=' + quote(data)
        raw = urllib.request.urlopen(api, timeout=5).read()
        from PIL import Image
        import io
        return Image.open(io.BytesIO(raw)).convert('RGB')
    except Exception:
        return None


def load_settings():
    try:
        with open(SETTINGS_FILE, encoding='utf-8') as f:
            return json.load(f)
    except Exception:
        return {}


def save_settings(d):
    try:
        with open(SETTINGS_FILE, 'w', encoding='utf-8') as f:
            json.dump(d, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def classify(text):
    low = text.lower()
    if 'traceback' in low or 'error' in low or 'ошибка' in low or 'exception' in low or 'critical' in low:
        return 'err'
    if '[!]' in text or 'warning' in low or 'предупрежд' in low:
        return 'warn'
    if text.startswith('=') or 'http://' in low or 'открой на' in low:
        return 'ok'
    return None


# ---------------------------------------------------------------- ЛОГ-ФАЙЛ
class LogSink:
    """Потокобезопасно пишет в server_log.txt и отдаёт строки в очередь для окна."""

    def __init__(self):
        self.q = queue.Queue()
        self.lock = threading.Lock()
        try:
            if os.path.isfile(LOG_FILE) and os.path.getsize(LOG_FILE) > 5 * 1024 * 1024:
                old = LOG_FILE.replace('.txt', '.old.txt')
                if os.path.isfile(old):
                    os.remove(old)
                os.rename(LOG_FILE, old)
        except Exception:
            pass

    def write(self, text, tag=None):
        stamp = time.strftime('%H:%M:%S')
        tag = tag or classify(text)
        self.q.put((stamp, text, tag))
        try:
            with self.lock, open(LOG_FILE, 'a', encoding='utf-8') as f:
                f.write('[%s %s] %s\n' % (time.strftime('%Y-%m-%d'), stamp, text))
        except Exception:
            pass


# ---------------------------------------------------------------- ПРОЦЕСС СЕРВЕРА
class ServerRunner:
    def __init__(self, sink):
        self.sink = sink
        self.proc = None
        self.started_at = 0.0
        self.lock = threading.Lock()

    def running(self):
        return self.proc is not None and self.proc.poll() is None

    def start(self):
        with self.lock:
            if self.running():
                return
            if not os.path.isfile(SERVER):
                self.sink.write('Не найден server.py рядом с лаунчером: %s' % SERVER, 'err')
                return
            py = find_python()
            env = dict(os.environ, PYTHONUNBUFFERED='1', PYTHONIOENCODING='utf-8')
            self.sink.write('Запуск: "%s" -u server.py' % py, 'sys')
            try:
                self.proc = subprocess.Popen([py, '-u', SERVER], cwd=APP_DIR, env=env,
                                             stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                             creationflags=CREATE_NO_WINDOW)
            except Exception as e:
                self.sink.write('Не удалось запустить процесс: %s' % e, 'err')
                return
            self.started_at = time.time()
            threading.Thread(target=self._reader, args=(self.proc,), daemon=True).start()

    def _reader(self, proc):
        for raw in iter(proc.stdout.readline, b''):
            self.sink.write(raw.decode('utf-8', 'replace').rstrip('\r\n'))
        code = proc.wait()
        self.sink.write('Сервер завершил работу (код %s)' % code, 'sys')

    def stop(self):
        proc = self.proc
        if not proc or proc.poll() is not None:
            return
        self.sink.write('Останавливаю сервер…', 'sys')
        try:    # мягкая остановка: сервер сам вернёт яркость и закроется
            urllib.request.urlopen(urllib.request.Request('http://127.0.0.1:%d/__shutdown' % read_port(), data=b'', method='POST'), timeout=1.5)
        except Exception:
            pass
        try:
            proc.wait(timeout=3)
        except subprocess.TimeoutExpired:
            try:
                proc.terminate()
                proc.wait(timeout=2)
            except Exception:
                subprocess.call(['taskkill', '/F', '/T', '/PID', str(proc.pid)], creationflags=CREATE_NO_WINDOW)


# ---------------------------------------------------------------- КНОПКА
class Btn(tk.Label):
    def __init__(self, master, text, command, bg, fg='#1b1406', size=11, padx=18, pady=9):
        tk.Label.__init__(self, master, text=text, bg=bg, fg=fg, font=('Segoe UI', size, 'bold'),
                          padx=padx, pady=pady, cursor='hand2')
        self.cmd, self.base, self.fg0, self.enabled = command, bg, fg, True
        self.bind('<Enter>', lambda e: self.enabled and self.config(bg=lighten(self.base, .18)))
        self.bind('<Leave>', lambda e: self.enabled and self.config(bg=self.base))
        self.bind('<ButtonPress-1>', lambda e: self.enabled and self.config(bg=self.base))
        self.bind('<ButtonRelease-1>', self._click)

    def _click(self, e):
        if self.enabled and 0 <= e.x <= self.winfo_width() and 0 <= e.y <= self.winfo_height():
            self.cmd()

    def set_enabled(self, on):
        self.enabled = on
        self.config(bg=self.base if on else PANEL2, fg=self.fg0 if on else '#5a606b', cursor='hand2' if on else 'arrow')


# ---------------------------------------------------------------- ОКНО
class App(tk.Tk):
    def __init__(self):
        tk.Tk.__init__(self)
        try:
            ctypes.windll.user32.SetProcessDPIAware()
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID('pcremote.launcher')
        except Exception:
            pass
        self.title('Пульт ПК — сервер')
        self.configure(bg=BG)
        self.geometry('780x640')
        self.minsize(640, 520)

        self.settings = load_settings()
        self.sink = LogSink()
        self.runner = ServerRunner(self.sink)
        self.busy = None
        self.port = read_port()
        self.ip = local_ip()
        self.icon_img = self._make_icon()

        self._build()
        self.protocol('WM_DELETE_WINDOW', self.on_close)
        self.after(50, self.drain_log)
        self.after(300, self.tick)
        self.sink.write('Лаунчер запущен. Папка: %s' % APP_DIR, 'sys')
        if self.settings.get('autostart_server'):
            self.after(600, self.do_start)

    # ---------- иконка (рисуем сами: на Windows 7 цветных эмодзи нет)
    def _make_icon(self):
        try:
            from PIL import Image, ImageDraw, ImageTk
            n = 256
            im = Image.new('RGBA', (n, n), (0, 0, 0, 0))
            d = ImageDraw.Draw(im)
            try:
                d.rounded_rectangle((8, 8, n - 8, n - 8), radius=56, fill=AMBER)
            except AttributeError:
                d.rectangle((8, 8, n - 8, n - 8), fill=AMBER)
            bolt = [(150, 24), (60, 142), (118, 142), (96, 232), (198, 104), (136, 104)]
            d.polygon(bolt, fill='#1b1406')
            big = ImageTk.PhotoImage(im.resize((64, 64), Image.LANCZOS))
            small = ImageTk.PhotoImage(im.resize((44, 44), Image.LANCZOS))
            self.iconphoto(True, big)
            self._icon_keep = (big, small)
            return small
        except Exception:
            return None

    def _build(self):
        # --- шапка
        head = tk.Frame(self, bg=BG)
        head.pack(fill='x', padx=20, pady=(18, 10))
        if self.icon_img:
            tk.Label(head, image=self.icon_img, bg=BG).pack(side='left')
        else:
            tk.Label(head, text='⚡', bg=AMBER, fg='#1b1406', font=('Segoe UI', 20, 'bold'), width=2).pack(side='left')
        titles = tk.Frame(head, bg=BG)
        titles.pack(side='left', padx=12)
        tk.Label(titles, text='Пульт ПК', bg=BG, fg=INK, font=('Segoe UI', 19, 'bold')).pack(anchor='w')
        tk.Label(titles, text='Управление компьютером с iPhone', bg=BG, fg=MUTED, font=('Segoe UI', 10)).pack(anchor='w')

        pill = tk.Frame(head, bg=PANEL, highlightbackground=LINE, highlightthickness=1)
        pill.pack(side='right')
        self.dot = tk.Canvas(pill, width=16, height=16, bg=PANEL, highlightthickness=0)
        self.dot.pack(side='left', padx=(14, 6), pady=10)
        self.dot_id = self.dot.create_oval(2, 2, 14, 14, fill=RED, outline='')
        self.status = tk.Label(pill, text='Остановлен', bg=PANEL, fg=INK, font=('Segoe UI', 12, 'bold'))
        self.status.pack(side='left', padx=(0, 16))

        # --- адрес
        card = tk.Frame(self, bg=PANEL, highlightbackground=LINE, highlightthickness=1)
        card.pack(fill='x', padx=20, pady=6)
        left = tk.Frame(card, bg=PANEL)
        left.pack(side='left', padx=16, pady=12)
        tk.Label(left, text='Адрес для Safari на iPhone', bg=PANEL, fg=MUTED, font=('Segoe UI', 9)).pack(anchor='w')
        self.url_var = tk.StringVar()
        tk.Label(left, textvariable=self.url_var, bg=PANEL, fg=AMBER, font=('Consolas', 17, 'bold')).pack(anchor='w')
        btns = tk.Frame(card, bg=PANEL)
        btns.pack(side='right', padx=12)
        self.copy_btn = Btn(btns, 'Копировать', self.copy_url, PANEL2, fg=INK, size=10, padx=12, pady=8)
        self.copy_btn.pack(side='top', pady=(8, 4))
        self.qr_btn = Btn(btns, 'QR-код', self.show_qr, TEAL, fg='#0a1a18', size=10, padx=12, pady=8)
        self.qr_btn.pack(side='top', pady=(0, 8))
        self.refresh_url()

        # --- кнопки управления
        row = tk.Frame(self, bg=BG)
        row.pack(fill='x', padx=20, pady=10)
        self.b_start = Btn(row, '▶  Запустить сервер', self.do_start, TEAL)
        self.b_restart = Btn(row, '↻  Перезапустить', self.do_restart, AMBER)
        self.b_stop = Btn(row, '■  Остановить', self.do_stop, RED, fg='#1d0705')
        for b in (self.b_start, self.b_restart, self.b_stop):
            b.pack(side='left', padx=(0, 10))

        # --- журнал
        bar = tk.Frame(self, bg=BG)
        bar.pack(fill='x', padx=20, pady=(8, 4))
        tk.Label(bar, text='Журнал сервера', bg=BG, fg=INK, font=('Segoe UI', 11, 'bold')).pack(side='left')
        Btn(bar, 'Открыть файл', self.open_log_file, PANEL2, fg=INK, size=9, padx=10, pady=4).pack(side='right')
        Btn(bar, 'Очистить', self.clear_log, PANEL2, fg=INK, size=9, padx=10, pady=4).pack(side='right', padx=6)
        self.autoscroll = tk.BooleanVar(value=True)
        tk.Checkbutton(bar, text='Автопрокрутка', variable=self.autoscroll, bg=BG, fg=MUTED, selectcolor=PANEL,
                       activebackground=BG, activeforeground=INK, font=('Segoe UI', 9), bd=0,
                       highlightthickness=0).pack(side='right', padx=8)

        box = tk.Frame(self, bg=PANEL, highlightbackground=LINE, highlightthickness=1)
        box.pack(fill='both', expand=True, padx=20, pady=(0, 8))
        self.log = tk.Text(box, bg='#0b0c0f', fg='#cfd3da', insertbackground=INK, font=('Consolas', 10), wrap='word',
                           bd=0, padx=10, pady=8, state='disabled', highlightthickness=0, spacing1=1)
        sb = tk.Scrollbar(box, command=self.log.yview, troughcolor=PANEL, bd=0, relief='flat')
        self.log.configure(yscrollcommand=sb.set)
        sb.pack(side='right', fill='y')
        self.log.pack(side='left', fill='both', expand=True)
        self.log.tag_config('ts', foreground='#5a606b')
        self.log.tag_config('err', foreground=RED)
        self.log.tag_config('warn', foreground=AMBER)
        self.log.tag_config('ok', foreground=TEAL)
        self.log.tag_config('sys', foreground=BLUE)

        # --- низ
        foot = tk.Frame(self, bg=BG)
        foot.pack(fill='x', padx=20, pady=(0, 14))
        self.v_auto_srv = tk.BooleanVar(value=bool(self.settings.get('autostart_server')))
        self.v_auto_win = tk.BooleanVar(value=os.path.isfile(STARTUP_VBS))
        for text, var, cmd in (('Запускать сервер при открытии лаунчера', self.v_auto_srv, self.save_flags),
                               ('Автозапуск вместе с Windows', self.v_auto_win, self.toggle_windows_autostart)):
            tk.Checkbutton(foot, text=text, variable=var, command=cmd, bg=BG, fg=MUTED, selectcolor=PANEL,
                           activebackground=BG, activeforeground=INK, font=('Segoe UI', 9), bd=0,
                           highlightthickness=0).pack(side='left', padx=(0, 16))
        tk.Label(foot, text='Лог: server_log.txt', bg=BG, fg='#5a606b', font=('Segoe UI', 9)).pack(side='right')

    # ---------- действия
    def do_start(self):
        if self.busy or self.runner.running():
            return
        self.busy = 'Запуск…'
        threading.Thread(target=self._job, args=(self.runner.start,), daemon=True).start()

    def do_stop(self):
        if self.busy or not self.runner.running():
            return
        self.busy = 'Остановка…'
        threading.Thread(target=self._job, args=(self.runner.stop,), daemon=True).start()

    def do_restart(self):
        if self.busy or not self.runner.running():
            return
        self.busy = 'Перезапуск…'

        def job():
            self.runner.stop()
            time.sleep(0.6)
            self.runner.start()
        threading.Thread(target=self._job, args=(job,), daemon=True).start()

    def _job(self, fn):
        try:
            fn()
        except Exception as e:
            self.sink.write('Ошибка: %s' % e, 'err')
        finally:
            self.busy = None

    def copy_url(self):
        self.clipboard_clear()
        self.clipboard_append(self.url_var.get())
        self.copy_btn.config(text='Скопировано ✔')
        self.after(1500, lambda: self.copy_btn.config(text='Копировать'))

    def show_qr(self):
        """Показывает окно с QR-кодом прямо в лаунчере (без браузера)."""
        url = self.url_var.get()
        try:
            from PIL import Image, ImageTk
        except Exception:
            messagebox.showerror('QR', 'Нужен Pillow (pip install Pillow).\nАдрес: %s' % url)
            return

        # уже открыто — поднять наверх
        if getattr(self, '_qr_win', None) is not None:
            try:
                if self._qr_win.winfo_exists():
                    self._qr_win.lift()
                    self._qr_win.focus_force()
                    return
            except Exception:
                pass

        win = tk.Toplevel(self)
        win.title('QR — подключение с телефона')
        win.configure(bg=BG)
        win.resizable(False, False)
        self._qr_win = win

        tk.Label(win, text='Наведи камеру iPhone', bg=BG, fg=MUTED, font=('Segoe UI', 11)).pack(pady=(16, 4))
        tk.Label(win, text=url, bg=BG, fg=AMBER, font=('Consolas', 14, 'bold')).pack(pady=(0, 10))

        frame = tk.Frame(win, bg=PANEL, highlightbackground=LINE, highlightthickness=1)
        frame.pack(padx=20, pady=4)

        status = tk.Label(frame, text='Генерирую QR…', bg=PANEL, fg=MUTED, font=('Segoe UI', 11), width=36, height=12)
        status.pack(padx=16, pady=16)

        def done(img):
            if not win.winfo_exists():
                return
            status.destroy()
            if img is None:
                tk.Label(frame, text='Не удалось сделать QR\n(нет интернета и нет пакета qrcode)\n\nПросто скопируй адрес выше',
                         bg=PANEL, fg=MUTED, font=('Segoe UI', 11), justify='center').pack(padx=20, pady=30)
            else:
                # чуть увеличим для удобства
                w, h = img.size
                if w < 280:
                    img = img.resize((280, 280), Image.NEAREST)
                photo = ImageTk.PhotoImage(img)
                lbl = tk.Label(frame, image=photo, bg='#ffffff')
                lbl.image = photo  # держим ссылку
                lbl.pack(padx=12, pady=12)
            Btn(win, 'Копировать адрес', lambda: (self.clipboard_clear(), self.clipboard_append(url),
                                                   messagebox.showinfo('OK', 'Адрес скопирован')), TEAL, size=11).pack(pady=(8, 6))
            Btn(win, 'Закрыть', win.destroy, PANEL2, fg=INK, size=10).pack(pady=(0, 16))

        def worker():
            img = make_qr_image(url)
            try:
                win.after(0, lambda: done(img))
            except Exception:
                pass

        threading.Thread(target=worker, daemon=True).start()

        # центрируем окно
        win.update_idletasks()
        x = self.winfo_rootx() + (self.winfo_width() - 360) // 2
        y = self.winfo_rooty() + 40
        win.geometry('+%d+%d' % (max(0, x), max(0, y)))
        win.transient(self)
        win.grab_set()

    def open_log_file(self):
        try:
            if not os.path.isfile(LOG_FILE):
                open(LOG_FILE, 'a', encoding='utf-8').close()
            os.startfile(LOG_FILE)
        except Exception as e:
            messagebox.showerror('Лог', str(e))

    def clear_log(self):
        self.log.configure(state='normal')
        self.log.delete('1.0', 'end')
        self.log.configure(state='disabled')

    def save_flags(self):
        self.settings['autostart_server'] = bool(self.v_auto_srv.get())
        save_settings(self.settings)

    def toggle_windows_autostart(self):
        try:
            if self.v_auto_win.get():
                exe = sys.executable
                if exe.lower().endswith('python.exe'):
                    cand = exe[:-len('python.exe')] + 'pythonw.exe'
                    exe = cand if os.path.isfile(cand) else exe
                script = os.path.abspath(__file__)
                with open(STARTUP_VBS, 'w', encoding='mbcs') as f:
                    f.write('CreateObject("WScript.Shell").Run """%s"" ""%s""", 0, False\r\n' % (exe, script))
                self.sink.write('Автозапуск с Windows включён', 'sys')
            elif os.path.isfile(STARTUP_VBS):
                os.remove(STARTUP_VBS)
                self.sink.write('Автозапуск с Windows выключен', 'sys')
        except Exception as e:
            self.v_auto_win.set(os.path.isfile(STARTUP_VBS))
            messagebox.showerror('Автозапуск', str(e))

    def refresh_url(self):
        self.url_var.set('http://%s:%d' % (self.ip, self.port))

    # ---------- циклы обновления
    def drain_log(self):
        n = 0
        try:
            while n < 300:
                stamp, text, tag = self.sink.q.get_nowait()
                self.log.configure(state='normal')
                self.log.insert('end', stamp + '  ', 'ts')
                self.log.insert('end', text + '\n', tag or ())
                n += 1
        except queue.Empty:
            pass
        if n:
            lines = int(self.log.index('end-1c').split('.')[0])
            if lines > 5000:
                self.log.delete('1.0', '%d.0' % (lines - 4000))
            if self.autoscroll.get():
                self.log.see('end')
            self.log.configure(state='disabled')
        self.after(50, self.drain_log)

    def tick(self):
        ip = local_ip()
        port = read_port()
        if ip != self.ip or port != self.port:
            self.ip, self.port = ip, port
            self.refresh_url()
        running = self.runner.running()
        if self.busy:
            text, color = self.busy, AMBER
        elif running and time.time() - self.runner.started_at < 2.5:
            text, color = 'Запускается…', AMBER
        elif running:
            text, color = 'Работает', TEAL
        else:
            text, color = 'Остановлен', RED
        self.status.config(text=text)
        self.dot.itemconfig(self.dot_id, fill=color)
        free = not self.busy
        self.b_start.set_enabled(free and not running)
        self.b_restart.set_enabled(free and running)
        self.b_stop.set_enabled(free and running)
        self.after(500, self.tick)

    def on_close(self):
        if self.runner.running():
            if not messagebox.askyesno('Выход', 'Сервер запущен. Остановить его и выйти?'):
                return
            self.runner.stop()
        self.destroy()


if __name__ == '__main__':
    App().mainloop()