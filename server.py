# -*- coding: utf-8 -*-
"""
Пульт ПК / PC Remote Pro 2.0
Управление Windows-ПК с iPhone через Safari.

  /ws         управление: мышь, клавиатура, громкость, яркость, питание, буфер, терминал, WoL
  /ws_screen  трансляция экрана (JPEG + ACK, без лагов)
  /ws_audio   звук ПК → телефон (WASAPI loopback)

Зависимости: requirements.txt
Запуск: через launcher.py или python server.py
"""
import array
import asyncio
import atexit
import ctypes
import hashlib
import hmac
import io
import json
import mimetypes
import os
import re
import shutil
import socket
import subprocess
import sys
import threading
import time
import webbrowser
import zlib
from concurrent.futures import ThreadPoolExecutor
from ctypes import wintypes
from urllib.parse import quote

import mss
import pyperclip
import uvicorn
from fastapi import FastAPI, Request, WebSocket
from fastapi.responses import HTMLResponse, JSONResponse, Response, StreamingResponse
from PIL import Image, ImageDraw, ImageOps

# Фикс для работы PyInstaller --windowed (без консоли)
if sys.stdout is None:
    sys.stdout = open(os.devnull, 'w')
if sys.stderr is None:
    sys.stderr = open(os.devnull, 'w')

# ======================================================================
#  НАСТРОЙКИ
# ======================================================================
PIN = "1234"          # PIN для входа с телефона. Поставь свой! "" = без пароля
HOST = "0.0.0.0"
PORT = 8000
FILES_ENABLED = True       # файловый менеджер
FILES_READONLY = False     # True = только просмотр и скачивание (без загрузки/удаления/переименования)

# Папка с конфигами: рядом с exe/скриптом, а не во временной папке PyInstaller
if getattr(sys, 'frozen', False):
    BASE_DIR = os.path.dirname(sys.executable)
else:
    BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CONFIG_FILE = os.path.join(BASE_DIR, 'pc_remote_config.json')      # его правит launcher.py («Настройки»)
SHORTCUTS_FILE = os.path.join(BASE_DIR, 'shortcuts.json')          # его правит launcher.py («Ярлыки»)


def _load_json(path, default):
    try:
        with open(path, encoding='utf-8') as f:
            return json.load(f)
    except Exception:
        return default


_cfg = _load_json(CONFIG_FILE, {})
PIN = str(_cfg.get('pin', PIN))
PORT = int(_cfg.get('port', PORT))
FILES_ENABLED = bool(_cfg.get('files_enabled', FILES_ENABLED))
FILES_READONLY = bool(_cfg.get('files_readonly', FILES_READONLY))

# ======================================================================
#  WINDOWS API
# ======================================================================
user32 = ctypes.windll.user32
try:
    # Чтобы координаты мыши и размеры экрана были физическими пикселями
    # (иначе при масштабировании 125%/150% клики по мини-экрану «уезжают»)
    user32.SetProcessDPIAware()
except Exception:
    pass

# Необязательная библиотека для точной громкости (иначе — клавиши громкости)
try:
    from comtypes import CLSCTX_ALL
    from pycaw.pycaw import AudioUtilities, IAudioEndpointVolume
    HAVE_PYCAW = True
except Exception as _e:
    HAVE_PYCAW = False
    print("[!] pycaw/comtypes не найдены, громкость будет через клавиши (шаг 2%):", _e)

try:
    import psutil           # монитор системы и процессы (ставится вместе с pycaw)
except Exception:
    psutil = None

CREATE_NO_WINDOW = 0x08000000

MOUSEEVENTF_MOVE = 0x0001
MOUSEEVENTF_LEFTDOWN = 0x0002
MOUSEEVENTF_LEFTUP = 0x0004
MOUSEEVENTF_RIGHTDOWN = 0x0008
MOUSEEVENTF_RIGHTUP = 0x0010
MOUSEEVENTF_MIDDLEDOWN = 0x0020
MOUSEEVENTF_MIDDLEUP = 0x0040
MOUSEEVENTF_WHEEL = 0x0800
KEYEVENTF_EXTENDEDKEY = 0x0001
KEYEVENTF_KEYUP = 0x0002

_mouse_event = user32.mouse_event
_mouse_event.argtypes = [wintypes.DWORD, wintypes.DWORD, wintypes.DWORD, wintypes.DWORD, ctypes.c_size_t]
_mouse_event.restype = None
_keybd_event = user32.keybd_event
_keybd_event.argtypes = [ctypes.c_ubyte, ctypes.c_ubyte, wintypes.DWORD, ctypes.c_size_t]
_keybd_event.restype = None
user32.GetForegroundWindow.restype = wintypes.HWND
user32.GetWindowTextLengthW.argtypes = [wintypes.HWND]
user32.GetWindowTextW.argtypes = [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int]
user32.GetDC.restype = ctypes.c_void_p
user32.GetDC.argtypes = [ctypes.c_void_p]
user32.ReleaseDC.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
user32.MonitorFromWindow.restype = wintypes.HANDLE
user32.MonitorFromWindow.argtypes = [wintypes.HWND, wintypes.DWORD]


def mouse_event(flags, dx=0, dy=0, data=0):
    # & 0xFFFFFFFF — отрицательные числа превращаются в корректный DWORD
    _mouse_event(flags, dx & 0xFFFFFFFF, dy & 0xFFFFFFFF, data & 0xFFFFFFFF, 0)


VK = {
    'enter': 0x0D, 'esc': 0x1B, 'backspace': 0x08, 'tab': 0x09, 'space': 0x20,
    'win': 0x5B, 'alt': 0x12, 'ctrl': 0x11, 'shift': 0x10,
    'up': 0x26, 'down': 0x28, 'left': 0x25, 'right': 0x27,
    'home': 0x24, 'end': 0x23, 'pgup': 0x21, 'pgdn': 0x22, 'delete': 0x2E,
    'printscreen': 0x2C,
    'play': 0xB3, 'stop': 0xB2, 'next': 0xB0, 'prev': 0xB1,
    'vup': 0xAF, 'vdown': 0xAE, 'mute': 0xAD,
}
VK.update({'f%d' % i: 0x6F + i for i in range(1, 13)})  # F1..F12

# Эти клавиши нужно слать с флагом EXTENDED (иначе Windows может понять их как numpad)
EXTENDED = {0x26, 0x28, 0x25, 0x27, 0x24, 0x23, 0x21, 0x22, 0x2E, 0x5B,
            0xB3, 0xB2, 0xB0, 0xB1, 0xAF, 0xAE, 0xAD}


def resolve_vk(name):
    if not name:
        return None
    name = str(name).lower()
    if name in VK:
        return VK[name]
    if len(name) == 1 and name.isalnum():
        return ord(name.upper())
    return None


def key_down(vk):
    _keybd_event(vk, 0, KEYEVENTF_EXTENDEDKEY if vk in EXTENDED else 0, 0)


def key_up(vk):
    _keybd_event(vk, 0, (KEYEVENTF_EXTENDEDKEY if vk in EXTENDED else 0) | KEYEVENTF_KEYUP, 0)


def tap_key(vk):
    key_down(vk)
    key_up(vk)


def press_combo(vks):
    for vk in vks:
        key_down(vk)
    for vk in reversed(vks):
        key_up(vk)


def click(button):
    down, up = {
        'left': (MOUSEEVENTF_LEFTDOWN, MOUSEEVENTF_LEFTUP),
        'right': (MOUSEEVENTF_RIGHTDOWN, MOUSEEVENTF_RIGHTUP),
        'middle': (MOUSEEVENTF_MIDDLEDOWN, MOUSEEVENTF_MIDDLEUP),
    }.get(button, (MOUSEEVENTF_LEFTDOWN, MOUSEEVENTF_LEFTUP))
    mouse_event(down)
    mouse_event(up)


def cursor_pos():
    pt = wintypes.POINT()
    user32.GetCursorPos(ctypes.byref(pt))
    return pt.x, pt.y


def active_title():
    try:
        hwnd = user32.GetForegroundWindow()
        n = user32.GetWindowTextLengthW(hwnd)
        buf = ctypes.create_unicode_buffer(n + 1)
        user32.GetWindowTextW(hwnd, buf, n + 1)
        return buf.value
    except Exception:
        return ""


# ---------- Мониторы ----------
def load_monitors():
    with mss.mss() as s:
        mons = [dict(m) for m in s.monitors[1:]]
    if not mons:
        mons = [{'left': 0, 'top': 0,
                 'width': user32.GetSystemMetrics(0), 'height': user32.GetSystemMetrics(1)}]
    return mons


MONITORS = load_monitors()
state = {'monitor': 0, 'drag': False}

# ---------- Ввод текста (RU/EN) через буфер обмена ----------
_type_lock = threading.Lock()


def safe_paste():
    try:
        return pyperclip.paste() or ""
    except Exception:
        return ""


def type_text(text, press_enter=False):
    with _type_lock:
        old = None
        try:
            old = pyperclip.paste()
        except Exception:
            pass
        pyperclip.copy(text)
        time.sleep(0.05)
        press_combo([VK['ctrl'], ord('V')])
        time.sleep(0.12)
        if press_enter:
            tap_key(VK['enter'])
            time.sleep(0.05)
        if old is not None:
            try:
                pyperclip.copy(old)
            except Exception:
                pass


def set_clipboard(text):
    try:
        pyperclip.copy(str(text or '')[:50000])
        return True
    except Exception:
        return False


def run_cmd(cmd, timeout=20):
    """Выполнить команду в cmd.exe и вернуть вывод (терминал с телефона)."""
    cmd = (cmd or '').strip()
    if not cmd:
        return ''
    try:
        p = subprocess.Popen(
            ['cmd.exe', '/c', cmd],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            stdin=subprocess.DEVNULL,
            creationflags=CREATE_NO_WINDOW,
            cwd=os.path.expanduser('~')
        )
        out, _ = p.communicate(timeout=timeout)
        return out.decode('cp866', 'replace')[:80000]
    except subprocess.TimeoutExpired:
        try:
            p.kill()
        except Exception:
            pass
        return '[таймаут %d сек — команда убита]\n' % timeout
    except Exception as e:
        return '[ошибка] %s' % e


def send_wol(mac):
    """Wake-on-LAN: магический пакет на MAC-адрес."""
    mac = re.sub(r'[^0-9A-Fa-f]', '', str(mac or ''))
    if len(mac) != 12:
        return False
    try:
        data = bytes.fromhex('FF' * 6 + mac * 16)
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        s.sendto(data, ('255.255.255.255', 9))
        s.sendto(data, ('255.255.255.255', 7))
        s.close()
        return True
    except Exception as e:
        print('[wol]', e)
        return False


# ---------- Питание и прочее ----------
def _run(args):
    try:
        subprocess.Popen(args, creationflags=CREATE_NO_WINDOW)
    except Exception as e:
        print("[ошибка запуска]", args, e)


def power(cmd):
    if cmd == 'lock':
        user32.LockWorkStation()
    elif cmd == 'sleep':
        ctypes.windll.powrprof.SetSuspendState(0, 0, 0)
    elif cmd == 'monitor_off':
        user32.PostMessageW(0xFFFF, 0x0112, 0xF170, 2)  # WM_SYSCOMMAND / SC_MONITORPOWER
    elif cmd == 'shutdown':
        _run(['shutdown', '/s', '/t', '30'])
    elif cmd == 'restart':
        _run(['shutdown', '/r', '/t', '30'])
    elif cmd == 'cancel':
        _run(['shutdown', '/a'])


def open_url(url):
    url = (url or '').strip()
    if not url:
        return
    if '://' not in url:
        url = 'https://' + url
    if url.split('://', 1)[0].lower() in ('http', 'https'):
        webbrowser.open(url)


# ======================================================================
#  ГРОМКОСТЬ (pycaw; запасной вариант — клавиши)
#  Все COM-вызовы идут в одном выделенном потоке.
# ======================================================================
_tls = threading.local()


def _sys_init():
    try:
        import comtypes
        comtypes.CoInitialize()
    except Exception:
        pass


sys_pool = ThreadPoolExecutor(max_workers=1, initializer=_sys_init)


def _vol_iface():
    v = getattr(_tls, 'vol', None)
    if v is None:
        dev = AudioUtilities.GetSpeakers()
        if hasattr(dev, 'EndpointVolume'):          # новые версии pycaw
            v = dev.EndpointVolume
        else:                                        # старые (наш вариант)
            iface = dev.Activate(IAudioEndpointVolume._iid_, CLSCTX_ALL, None)
            v = ctypes.cast(iface, ctypes.POINTER(IAudioEndpointVolume))
        _tls.vol = v
    return v


def get_audio_state():
    if not HAVE_PYCAW:
        return {}
    try:
        v = _vol_iface()
        return {'volume': int(round(v.GetMasterVolumeLevelScalar() * 100)), 'muted': bool(v.GetMute())}
    except Exception:
        _tls.vol = None
        return {}


def set_volume(pct):
    pct = max(0, min(100, int(pct)))
    if HAVE_PYCAW:
        try:
            _vol_iface().SetMasterVolumeLevelScalar(pct / 100.0, None)
            if pct > 0 and get_audio_state().get('muted'):
                _vol_iface().SetMute(0, None)
            return
        except Exception:
            _tls.vol = None
    for _ in range(50):
        tap_key(VK['vdown'])
    for _ in range(pct // 2):
        tap_key(VK['vup'])


def toggle_mute():
    if HAVE_PYCAW:
        try:
            v = _vol_iface()
            v.SetMute(0 if v.GetMute() else 1, None)
            return
        except Exception:
            _tls.vol = None
    tap_key(VK['mute'])


# ======================================================================
#  ЯРКОСТЬ: DDC/CI (обычные мониторы) -> WMI (ноутбуки) -> программная
# ======================================================================
class PHYSICAL_MONITOR(ctypes.Structure):
    _pack_ = 1
    _fields_ = [('hPhysicalMonitor', wintypes.HANDLE),
                ('szPhysicalMonitorDescription', wintypes.WCHAR * 128)]


def _ddc_open():
    dxva2 = ctypes.windll.dxva2
    dxva2.GetNumberOfPhysicalMonitorsFromHMONITOR.argtypes = [wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD)]
    dxva2.GetPhysicalMonitorsFromHMONITOR.argtypes = [wintypes.HANDLE, wintypes.DWORD, ctypes.POINTER(PHYSICAL_MONITOR)]
    dxva2.DestroyPhysicalMonitors.argtypes = [wintypes.DWORD, ctypes.POINTER(PHYSICAL_MONITOR)]
    dxva2.GetMonitorBrightness.argtypes = [wintypes.HANDLE] + [ctypes.POINTER(wintypes.DWORD)] * 3
    dxva2.SetMonitorBrightness.argtypes = [wintypes.HANDLE, wintypes.DWORD]
    hmon = user32.MonitorFromWindow(user32.GetDesktopWindow(), 1)  # основной монитор
    n = wintypes.DWORD(0)
    if not dxva2.GetNumberOfPhysicalMonitorsFromHMONITOR(hmon, ctypes.byref(n)) or n.value == 0:
        return None
    arr = (PHYSICAL_MONITOR * n.value)()
    if not dxva2.GetPhysicalMonitorsFromHMONITOR(hmon, n.value, arr):
        return None
    return dxva2, arr, n.value


def ddc_get():
    """-> (процент, (min, max)) или None"""
    try:
        got = _ddc_open()
        if not got:
            return None
        dxva2, arr, n = got
        try:
            mn, cur, mx = wintypes.DWORD(), wintypes.DWORD(), wintypes.DWORD()
            ok = dxva2.GetMonitorBrightness(arr[0].hPhysicalMonitor, ctypes.byref(mn), ctypes.byref(cur), ctypes.byref(mx))
            if not ok or mx.value <= mn.value:
                return None
            return (cur.value - mn.value) * 100 // (mx.value - mn.value), (mn.value, mx.value)
        finally:
            dxva2.DestroyPhysicalMonitors(n, arr)
    except Exception:
        return None


def ddc_set(pct, rng):
    got = _ddc_open()
    if not got:
        return
    dxva2, arr, n = got
    try:
        raw = rng[0] + pct * (rng[1] - rng[0]) // 100
        dxva2.SetMonitorBrightness(arr[0].hPhysicalMonitor, raw)
    finally:
        dxva2.DestroyPhysicalMonitors(n, arr)


def _ps(cmd, timeout=10):
    p = None
    try:
        p = subprocess.Popen(['powershell', '-NoProfile', '-NonInteractive', '-ExecutionPolicy', 'Bypass', '-Command', cmd],
                             stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             creationflags=CREATE_NO_WINDOW)
        out, _ = p.communicate(timeout=timeout)
        return out.decode('utf-8', 'ignore').strip()
    except Exception:
        try:
            p.kill()
        except Exception:
            pass
        return ''


def wmi_get():
    out = _ps('(Get-WmiObject -Namespace root/WMI -Class WmiMonitorBrightness -ErrorAction SilentlyContinue '
              '| Select-Object -First 1).CurrentBrightness')
    return int(out) if out.isdigit() else None


def wmi_set(pct):
    _ps('(Get-WmiObject -Namespace root/WMI -Class WmiMonitorBrightnessMethods -ErrorAction SilentlyContinue '
        '| Select-Object -First 1).WmiSetBrightness(1,%d)' % pct)


def gamma_set(pct):
    """Программное затемнение (если монитор не поддерживает DDC/CI)."""
    f = 0.4 + 0.6 * pct / 100.0
    ramp = ((ctypes.c_ushort * 256) * 3)()
    for i in range(256):
        v = min(65535, int(i * 256 * f))
        ramp[0][i] = ramp[1][i] = ramp[2][i] = v
    hdc = user32.GetDC(None)
    try:
        ctypes.windll.gdi32.SetDeviceGammaRamp.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        ctypes.windll.gdi32.SetDeviceGammaRamp(hdc, ctypes.byref(ramp))
    finally:
        user32.ReleaseDC(None, hdc)


class Brightness:
    """Яркость. Установка идёт в фоне, лишние промежуточные значения отбрасываются."""

    def __init__(self):
        self.mode = None
        self.value = None
        self._range = (0, 100)
        self._pending = None
        self._ev = threading.Event()
        threading.Thread(target=self._worker, daemon=True).start()
        threading.Thread(target=self._detect, daemon=True).start()

    def _detect(self):
        r = ddc_get()
        if r is not None:
            self.value, self._range = r
            self.mode = 'DDC/CI'
            return
        v = wmi_get()
        if v is not None:
            self.value = v
            self.mode = 'WMI'
            return
        self.value = 100
        self.mode = 'программная'

    def request(self, pct):
        self._pending = max(0, min(100, int(pct)))
        self._ev.set()

    def _worker(self):
        while True:
            self._ev.wait()
            self._ev.clear()
            pct, self._pending = self._pending, None
            if pct is None or self.mode is None:
                continue
            try:
                if self.mode == 'DDC/CI':
                    ddc_set(pct, self._range)
                elif self.mode == 'WMI':
                    wmi_set(pct)
                else:
                    gamma_set(pct)
                self.value = pct
            except Exception as e:
                print('[яркость]', e)


brightness = Brightness()


@atexit.register
def _restore_gamma():
    if brightness.mode == 'программная' and brightness.value not in (None, 100):
        try:
            gamma_set(100)
        except Exception:
            pass


# ======================================================================
#  ДОП. ВОЗМОЖНОСТИ: «не засыпать», монитор системы, процессы, ярлыки, громкость приложений
# ======================================================================
START_TIME = time.time()
conns = {'ctl': {}, 'screen': {}, 'audio': {}}      # кто сейчас подключён (для launcher.py)


def human(n):
    n = float(n)
    for u in ('Б', 'КБ', 'МБ', 'ГБ', 'ТБ'):
        if n < 1024 or u == 'ТБ':
            return ('%d %s' % (n, u)) if u == 'Б' else ('%.1f %s' % (n, u))
        n /= 1024.0


class KeepAwake:
    """Не даёт ПК уснуть и погасить экран (удобно для фильмов)."""

    def __init__(self):
        self.on = False
        self._stop = threading.Event()

    def set(self, on):
        if on and not self.on:
            self.on = True
            self._stop = threading.Event()
            threading.Thread(target=self._run, args=(self._stop,), daemon=True).start()
        elif not on and self.on:
            self.on = False
            self._stop.set()

    @staticmethod
    def _run(stop):
        k = ctypes.windll.kernel32
        k.SetThreadExecutionState.argtypes = [wintypes.DWORD]
        k.SetThreadExecutionState(0x80000003)       # CONTINUOUS | SYSTEM_REQUIRED | DISPLAY_REQUIRED
        stop.wait()
        k.SetThreadExecutionState(0x80000000)


keepawake = KeepAwake()

DEFAULT_SHORTCUTS = [
    {'name': 'Блокнот', 'cmd': 'notepad.exe', 'args': ''},
    {'name': 'Калькулятор', 'cmd': 'calc.exe', 'args': ''},
    {'name': 'Проводник', 'cmd': 'explorer.exe', 'args': ''},
    {'name': 'Paint', 'cmd': 'mspaint.exe', 'args': ''},
    {'name': 'Панель управления', 'cmd': 'control.exe', 'args': ''},
    {'name': 'Командная строка', 'cmd': 'cmd.exe', 'args': ''},
]


def load_shortcuts():
    d = _load_json(SHORTCUTS_FILE, None)
    return d if isinstance(d, list) and d else DEFAULT_SHORTCUTS


def run_shortcut(item):
    cmd = str(item.get('cmd') or '').strip()
    args = str(item.get('args') or '').strip()
    if not cmd:
        return
    try:
        if not args and ('://' in cmd or os.path.exists(cmd)):
            os.startfile(cmd)
        else:
            subprocess.Popen(('"%s" %s' % (cmd, args)) if os.path.exists(cmd) else ('%s %s' % (cmd, args)), shell=True)
    except Exception as e:
        print('[ярлык]', cmd, e)


_net_prev = [None]
_proc_cache = {}
_CRITICAL = {'system', 'system idle process', 'csrss.exe', 'wininit.exe', 'winlogon.exe', 'services.exe',
             'lsass.exe', 'smss.exe'}


def sysinfo(sort='cpu'):
    if psutil is None:
        return {'error': 'Нужен пакет psutil (pip install psutil==5.9.5)'}
    cpu = psutil.cpu_percent(interval=None)
    vm = psutil.virtual_memory()
    now = time.time()
    nio = psutil.net_io_counters()
    up = down = 0.0
    prev = _net_prev[0]
    if prev:
        dt = max(0.1, now - prev[0])
        down = (nio.bytes_recv - prev[1]) / dt
        up = (nio.bytes_sent - prev[2]) / dt
    _net_prev[0] = (now, nio.bytes_recv, nio.bytes_sent)
    disks = []
    try:
        for part in psutil.disk_partitions(all=False):
            if 'cdrom' in part.opts or not part.fstype:
                continue
            try:
                u = psutil.disk_usage(part.mountpoint)
                disks.append({'name': part.mountpoint[:2], 'used': u.used, 'total': u.total})
            except Exception:
                pass
    except Exception:
        pass
    battery = None
    try:
        b = psutil.sensors_battery()
        if b:
            battery = {'pct': int(b.percent), 'plugged': bool(b.power_plugged)}
    except Exception:
        pass
    ncpu = psutil.cpu_count() or 1
    procs, alive = [], set()
    for p in psutil.process_iter():
        try:
            pid = p.pid
            if pid == 0:
                continue
            alive.add(pid)
            c = _proc_cache.get(pid)
            if c is None:
                c = _proc_cache[pid] = p
                c.cpu_percent(None)
                pc = 0.0
            else:
                pc = c.cpu_percent(None) / ncpu
            procs.append({'pid': pid, 'name': c.name(), 'cpu': round(pc, 1), 'mem': c.memory_info().rss})
        except Exception:
            continue
    for pid in list(_proc_cache):
        if pid not in alive:
            _proc_cache.pop(pid, None)
    procs.sort(key=lambda x: x['mem'] if sort == 'mem' else x['cpu'], reverse=True)
    return {'cpu': cpu, 'ram': {'used': vm.total - vm.available, 'total': vm.total}, 'up': up, 'down': down,
            'disks': disks, 'battery': battery, 'uptime': int(now - psutil.boot_time()), 'procs': procs[:30]}


def kill_process(pid):
    if psutil is None:
        return 'Нужен пакет psutil'
    try:
        p = psutil.Process(pid)
        name = p.name()
        if pid in (0, 4, os.getpid()) or name.lower() in _CRITICAL:
            return 'Этот процесс завершать нельзя'
        p.terminate()
        return 'Процесс «%s» завершён' % name
    except Exception as e:
        return 'Не удалось завершить: %s' % e


def list_sessions():
    """Громкость отдельных приложений (микшер Windows). Вызывается в COM-потоке."""
    if not HAVE_PYCAW:
        return []
    out = []
    try:
        for s in AudioUtilities.GetAllSessions():
            if s.Process is None:
                continue
            v = s.SimpleAudioVolume
            out.append({'pid': s.ProcessId, 'name': s.Process.name().replace('.exe', ''),
                        'vol': int(round(v.GetMasterVolume() * 100)), 'muted': bool(v.GetMute())})
    except Exception:
        pass
    return out


def set_session_volume(pid, value):
    if not HAVE_PYCAW:
        return
    try:
        for s in AudioUtilities.GetAllSessions():
            if s.ProcessId == pid:
                v = s.SimpleAudioVolume
                v.SetMasterVolume(max(0, min(100, int(value))) / 100.0, None)
                if int(value) > 0:
                    v.SetMute(0, None)
    except Exception:
        pass


def collect_status():
    a = get_audio_state()
    return {'t': 'status', 'title': active_title(), 'vol': a.get('volume'), 'muted': a.get('muted'),
            'bri': brightness.value, 'bri_mode': brightness.mode, 'awake': keepawake.on}


# ======================================================================
#  ТРАНСЛЯЦИЯ ЭКРАНА
#  Один поток захвата (mss привязан к потоку), кадры уходят по WebSocket,
#  следующий кадр — только после подтверждения предыдущего (нет очереди = нет лага).
# ======================================================================
PRESETS = {
    'fast':     {'width': 640,  'quality': 40, 'fps': 30},
    'balanced': {'width': 960,  'quality': 55, 'fps': 30},
    'quality':  {'width': 1280, 'quality': 72, 'fps': 24},
    'hd':       {'width': 1600, 'quality': 70, 'fps': 20},
    'native':   {'width': 4096, 'quality': 80, 'fps': 12},   # без уменьшения
}
screen_pool = ThreadPoolExecutor(max_workers=1)
_scr = threading.local()


def grab_frame(mon_idx, width, quality, last_key):
    sct = getattr(_scr, 'sct', None)
    if sct is None:
        sct = _scr.sct = mss.mss()
    mon = MONITORS[mon_idx]
    shot = sct.grab({'left': mon['left'], 'top': mon['top'], 'width': mon['width'], 'height': mon['height']})
    img = Image.frombuffer('RGB', shot.size, shot.bgra, 'raw', 'BGRX', 0, 1)
    sw, sh = shot.size
    if width < sw:
        step = sw // width
        if step >= 2 and hasattr(img, 'reduce'):
            img = img.reduce(step)                  # быстрое целочисленное уменьшение
        h = int(sh * width / sw)
        if img.size != (width, h):
            img = img.resize((width, h), Image.BILINEAR)
    cx, cy = cursor_pos()
    px = int((cx - mon['left']) * img.width / mon['width'])
    py = int((cy - mon['top']) * img.height / mon['height'])
    key = (mon_idx, img.width, zlib.adler32(img.tobytes()), px, py)
    if key == last_key:
        return key, None, None                      # экран не изменился — кадр не шлём
    if 0 <= px < img.width and 0 <= py < img.height:
        k = max(1.0, img.width / 960.0)
        pts = [(0, 0), (0, 17), (4, 13), (8, 20), (11, 19), (7, 12), (12, 12)]
        ImageDraw.Draw(img).polygon([(px + x * k, py + y * k) for x, y in pts],
                                    fill=(255, 255, 255), outline=(0, 0, 0))
    buf = io.BytesIO()
    img.save(buf, 'JPEG', quality=quality, subsampling=2)
    cur = (max(0.0, min(1.0, (cx - mon['left']) / float(mon['width']))),
           max(0.0, min(1.0, (cy - mon['top']) / float(mon['height']))))
    return key, buf.getvalue(), cur


# ======================================================================
#  ЗВУК ПК -> ТЕЛЕФОН (WASAPI loopback через PyAudioWPatch)
# ======================================================================
def _downmix_to_stereo(data, ch):
    a = array.array('h')
    a.frombytes(data)
    n = len(a) // ch
    a = a[:n * ch]
    out = array.array('h', bytes(4 * n))
    out[0::2] = a[0::ch]
    out[1::2] = a[1::ch]
    return out.tobytes()


class AudioHub:
    """Один захват звука на всех слушателей. Запускается при первом клиенте, останавливается при последнем."""

    def __init__(self):
        self.clients = {}        # asyncio.Queue -> event loop
        self.lock = threading.Lock()
        self.thread = None
        self.running = False
        self.info = None
        self.error = None

    def add(self, loop, q):
        with self.lock:
            self.clients[q] = loop
            if not (self.thread and self.thread.is_alive()):
                self.error = None
                self.info = None
                self.running = True
                self.thread = threading.Thread(target=self._run, daemon=True)
                self.thread.start()

    def remove(self, q):
        with self.lock:
            self.clients.pop(q, None)
            if not self.clients:
                self.running = False

    @staticmethod
    def _put(q, data):
        if q.full():
            try:
                q.get_nowait()
            except Exception:
                pass
        q.put_nowait(data)

    def _publish(self, data):
        for q, loop in list(self.clients.items()):
            try:
                loop.call_soon_threadsafe(self._put, q, data)
            except Exception:
                pass

    def _run(self):
        try:
            import pyaudiowpatch as pyaudio
        except Exception as e:
            self.error = 'Не установлен PyAudioWPatch (см. requirements.txt)'
            print('[ЗВУК] Ошибка импорта:', e)
            return
        p = None
        stream = None
        try:
            p = pyaudio.PyAudio()
            wasapi = p.get_host_api_info_by_type(pyaudio.paWASAPI)
            dev = p.get_device_info_by_index(wasapi['defaultOutputDevice'])
            if not dev.get('isLoopbackDevice'):
                for lb in p.get_loopback_device_info_generator():
                    if dev['name'] in lb['name']:
                        dev = lb
                        break
                else:
                    raise RuntimeError('loopback-устройство для колонок не найдено')
            ch = int(dev['maxInputChannels'])
            rate = int(dev['defaultSampleRate'])
            print(f'[ЗВУК] Запуск захвата: {rate} Гц, {ch} каналов')

            def cb(in_data, frame_count, time_info, status):
                data = _downmix_to_stereo(in_data, ch) if ch > 2 else in_data
                self._publish(data)
                return (None, pyaudio.paContinue)

            stream = p.open(format=pyaudio.paInt16, channels=ch, rate=rate, input=True,
                            frames_per_buffer=int(rate * 0.02), input_device_index=dev['index'],
                            stream_callback=cb)
            self.info = {'rate': rate, 'channels': 1 if ch == 1 else 2}
            while self.running:
                time.sleep(0.2)
        except Exception as e:
            self.error = 'Не удалось захватить звук: %s' % e
            print('[ЗВУК] Ошибка:', e)
        finally:
            try:
                if stream: stream.stop_stream(); stream.close()
            except Exception: pass
            try:
                if p: p.terminate()
            except Exception: pass


hub = AudioHub()

# ======================================================================
#  FASTAPI
# ======================================================================
app = FastAPI()
TOKEN = hashlib.sha256(('pcremote|' + PIN).encode('utf-8')).hexdigest()
_fails = {}


def authed(cookies):
    return (not PIN) or hmac.compare_digest(str(cookies.get('auth', '')), TOKEN)


async def ws_guard(ws):
    if not authed(ws.cookies):
        await ws.close(code=4401)
        return False
    return True


@app.get('/')
async def index(request: Request):
    page = INDEX_HTML if authed(request.cookies) else LOGIN_HTML
    return HTMLResponse(page, headers={'Cache-Control': 'no-store'})


@app.get('/ping')
async def ping(request: Request):
    return JSONResponse({'ok': authed(request.cookies)}, status_code=200 if authed(request.cookies) else 401)


@app.post('/login')
async def login(request: Request):
    ip = request.client.host if request.client else '?'
    fails, until = _fails.get(ip, (0, 0.0))
    if until > time.time():
        return JSONResponse({'ok': False, 'wait': int(until - time.time()) + 1}, status_code=429)
    try:
        pin = str((await request.json()).get('pin', ''))
    except Exception:
        pin = ''
    if hmac.compare_digest(pin.encode('utf-8'), PIN.encode('utf-8')):
        _fails.pop(ip, None)
        resp = JSONResponse({'ok': True})
        resp.set_cookie('auth', TOKEN, max_age=60 * 60 * 24 * 90, httponly=True, samesite='lax')
        return resp
    fails += 1
    _fails[ip] = (0, time.time() + 60) if fails >= 5 else (fails, 0.0)
    return JSONResponse({'ok': False}, status_code=401)


# ---------------------------- Управление ----------------------------
async def push_status(ws, loop):
    await ws.send_text(json.dumps(await loop.run_in_executor(sys_pool, collect_status)))


async def status_loop(ws):
    loop = asyncio.get_event_loop()
    last = None
    try:
        while True:
            st = await loop.run_in_executor(sys_pool, collect_status)
            if st != last:
                last = st
                await ws.send_text(json.dumps(st))
            await asyncio.sleep(1.5)
    except Exception:
        return


async def handle(msg, ws, loop):
    a = msg.get('action')
    if a == 'move':
        mouse_event(MOUSEEVENTF_MOVE, int(msg['dx']), int(msg['dy']))
    elif a == 'move_abs':
        m = MONITORS[state['monitor']]
        fx = max(0.0, min(1.0, float(msg['x'])))
        fy = max(0.0, min(1.0, float(msg['y'])))
        user32.SetCursorPos(m['left'] + min(m['width'] - 1, int(fx * m['width'])),
                            m['top'] + min(m['height'] - 1, int(fy * m['height'])))
    elif a == 'click':
        click(msg.get('button', 'left'))
    elif a == 'mousedown':
        state['drag'] = True
        mouse_event(MOUSEEVENTF_LEFTDOWN)
    elif a == 'mouseup':
        state['drag'] = False
        mouse_event(MOUSEEVENTF_LEFTUP)
    elif a == 'scroll':
        mouse_event(MOUSEEVENTF_WHEEL, 0, 0, max(-1200, min(1200, int(msg['delta']))))
    elif a == 'type':
        await loop.run_in_executor(None, type_text, str(msg.get('text', ''))[:5000], bool(msg.get('enter')))
    elif a == 'key':
        vk = resolve_vk(msg.get('key'))
        if vk:
            tap_key(vk)
    elif a == 'keydown':
        vk = resolve_vk(msg.get('key'))
        if vk:
            key_down(vk)
    elif a == 'keyup':
        vk = resolve_vk(msg.get('key'))
        if vk:
            key_up(vk)
    elif a == 'combo':
        names = msg.get('keys') or [msg.get('key1'), msg.get('key2')]
        vks = [resolve_vk(n) for n in names]
        if vks and all(vks):
            press_combo(vks)
    elif a == 'volume':
        await loop.run_in_executor(sys_pool, set_volume, msg['value'])
        await push_status(ws, loop)
    elif a == 'mute_toggle':
        await loop.run_in_executor(sys_pool, toggle_mute)
        await push_status(ws, loop)
    elif a == 'brightness':
        brightness.request(msg['value'])
    elif a == 'power':
        await loop.run_in_executor(None, power, msg.get('cmd'))
    elif a == 'open_url':
        await loop.run_in_executor(None, open_url, msg.get('url'))
    elif a == 'get_clipboard':
        text = await loop.run_in_executor(None, safe_paste)
        await ws.send_text(json.dumps({'t': 'clipboard', 'text': text[:20000]}))
    elif a == 'set_clipboard':
        ok = await loop.run_in_executor(None, set_clipboard, str(msg.get('text', '')))
        await ws.send_text(json.dumps({'t': 'toast', 'msg': 'В буфер ПК записано' if ok else 'Не удалось записать в буфер'}))
    elif a == 'cmd':
        out = await loop.run_in_executor(None, run_cmd, str(msg.get('cmd', ''))[:4000], int(msg.get('timeout', 20)))
        await ws.send_text(json.dumps({'t': 'cmd_out', 'text': out}))
    elif a == 'wol':
        ok = await loop.run_in_executor(None, send_wol, msg.get('mac', ''))
        await ws.send_text(json.dumps({'t': 'toast', 'msg': 'Wake-on-LAN отправлен' if ok else 'Неверный MAC (нужен 12 hex-символов)'}))
    elif a == 'sysinfo':
        info = await loop.run_in_executor(None, sysinfo, msg.get('sort', 'cpu'))
        await ws.send_text(json.dumps(dict(info, t='sysinfo')))
    elif a == 'kill':
        res = await loop.run_in_executor(None, kill_process, int(msg['pid']))
        await ws.send_text(json.dumps({'t': 'toast', 'msg': res}))
    elif a == 'keep_awake':
        keepawake.set(bool(msg.get('on')))
        await push_status(ws, loop)
    elif a == 'shutdown_in':
        _run(['shutdown', '/s', '/t', str(max(1, min(720, int(msg.get('minutes', 30)))) * 60)])
    elif a == 'get_shortcuts':
        await ws.send_text(json.dumps({'t': 'shortcuts', 'items': [str(s.get('name', '?')) for s in load_shortcuts()]}))
    elif a == 'run_shortcut':
        items = load_shortcuts()
        i = int(msg.get('index', -1))
        if 0 <= i < len(items):
            await loop.run_in_executor(None, run_shortcut, items[i])
    elif a == 'sessions':
        items = await loop.run_in_executor(sys_pool, list_sessions)
        await ws.send_text(json.dumps({'t': 'sessions', 'items': items}))
    elif a == 'session_vol':
        await loop.run_in_executor(sys_pool, set_session_volume, int(msg['pid']), msg.get('value', 0))


@app.websocket('/ws')
async def ws_control(ws: WebSocket):
    if not await ws_guard(ws):
        return
    await ws.accept()
    conns['ctl'][id(ws)] = ws.client.host if ws.client else '?'
    loop = asyncio.get_event_loop()
    status_task = asyncio.ensure_future(status_loop(ws))
    try:
        while True:
            raw = await ws.receive_text()
            try:
                msg = json.loads(raw)
            except ValueError:
                continue
            try:
                await handle(msg, ws, loop)
            except Exception as e:
                print('[ошибка команды]', msg.get('action'), e)
    except Exception:
        print('Телефон отключился.')
    finally:
        status_task.cancel()
        conns['ctl'].pop(id(ws), None)
        if state['drag']:                 # не оставляем зажатую кнопку мыши
            state['drag'] = False
            mouse_event(MOUSEEVENTF_LEFTUP)


@app.post('/__shutdown')
async def shutdown(request: Request):
    """Корректная остановка из launcher.py (только с самого ПК)."""
    if not request.client or request.client.host not in ('127.0.0.1', '::1'):
        return JSONResponse({'ok': False}, status_code=403)

    def _bye():
        _restore_gamma()
        os._exit(0)
    threading.Timer(0.3, _bye).start()
    return JSONResponse({'ok': True})


# ---------------------------- Файловый менеджер ----------------------------
FS_TREES = [os.environ.get('SystemRoot', 'C:\\Windows'), os.environ.get('ProgramFiles', 'C:\\Program Files'),
            os.environ.get('ProgramFiles(x86)', 'C:\\Program Files (x86)')]
MIME = {'.mp4': 'video/mp4', '.m4v': 'video/mp4', '.mov': 'video/quicktime', '.webm': 'video/webm',
        '.mp3': 'audio/mpeg', '.m4a': 'audio/mp4', '.wav': 'audio/wav', '.ogg': 'audio/ogg', '.flac': 'audio/flac',
        '.jpg': 'image/jpeg', '.jpeg': 'image/jpeg', '.png': 'image/png', '.gif': 'image/gif', '.webp': 'image/webp',
        '.pdf': 'application/pdf', '.txt': 'text/plain; charset=utf-8', '.log': 'text/plain; charset=utf-8',
        '.md': 'text/plain; charset=utf-8', '.json': 'text/plain; charset=utf-8', '.csv': 'text/plain; charset=utf-8',
        '.xml': 'text/plain; charset=utf-8', '.ini': 'text/plain; charset=utf-8'}


def fs_clean(p):
    p = str(p or '').strip().strip('"')
    return os.path.abspath(p) if p else ''


def _norm(p):
    return os.path.normcase(os.path.abspath(p)).rstrip('\\')


def fs_in_system(p):
    n = _norm(p)
    return any(n == _norm(b) or n.startswith(_norm(b) + '\\') for b in FS_TREES if b)


def fs_is_core(p):
    """Корень диска, домашняя папка и системные каталоги нельзя удалять и переименовывать."""
    n = _norm(p)
    return len(os.path.splitdrive(n)[1]) == 0 or n == _norm(os.path.expanduser('~')) or fs_in_system(p)


def safe_name(name):
    n = re.sub(r'[<>:"/\\|?*\x00-\x1f]', '_', os.path.basename(str(name or '').replace('/', '\\')))
    return n.strip(' .')


def unique_path(path):
    base, ext = os.path.splitext(path)
    cand, i = path, 1
    while os.path.exists(cand):
        cand = '%s (%d)%s' % (base, i, ext)
        i += 1
    return cand


def fs_drives():
    k = ctypes.windll.kernel32
    k.SetErrorMode(0x0001)                  # не показывать окно «вставьте диск»
    mask = k.GetLogicalDrives()
    names = {2: 'Съёмный диск', 3: 'Локальный диск', 4: 'Сетевой диск', 5: 'CD/DVD'}
    out = []
    for i in range(26):
        if not mask & (1 << i):
            continue
        root = chr(65 + i) + ':\\'
        t = k.GetDriveTypeW(root)
        meta = ''
        if t in (2, 3):
            try:
                u = shutil.disk_usage(root)
                meta = 'свободно %s из %s' % (human(u.free), human(u.total))
            except Exception:
                pass
        out.append({'name': '%s (%s)' % (names.get(t, 'Диск'), root[:2]), 'path': root, 'kind': 'drive', 'meta': meta})
    return out


def fs_places():
    home = os.path.expanduser('~')
    out = []
    for n, label in (('Desktop', 'Рабочий стол'), ('Downloads', 'Загрузки'), ('Documents', 'Документы'),
                     ('Pictures', 'Изображения'), ('Videos', 'Видео'), ('Music', 'Музыка')):
        p = os.path.join(home, n)
        if os.path.isdir(p):
            out.append({'name': label, 'path': p, 'kind': 'place', 'meta': ''})
    return out


def fs_list(path, hidden):
    if not path:
        return {'path': '', 'parent': None, 'readonly': FILES_READONLY, 'items': fs_places() + fs_drives()}
    if not os.path.isdir(path):
        return {'error': 'Папка недоступна'}
    items = []
    try:
        with os.scandir(path) as it:
            for e in it:
                try:
                    st = e.stat()
                    if not hidden and getattr(st, 'st_file_attributes', 0) & 0x6:     # скрытые и системные
                        continue
                    is_dir = e.is_dir()
                    items.append({'name': e.name, 'dir': is_dir, 'size': 0 if is_dir else st.st_size, 'mtime': int(st.st_mtime)})
                except OSError:
                    continue
                if len(items) >= 4000:
                    break
    except PermissionError:
        return {'error': 'Нет доступа к папке'}
    except OSError as e:
        return {'error': str(e)}
    root = len(os.path.splitdrive(_norm(path))[1]) == 0
    return {'path': path, 'parent': '' if root else os.path.dirname(path.rstrip('\\')), 'readonly': FILES_READONLY,
            'items': items}


def parse_range(header, size):
    m = re.match(r'bytes=(\d*)-(\d*)$', (header or '').strip())
    if not m or (m.group(1) == '' and m.group(2) == ''):
        return None
    s, e = m.group(1), m.group(2)
    if s == '':
        start, end = max(0, size - int(e)), size - 1
    else:
        start, end = int(s), (min(size - 1, int(e)) if e else size - 1)
    if start > end or start >= size:
        return 'bad'
    return start, end


def ranged_response(path, request, download):
    """Отдача файла с поддержкой Range — без этого Safari не умеет перематывать и проигрывать видео."""
    size = os.path.getsize(path)
    ext = os.path.splitext(path)[1].lower()
    ctype = MIME.get(ext) or mimetypes.guess_type(path)[0] or 'application/octet-stream'
    rng = parse_range(request.headers.get('range'), size)
    if rng == 'bad':
        return Response(status_code=416, headers={'Content-Range': 'bytes */%d' % size})
    start, end = rng if rng else (0, size - 1)
    length = end - start + 1 if size else 0

    def gen():
        with open(path, 'rb') as f:
            f.seek(start)
            left = length
            while left > 0:
                chunk = f.read(min(256 * 1024, left))
                if not chunk:
                    break
                left -= len(chunk)
                yield chunk

    name = os.path.basename(path)
    headers = {'Accept-Ranges': 'bytes', 'Content-Length': str(length),
               'Content-Disposition': "%s; filename*=UTF-8''%s" % ('attachment' if download else 'inline', quote(name))}
    if rng:
        headers['Content-Range'] = 'bytes %d-%d/%d' % (start, end, size)
    return StreamingResponse(gen(), status_code=206 if rng else 200, media_type=ctype, headers=headers)


def make_thumb(path, size=160):
    try:
        if os.path.getsize(path) > 60 * 1024 * 1024:
            return None
        im = Image.open(path)
        try:
            im.draft('RGB', (size * 2, size * 2))
        except Exception:
            pass
        try:
            im = ImageOps.exif_transpose(im)
        except Exception:
            pass
        im = im.convert('RGB')
        im.thumbnail((size, size))
        buf = io.BytesIO()
        im.save(buf, 'JPEG', quality=70)
        return buf.getvalue()
    except Exception:
        return None


def recycle(path):
    """Удаление в корзину через PowerShell/VisualBasic (работает на Windows 7)."""
    ps = ("Add-Type -AssemblyName Microsoft.VisualBasic; $p=$env:PCR_PATH; "
          "if(Test-Path -LiteralPath $p -PathType Container){[Microsoft.VisualBasic.FileIO.FileSystem]::DeleteDirectory($p,'OnlyErrorDialogs','SendToRecycleBin')}"
          "else{[Microsoft.VisualBasic.FileIO.FileSystem]::DeleteFile($p,'OnlyErrorDialogs','SendToRecycleBin')}")
    p = subprocess.Popen(['powershell', '-NoProfile', '-NonInteractive', '-ExecutionPolicy', 'Bypass', '-Command', ps],
                         env=dict(os.environ, PCR_PATH=path), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, creationflags=CREATE_NO_WINDOW)
    p.communicate(timeout=120)
    return not os.path.exists(path)


def fs_do(op, path, name):
    if op in ('mkdir', 'rename', 'delete') and FILES_READONLY:
        return {'ok': False, 'error': 'Включён режим «только чтение»'}
    try:
        if op == 'open':
            os.startfile(path)
            return {'ok': True, 'msg': 'Открыто на ПК'}
        if op == 'reveal':
            subprocess.Popen('explorer /select,"%s"' % path)
            return {'ok': True, 'msg': 'Показано в проводнике'}
        if op == 'mkdir':
            n = safe_name(name)
            if not n or fs_in_system(path):
                return {'ok': False, 'error': 'Сюда создавать папки нельзя'}
            os.makedirs(os.path.join(path, n))
            return {'ok': True, 'msg': 'Папка создана'}
        if op == 'rename':
            n = safe_name(name)
            if not n or fs_is_core(path):
                return {'ok': False, 'error': 'Переименовать нельзя'}
            os.rename(path, os.path.join(os.path.dirname(path), n))
            return {'ok': True, 'msg': 'Переименовано'}
        if op == 'delete':
            if fs_is_core(path):
                return {'ok': False, 'error': 'Системные папки удалять нельзя'}
            ok = recycle(path)
            return {'ok': ok, 'msg': 'Перемещено в корзину', 'error': 'Не удалось удалить'}
    except Exception as e:
        return {'ok': False, 'error': str(e)}
    return {'ok': False, 'error': 'Неизвестная команда'}


def _fs_guard(request):
    if not authed(request.cookies):
        return JSONResponse({'error': 'auth'}, status_code=401)
    if not FILES_ENABLED:
        return JSONResponse({'error': 'Файловый менеджер отключён'}, status_code=403)
    return None


@app.get('/api/fs/list')
async def fs_list_ep(request: Request):
    g = _fs_guard(request)
    if g:
        return g
    q = request.query_params
    res = await asyncio.get_event_loop().run_in_executor(None, fs_list, fs_clean(q.get('path')), q.get('hidden') == '1')
    return JSONResponse(res)


@app.get('/api/fs/file')
async def fs_file_ep(request: Request):
    g = _fs_guard(request)
    if g:
        return g
    p = fs_clean(request.query_params.get('path'))
    if not p or not os.path.isfile(p):
        return JSONResponse({'error': 'Файл не найден'}, status_code=404)
    return ranged_response(p, request, request.query_params.get('dl') == '1')


@app.get('/api/fs/thumb')
async def fs_thumb_ep(request: Request):
    g = _fs_guard(request)
    if g:
        return g
    p = fs_clean(request.query_params.get('path'))
    data = await asyncio.get_event_loop().run_in_executor(None, make_thumb, p) if p and os.path.isfile(p) else None
    if not data:
        return Response(status_code=404)
    return Response(data, media_type='image/jpeg', headers={'Cache-Control': 'private, max-age=3600'})


@app.post('/api/fs/upload')
async def fs_upload_ep(request: Request):
    g = _fs_guard(request)
    if g:
        return g
    if FILES_READONLY:
        return JSONResponse({'ok': False, 'error': 'Включён режим «только чтение»'}, status_code=403)
    folder = fs_clean(request.query_params.get('dir'))
    name = safe_name(request.query_params.get('name'))
    if not folder or not os.path.isdir(folder) or not name or fs_in_system(folder):
        return JSONResponse({'ok': False, 'error': 'Сюда сохранять нельзя'}, status_code=400)
    target = unique_path(os.path.join(folder, name))
    tmp = target + '.part'
    loop = asyncio.get_event_loop()
    size = 0
    try:
        with open(tmp, 'wb') as f:
            async for chunk in request.stream():
                if chunk:
                    size += len(chunk)
                    await loop.run_in_executor(None, f.write, chunk)
        os.replace(tmp, target)
    except Exception as e:
        try:
            os.remove(tmp)
        except Exception:
            pass
        return JSONResponse({'ok': False, 'error': 'Ошибка записи: %s' % e}, status_code=500)
    return JSONResponse({'ok': True, 'name': os.path.basename(target), 'size': size})


@app.post('/api/fs/op')
async def fs_op_ep(request: Request):
    g = _fs_guard(request)
    if g:
        return g
    try:
        data = await request.json()
    except Exception:
        data = {}
    res = await asyncio.get_event_loop().run_in_executor(
        None, fs_do, data.get('op'), fs_clean(data.get('path')), str(data.get('name', '')))
    return JSONResponse(res)


@app.get('/api/fs/text')
async def fs_text_get(request: Request):
    """Чтение текстового файла для редактора (до 1 МБ)."""
    g = _fs_guard(request)
    if g:
        return g
    p = fs_clean(request.query_params.get('path'))
    if not p or not os.path.isfile(p):
        return JSONResponse({'error': 'Файл не найден'}, status_code=404)
    if os.path.getsize(p) > 1024 * 1024:
        return JSONResponse({'error': 'Файл больше 1 МБ — слишком большой для редактора'}, status_code=400)
    try:
        with open(p, 'rb') as f:
            raw = f.read()
        for enc in ('utf-8', 'cp1251', 'cp866', 'latin-1'):
            try:
                text = raw.decode(enc)
                return JSONResponse({'ok': True, 'text': text, 'enc': enc, 'path': p})
            except UnicodeDecodeError:
                continue
        return JSONResponse({'error': 'Не удалось прочитать как текст'}, status_code=400)
    except Exception as e:
        return JSONResponse({'error': str(e)}, status_code=500)


@app.post('/api/fs/text')
async def fs_text_post(request: Request):
    """Сохранение текста в файл."""
    g = _fs_guard(request)
    if g:
        return g
    if FILES_READONLY:
        return JSONResponse({'ok': False, 'error': 'Режим «только чтение»'}, status_code=403)
    try:
        data = await request.json()
    except Exception:
        data = {}
    p = fs_clean(data.get('path'))
    text = data.get('text', '')
    if not p or not os.path.isfile(p):
        return JSONResponse({'ok': False, 'error': 'Файл не найден'})
    if fs_is_core(p) or fs_in_system(os.path.dirname(p)):
        return JSONResponse({'ok': False, 'error': 'Системные файлы править нельзя'})
    try:
        with open(p, 'w', encoding='utf-8', newline='') as f:
            f.write(str(text)[:1024 * 1024])
        return JSONResponse({'ok': True, 'msg': 'Сохранено'})
    except Exception as e:
        return JSONResponse({'ok': False, 'error': str(e)})


@app.get('/__stats')
async def local_stats(request: Request):
    """Для launcher.py: кто подключён. Только с самого ПК."""
    if not request.client or request.client.host not in ('127.0.0.1', '::1'):
        return JSONResponse({'ok': False}, status_code=403)
    ips = sorted({ip for d in conns.values() for ip in d.values()})
    return JSONResponse({'ok': True, 'ctl': len(conns['ctl']), 'screen': len(conns['screen']),
                         'audio': len(conns['audio']), 'ips': ips, 'uptime': int(time.time() - START_TIME)})


# ---------------------------- Экран ----------------------------
@app.websocket('/ws_screen')
async def ws_screen(ws: WebSocket):
    if not await ws_guard(ws):
        return
    await ws.accept()
    conns['screen'][id(ws)] = ws.client.host if ws.client else '?'
    loop = asyncio.get_event_loop()
    cfg = dict(PRESETS['balanced'])
    ack = asyncio.Event()
    changed = {'v': True}

    async def reader():
        try:
            while True:
                m = json.loads(await ws.receive_text())
                if m.get('t') == 'ack':
                    ack.set()
                elif m.get('t') == 'cfg':
                    if m.get('preset') in PRESETS:
                        cfg.update(PRESETS[m['preset']])
                    if 'paused' in m:
                        cfg['paused'] = bool(m['paused'])
                    if 'monitor' in m:
                        state['monitor'] = max(0, min(len(MONITORS) - 1, int(m['monitor'])))
                    changed['v'] = True
        except Exception:
            return

    reader_task = asyncio.ensure_future(reader())
    adapt = 1.0
    last_key = None
    try:
        await ws.send_text(json.dumps({'t': 'hello', 'monitors': len(MONITORS), 'monitor': state['monitor']}))
        while not reader_task.done():
            t0 = loop.time()
            if changed['v']:
                changed['v'] = False
                last_key = None
            if cfg.get('paused'):                   # «стоп-кадр»: экран не захватываем
                await asyncio.sleep(0.1)
                continue
            width = cfg['width'] if adapt > 0.75 else int(cfg['width'] * 0.75)
            width -= width % 2
            quality = max(25, int(cfg['quality'] * adapt))
            try:
                key, data, cur = await loop.run_in_executor(screen_pool, grab_frame, state['monitor'], width, quality, last_key)
            except Exception as e:
                print('[экран]', e)
                await asyncio.sleep(0.5)
                continue
            if data is None:
                await asyncio.sleep(0.05)
                continue
            last_key = key
            if cur:                                 # позиция курсора — для «слежения» в просмотрщике
                await ws.send_text(json.dumps({'t': 'cur', 'x': round(cur[0], 4), 'y': round(cur[1], 4)}))
            ack.clear()
            sent = loop.time()
            await ws.send_bytes(data)
            try:
                await asyncio.wait_for(ack.wait(), timeout=2.0)
            except asyncio.TimeoutError:
                pass
            rtt = loop.time() - sent
            if rtt > 0.15:                      # сеть/телефон не успевают — снижаем качество
                adapt = max(0.55, adapt - 0.08)
            elif rtt < 0.06:                    # всё быстро — возвращаем качество
                adapt = min(1.0, adapt + 0.03)
            delay = 1.0 / cfg['fps'] - (loop.time() - t0)
            if delay > 0:
                await asyncio.sleep(delay)
    except Exception:
        pass
    finally:
        conns['screen'].pop(id(ws), None)
        reader_task.cancel()


# ---------------------------- Звук ----------------------------
@app.websocket('/ws_audio')
async def ws_audio(ws: WebSocket):
    if not await ws_guard(ws):
        return
    await ws.accept()
    conns['audio'][id(ws)] = ws.client.host if ws.client else '?'
    loop = asyncio.get_event_loop()
    q = asyncio.Queue(maxsize=10)
    hub.add(loop, q)
    sent_info = None
    try:
        while True:
            if hub.error:
                await ws.send_text(json.dumps({'t': 'error', 'msg': hub.error}))
                break
            if hub.info is not None and hub.info is not sent_info:
                sent_info = hub.info
                await ws.send_text(json.dumps(dict(hub.info, t='fmt')))
            try:
                data = await asyncio.wait_for(q.get(), timeout=0.5)
            except asyncio.TimeoutError:
                await ws.send_text('{"t":"hb"}')   # заодно проверяем, что телефон ещё на связи
                continue
            await ws.send_bytes(data)
    except Exception:
        pass
    finally:
        conns['audio'].pop(id(ws), None)
        hub.remove(q)


# ======================================================================
#  ИНТЕРФЕЙС
# ======================================================================
LOGIN_HTML = r"""<!DOCTYPE html>
<html lang="ru"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1, user-scalable=no">
<title>PC Remote</title>
<style>
html,body{margin:0;height:100%;background:#15171c;color:#ebe8e1;font-family:ui-rounded,-apple-system,sans-serif}
.box{max-width:320px;margin:0 auto;padding:22vh 24px 0}
h1{font-size:26px;margin:0 0 6px}p{color:#8a909b;margin:0 0 20px}
input{width:100%;box-sizing:border-box;padding:14px;font-size:22px;letter-spacing:6px;text-align:center;border-radius:12px;border:1px solid #2c313b;background:#0f1115;color:#ebe8e1}
button{width:100%;margin-top:12px;padding:14px;border:0;border-radius:12px;background:#ffb454;color:#1b1406;font-size:17px;font-weight:700}
#m{margin-top:12px;color:#ff6b5e;min-height:20px;text-align:center}
</style></head><body><div class="box">
<h1>Пульт ПК</h1><p>Введите PIN-код</p>
<input id="p" type="password" inputmode="numeric" pattern="[0-9]*" autocomplete="off">
<button id="b">Войти</button><div id="m"></div></div>
<script>
var p=document.getElementById('p'),m=document.getElementById('m');
function go(){
  fetch('/login',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({pin:p.value})})
  .then(function(r){return r.json().then(function(j){return {s:r.status,j:j};});})
  .then(function(o){
    if(o.j.ok){location.reload();}
    else{m.textContent=o.s===429?('Слишком много попыток, подождите '+o.j.wait+' с'):'Неверный PIN';p.value='';}
  }).catch(function(){m.textContent='Нет связи с ПК';});
}
document.getElementById('b').onclick=go;
p.addEventListener('keydown',function(e){if(e.key==='Enter')go();});
</script></body></html>
"""

INDEX_HTML = r"""<!DOCTYPE html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1, user-scalable=no, viewport-fit=cover">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<meta name="apple-mobile-web-app-title" content="Пульт ПК">
<meta name="theme-color" content="#15171c">
<title>Пульт ПК</title>
<style>
:root{
  --panel:#15171c; --key:#252932; --key2:#313744; --line:#2c313b; --ink:#ebe8e1; --mut:#8a909b;
  --amber:#ffb454; --teal:#4fd1c5; --red:#ff6b5e; --on-amber:#1b1406;
}
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent;-webkit-touch-callout:none;touch-action:manipulation}
html,body{margin:0;width:100%;height:100%;overflow:hidden;position:fixed;background:#0e0f12;color:var(--ink);
  font-family:ui-rounded,"SF Pro Rounded",-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;
  overscroll-behavior:none;-webkit-user-select:none;user-select:none}
input,textarea{-webkit-user-select:text;user-select:text;font-family:inherit}
button{font-family:inherit}

/* Высота = реально видимая область Safari (JS обновляет --app-h), поэтому нижние кнопки не прячутся */
#app{height:var(--app-h,100vh);display:flex;flex-direction:column;gap:7px;
  padding:6px 8px 6px;
  padding-top:calc(env(safe-area-inset-top,0px) + 6px);
  padding-bottom:calc(env(safe-area-inset-bottom,0px) + 6px)}

/* Вкладки */
#tabs{display:flex;gap:4px;flex:0 0 auto;background:var(--panel);padding:4px;border-radius:18px;border:1px solid var(--line)}
#tabs button{flex:1;min-width:0;border:0;background:none;color:var(--mut);padding:5px 0 4px;border-radius:14px;font-size:10px;
  display:flex;flex-direction:column;align-items:center;gap:1px}
#tabs button b{font-size:18px;line-height:1.1;font-weight:400}
#tabs button.on{background:var(--amber);color:var(--on-amber);font-weight:700}

/* Полоса состояния */
#bar{display:flex;gap:6px;flex:0 0 auto;align-items:center}
#dot{width:10px;height:10px;border-radius:50%;background:var(--red);flex:0 0 10px;margin:0 4px}
#dot.ok{background:var(--teal);box-shadow:0 0 8px var(--teal)}
.chip{flex:1;border:1px solid var(--line);background:var(--panel);color:var(--ink);border-radius:999px;padding:8px 4px;font-size:13px}
.chip.on{background:rgba(255,180,84,.16);border-color:var(--amber);color:var(--amber)}

.view{display:none;flex:1;min-height:0;flex-direction:column;gap:8px}
.view.on{display:flex}
.scroll{overflow-y:auto;-webkit-overflow-scrolling:touch;padding-bottom:4px}

/* Панели и подписи */
.sec{background:var(--panel);border:1px solid var(--line);border-radius:16px;padding:10px;flex:0 0 auto}
.lbl{font-size:12px;color:var(--mut);margin:0 0 8px 2px}
.row{display:flex;gap:8px;align-items:center}
.g2,.g3,.g4{display:grid;gap:7px}
.g2{grid-template-columns:repeat(2,1fr)}.g3{grid-template-columns:repeat(3,1fr)}.g4{grid-template-columns:repeat(4,1fr)}
.g2+.g2,.g3+.g3,.g4+.g4,.row+.g4{margin-top:7px}

/* Клавиши */
.k{border:0;border-radius:10px;background:var(--key);color:var(--ink);font-size:14px;padding:12px 2px;min-height:44px;
  box-shadow:0 2px 0 #0b0c0f,inset 0 1px 0 rgba(255,255,255,.06)}
.k:active,.k.down{transform:translateY(2px);box-shadow:0 0 0 #0b0c0f,inset 0 1px 0 rgba(255,255,255,.06);background:var(--key2)}
.k.hot{background:var(--amber);color:var(--on-amber);font-weight:700}
.k.on{background:var(--amber);color:var(--on-amber);font-weight:700}
.k.warn{color:var(--red)}
.k.big{min-height:54px;font-size:16px;font-weight:600;flex:1}
.k.sq{font-size:20px}

/* Тачпад: компактный, чтобы кнопки под ним всегда были на экране */
#padrow{flex:0 0 31%;min-height:116px;max-height:250px;display:flex;gap:8px}
#pad{flex:1;border-radius:22px;border:1px solid var(--line);color:#4d5461;font-size:13px;text-align:center;line-height:1.55;
  display:flex;align-items:center;justify-content:center;touch-action:none;
  background-color:#101216;background-image:radial-gradient(#262b34 1px,transparent 1.3px);background-size:18px 18px}
#strip{width:46px;border-radius:22px;border:1px solid var(--line);background:#101216;color:#4d5461;font-size:11px;
  display:flex;align-items:center;justify-content:center;text-align:center;touch-action:none;line-height:1.3}

/* ===== Игровой режим ===== */
#v-game{padding:8px;gap:8px;touch-action:none;user-select:none;-webkit-user-select:none}
.game-top{display:flex;gap:8px;justify-content:center;flex-wrap:wrap}
.game-top .k{min-width:56px;min-height:48px;font-size:14px}
.game-pads{flex:1;display:flex;gap:12px;min-height:0;align-items:stretch}
.gstick{flex:1;position:relative;border-radius:24px;border:1px solid var(--line);background:#101216;
  touch-action:none;overflow:hidden}
.gstick .base{position:absolute;left:50%;top:50%;width:90px;height:90px;margin:-45px 0 0 -45px;
  border-radius:50%;border:2px solid #333842;background:rgba(255,255,255,.04)}
.gstick .knob{position:absolute;left:50%;top:50%;width:52px;height:52px;margin:-26px 0 0 -26px;
  border-radius:50%;background:var(--amber);box-shadow:0 4px 14px rgba(0,0,0,.5);transition:none}
.gstick .label{position:absolute;left:0;right:0;bottom:10px;text-align:center;color:var(--mut);font-size:12px;pointer-events:none}
.game-btns{display:flex;gap:8px;justify-content:center;flex-wrap:wrap;padding-bottom:4px}
.game-btns .k{min-width:64px;min-height:54px;font-size:15px;font-weight:700}
.game-btns .k.bigbtn{min-width:80px;min-height:64px;font-size:18px;border-radius:50%}
.game-hint{text-align:center;color:var(--mut);font-size:11px;padding:0 8px 4px}

/* Ползунки */
.slrow{display:flex;align-items:center;gap:10px}
.slrow .val{width:44px;text-align:right;font-size:14px;color:var(--mut);font-variant-numeric:tabular-nums}
.slrow .ico{flex:0 0 44px;font-size:19px;padding:0}
input[type=range]{-webkit-appearance:none;appearance:none;flex:1;width:100%;height:36px;background:transparent;margin:0}
input[type=range]::-webkit-slider-runnable-track{height:8px;border-radius:4px;
  background:linear-gradient(to right,var(--c,var(--amber)) var(--p,0%),var(--key) var(--p,0%))}
input[type=range]::-webkit-slider-thumb{-webkit-appearance:none;width:30px;height:30px;border-radius:50%;margin-top:-11px;
  background:var(--ink);box-shadow:0 2px 8px rgba(0,0,0,.6)}

/* Поля ввода */
input[type=text],input[type=url],textarea{width:100%;background:#0f1115;border:1px solid var(--line);color:var(--ink);
  border-radius:10px;padding:11px;font-size:16px;min-width:0}
textarea{resize:none;margin-top:8px}
.chk{display:flex;align-items:center;gap:8px;font-size:14px;color:var(--ink);margin-top:10px}
.chk input{width:22px;height:22px;accent-color:var(--amber)}
#np{font-size:15px;line-height:1.35;min-height:20px;overflow:hidden;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;word-break:break-word}
.hint{font-size:12px;color:var(--mut);margin-top:6px}

/* Плавающее окно экрана */
#screenBox{display:none;position:fixed;left:8px;top:calc(env(safe-area-inset-top,0px) + 112px);width:60%;background:#000;
  border:1px solid #4a505c;border-radius:12px;z-index:50;box-shadow:0 10px 30px rgba(0,0,0,.65);overflow:hidden}
#boxHead{display:flex;align-items:center;gap:3px;padding:4px 6px;background:#20232a;touch-action:none}
#boxHead .grip{flex:1;color:var(--mut);font-size:13px;padding-left:4px}
#boxHead button{border:0;background:var(--key2);color:var(--ink);border-radius:8px;min-width:30px;height:30px;font-size:14px;padding:0 4px}
#boxHead #bxFull{background:var(--amber);color:var(--on-amber);font-weight:700}
#screenBox.vis{display:block;animation:boxIn .3s cubic-bezier(.2,.8,.2,1)}
#screenBox.out{animation:boxOut .2s ease forwards}
@keyframes boxIn{from{opacity:0;transform:scale(.82) translateY(14px)}to{opacity:1;transform:none}}
@keyframes boxOut{from{opacity:1;transform:none}to{opacity:0;transform:scale(.9)}}
#screen{display:block;width:100%;height:auto;min-height:40px;background:#000;cursor:pointer}

#toast{position:fixed;left:50%;bottom:calc(env(safe-area-inset-bottom,0px) + 70px);transform:translateX(-50%);background:#e7e3da;color:#16181d;
  padding:10px 16px;border-radius:12px;font-size:14px;z-index:99;opacity:0;pointer-events:none;transition:opacity .2s;max-width:86%;text-align:center}
#toast.show{opacity:1}

/* ===== Файлы, система ===== */
.srow{margin-bottom:10px}
.srow .t{display:flex;justify-content:space-between;font-size:13px;margin-bottom:4px}
.bar{height:8px;border-radius:4px;background:var(--key);overflow:hidden}
.bar i{display:block;height:100%;background:var(--amber);border-radius:4px;transition:width .4s}
.prow{display:flex;align-items:center;gap:8px;padding:7px 2px;border-bottom:1px solid var(--line);font-size:13px}
.prow .pn{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.prow .pv{width:56px;text-align:right;color:var(--mut);font-variant-numeric:tabular-nums}
.prow button{border:0;background:var(--key);color:var(--red);border-radius:8px;width:32px;height:30px}
.fpath{font-size:12px;color:var(--mut);padding:2px 4px 8px;word-break:break-all}
.ftools{display:grid;grid-template-columns:repeat(6,1fr);gap:6px}
.ftools .k{padding:6px 0;min-height:40px;font-size:13px}
.ftools .k.on{background:var(--amber);color:var(--on-amber)}
#fList{flex:1;min-height:0;overflow-y:auto;-webkit-overflow-scrolling:touch;background:var(--panel);border:1px solid var(--line);border-radius:16px}
.frow{display:flex;align-items:center;gap:10px;padding:8px 10px;border-bottom:1px solid var(--line)}
.frow:active{background:var(--key)}
.fic{flex:0 0 44px;height:44px;border-radius:10px;background:var(--key);display:flex;align-items:center;justify-content:center;font-size:22px;overflow:hidden}
.fic img{width:100%;height:100%;object-fit:cover}
.ftx{flex:1;min-width:0}
.fn{font-size:15px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.fm{font-size:12px;color:var(--mut);margin-top:2px}
.fmore{border:0;background:none;color:var(--mut);font-size:22px;width:38px;height:40px}
#fProg{display:none;position:relative;height:30px;border-radius:10px;background:var(--key);overflow:hidden;flex:0 0 auto}
#fProgBar{position:absolute;left:0;top:0;bottom:0;width:0;background:rgba(255,180,84,.45)}
#fProgTx{position:relative;display:block;font-size:12px;line-height:30px;padding:0 10px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#fsheetBg{display:none;position:fixed;left:0;top:0;right:0;bottom:0;background:rgba(0,0,0,.55);z-index:90;align-items:flex-end}
#fsheetBg.on{display:flex}
#fsheet{width:100%;background:var(--panel);border-radius:22px 22px 0 0;border-top:1px solid var(--line);max-height:82%;overflow-y:auto;
  padding:14px 12px 12px;padding-bottom:calc(env(safe-area-inset-bottom,0px) + 12px);animation:sheetIn .25s ease}
@keyframes sheetIn{from{transform:translateY(40px);opacity:0}to{transform:none;opacity:1}}
#fsheetTitle{font-size:14px;color:var(--mut);padding:0 4px 10px;word-break:break-all}
#fsheetBtns{display:grid;gap:7px;margin-bottom:8px}
#fsheetBtns .k{text-align:left;padding:12px 14px;font-size:15px}
#fpreview{display:none;position:fixed;left:0;top:0;width:100%;height:var(--app-h,100vh);background:#000;z-index:95}
#fpreview.on{display:block}
#fpBody{position:absolute;left:0;top:0;right:0;bottom:0;display:flex;align-items:center;justify-content:center}
#fpBody img,#fpBody video{max-width:100%;max-height:100%}
#fpClose{position:absolute;right:10px;top:calc(env(safe-area-inset-top,0px) + 10px);z-index:2;background:rgba(40,42,48,.85)}

/* ===== Просмотр экрана на весь экран ===== */
#viewer{display:none;position:fixed;left:0;top:0;width:100%;height:var(--app-h,100vh);background:#050607;z-index:80;
  opacity:0;transform:scale(.96);transition:opacity .3s ease,transform .3s cubic-bezier(.2,.8,.2,1);touch-action:none}
#viewer.vis{display:block}
#viewer.on{opacity:1;transform:none}
#vstage{position:absolute;left:0;top:0;right:0;bottom:0;overflow:hidden;touch-action:none}
#vcontent{position:absolute;left:0;top:0;transform-origin:0 0;will-change:transform}
#vcontent canvas{position:absolute;left:0;top:0;transform-origin:0 0;background:#000;cursor:default;box-shadow:0 0 0 1px rgba(255,255,255,.06)}
.vglass{position:absolute;left:8px;right:8px;z-index:2;background:rgba(22,24,29,.62);
  -webkit-backdrop-filter:blur(20px) saturate(1.5);backdrop-filter:blur(20px) saturate(1.5);
  border:1px solid rgba(255,255,255,.09);border-radius:20px;box-shadow:0 8px 30px rgba(0,0,0,.4);
  transition:opacity .25s ease,transform .25s ease}
#vtop{top:calc(env(safe-area-inset-top,0px) + 8px);display:flex;align-items:center;gap:4px;padding:6px}
#vdock{bottom:calc(env(safe-area-inset-bottom,0px) + 8px);padding:6px}
#viewer.noui #vtop{opacity:0;transform:translateY(-14px);pointer-events:none}
#viewer.noui #vdock{opacity:0;transform:translateY(14px);pointer-events:none}
#vShow{position:absolute;right:10px;top:calc(env(safe-area-inset-top,0px) + 10px);z-index:3;opacity:0;pointer-events:none;
  background:rgba(22,24,29,.62);transition:opacity .25s ease}
#viewer.noui #vShow{opacity:1;pointer-events:auto}
.vb{border:0;background:rgba(255,255,255,.1);color:var(--ink);border-radius:13px;min-width:34px;height:36px;font-size:15px;padding:0 8px}
.vb:active{background:rgba(255,255,255,.22)}
#vstats{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-size:11px;color:#b3b8c2;
  font-variant-numeric:tabular-nums;padding-left:4px}
#vtools{display:grid;grid-template-columns:repeat(5,1fr);gap:2px}
#vtools button{min-width:0;border:0;background:none;color:var(--ink);padding:5px 0 3px;border-radius:13px;font-size:10px;
  display:flex;flex-direction:column;align-items:center;gap:1px;white-space:nowrap}
#vtools button b{font-size:18px;font-weight:400;line-height:1.1}
#vtools button:active{background:rgba(255,255,255,.14)}
#vtools button.on{background:rgba(255,180,84,.2);color:var(--amber)}
#vkeys{display:none;padding:2px 2px 8px}
#vkeys.on{display:block}
#vkeys .vrow{display:flex;gap:6px;margin-top:6px}
#vkeys .vk{flex:1;border:0;background:rgba(255,255,255,.1);color:var(--ink);border-radius:11px;height:38px;font-size:13px;padding:0}
#vkeys .vk.hot{background:var(--amber);color:var(--on-amber);font-weight:700}
#vkeys input{background:rgba(0,0,0,.35)}
.rip{position:absolute;width:46px;height:46px;margin:-23px 0 0 -23px;border-radius:50%;border:2px solid var(--amber);
  pointer-events:none;z-index:1;animation:rip .45s ease-out forwards}
@keyframes rip{from{transform:scale(.3);opacity:1}to{transform:scale(1.5);opacity:0}}
</style>
</head>
<body>
<div id="app">
  <div id="tabs">
    <button class="on" data-tab="pad"><b>🖱</b>Тачпад</button>
    <button data-tab="game"><b>🎮</b>Игра</button>
    <button data-tab="kb"><b>⌨️</b>Клавиши</button>
    <button data-tab="media"><b>🎵</b>Медиа</button>
    <button data-tab="files"><b>📁</b>Файлы</button>
    <button data-tab="sys"><b>📊</b>Система</button>
    <button data-tab="pc"><b>⚙️</b>ПК</button>
  </div>
  <div id="bar">
    <span id="dot"></span>
    <button class="chip" id="chipScreen">📺 Экран</button>
    <button class="chip" id="chipAudio">🔊 Звук ПК</button>
  </div>

  <!-- ТАЧПАД -->
  <section class="view on" id="v-pad">
    <div id="padrow">
      <div id="pad">Свайп — мышь<br>Тап — клик<br>Тап двумя — правый клик<br>Два пальца — скролл</div>
      <div id="strip">⇅<br>скролл</div>
    </div>
    <div class="row">
      <button class="k big hot" id="lmb">Левая</button>
      <button class="k big" id="dragBtn">Зажать</button>
      <button class="k big" id="rmb">Правая</button>
    </div>
    <div class="sec">
      <div class="slrow">
        <button class="k ico muteBtn">🔊</button>
        <input type="range" class="vol" min="0" max="100" value="50">
        <span class="val volVal">–</span>
      </div>
      <div class="g4" style="margin-top:8px">
        <button class="k sq" data-key="prev">⏮</button>
        <button class="k sq" data-key="play">⏯</button>
        <button class="k sq" data-key="next">⏭</button>
        <button class="k sq" data-key="stop">⏹</button>
      </div>
    </div>
  </section>

  <!-- ИГРА -->
  <section class="view" id="v-game">
    <div class="game-hint">Левый стик — WASD · Правый — мышь · Кнопки — клики и пробел</div>
    <div class="game-top">
      <button class="k" id="gEsc" data-key="esc">Esc</button>
      <button class="k" id="gTab" data-key="tab">Tab</button>
      <button class="k" id="gShift">Shift</button>
      <button class="k" id="gCtrl">Ctrl</button>
      <button class="k" id="gSpace">Пробел</button>
    </div>
    <div class="game-pads">
      <div class="gstick" id="stickMove">
        <div class="base"></div>
        <div class="knob" id="knobMove"></div>
        <div class="label">Движение</div>
      </div>
      <div class="gstick" id="stickLook">
        <div class="base"></div>
        <div class="knob" id="knobLook"></div>
        <div class="label">Обзор / мышь</div>
      </div>
    </div>
    <div class="game-btns">
      <button class="k bigbtn hot" id="gLmb">ЛКМ</button>
      <button class="k bigbtn" id="gRmb">ПКМ</button>
      <button class="k" id="gF">F</button>
      <button class="k" id="gR">R</button>
      <button class="k" id="gE">E</button>
      <button class="k" id="gQ">Q</button>
    </div>
  </section>

  <!-- КЛАВИШИ -->
  <section class="view scroll" id="v-kb">
    <div class="sec">
      <div class="row">
        <input type="text" id="txt" placeholder="Текст на русском или английском" autocomplete="off" autocorrect="off" autocapitalize="none" spellcheck="false" enterkeyhint="send">
        <button class="k hot" id="sendTxt" style="padding:0 16px">Отправить</button>
      </div>
      <label class="chk"><input type="checkbox" id="chkEnter"> Нажать Enter после вставки</label>
    </div>
    <div class="sec">
      <div class="g4">
        <button class="k" data-key="esc">Esc</button>
        <button class="k" data-key="tab">Tab</button>
        <button class="k" data-key="enter">Enter</button>
        <button class="k rep" data-key="backspace">⌫</button>
        <button class="k" data-key="home">Home</button>
        <button class="k rep sq" data-key="up">↑</button>
        <button class="k" data-key="end">End</button>
        <button class="k rep" data-key="delete">Del</button>
        <button class="k rep sq" data-key="left">←</button>
        <button class="k rep sq" data-key="down">↓</button>
        <button class="k rep sq" data-key="right">→</button>
        <button class="k" data-key="space">Пробел</button>
        <button class="k rep" data-key="pgup">PgUp</button>
        <button class="k rep" data-key="pgdn">PgDn</button>
        <button class="k" data-key="f5">F5</button>
        <button class="k" data-key="f11">F11</button>
      </div>
    </div>
    <div class="sec">
      <div class="g4">
        <button class="k" data-combo="ctrl+c">Ctrl+C</button>
        <button class="k" data-combo="ctrl+v">Ctrl+V</button>
        <button class="k" data-combo="ctrl+x">Ctrl+X</button>
        <button class="k" data-combo="ctrl+z">Ctrl+Z</button>
        <button class="k" data-combo="ctrl+a">Ctrl+A</button>
        <button class="k" data-combo="alt+tab">Alt+Tab</button>
        <button class="k" data-combo="alt+f4">Alt+F4</button>
        <button class="k" data-combo="win+d">Win+D</button>
      </div>
    </div>
  </section>

  <!-- МЕДИА -->
  <section class="view scroll" id="v-media">
    <div class="sec">
      <div class="lbl">Активное окно на ПК</div>
      <div id="np">—</div>
    </div>
    <div class="sec">
      <div class="g4">
        <button class="k sq" data-key="prev">⏮</button>
        <button class="k sq" data-key="left">⏪</button>
        <button class="k sq" data-key="right">⏩</button>
        <button class="k sq" data-key="next">⏭</button>
      </div>
      <div class="row" style="margin-top:7px">
        <button class="k big hot sq" data-key="play">⏯ Пауза / Играть</button>
        <button class="k big sq" data-key="stop" style="flex:0 0 25%">⏹</button>
      </div>
      <div class="hint">⏪ ⏩ — перемотка стрелками в активном плеере</div>
    </div>
    <div class="sec">
      <div class="lbl">Громкость на ПК</div>
      <div class="slrow">
        <button class="k ico muteBtn">🔊</button>
        <input type="range" class="vol" min="0" max="100" value="50">
        <span class="val volVal">–</span>
      </div>
      <div class="lbl" style="margin-top:12px">Яркость монитора <span id="briMode"></span></div>
      <div class="slrow">
        <span style="flex:0 0 44px;text-align:center;font-size:19px">🔆</span>
        <input type="range" id="bri" min="0" max="100" value="100" style="--c:var(--teal)">
        <span class="val" id="briVal">–</span>
      </div>
    </div>
    <div class="sec">
      <div class="row">
        <div class="lbl" style="flex:1;margin:0">Громкость приложений</div>
        <button class="k" id="mixRefresh" style="min-height:34px;padding:6px 12px">Обновить</button>
      </div>
      <div id="mixList" style="margin-top:8px"><div class="hint">Нажмите «Обновить», когда что-то играет</div></div>
    </div>
    <div class="sec">
      <div class="lbl">Горячие клавиши плеера (YouTube, VLC и др.)</div>
      <div class="g3">
        <button class="k" data-key="space">Пробел</button>
        <button class="k" data-key="f">F — на весь экран</button>
        <button class="k" data-key="m">M — звук плеера</button>
        <button class="k" data-key="j">J −10 с</button>
        <button class="k" data-key="l">L +10 с</button>
        <button class="k" data-key="c">C — субтитры</button>
      </div>
    </div>
    <div class="sec">
      <div class="lbl">Звук ПК на телефоне</div>
      <div id="audStat" style="font-size:14px">Выключен — нажмите «Звук ПК» вверху</div>
      <div class="slrow" style="margin-top:6px">
        <span style="flex:0 0 44px;text-align:center;font-size:19px">🎧</span>
        <input type="range" id="gain" min="0" max="200" value="100">
        <span class="val" id="gainVal">100%</span>
      </div>
      <div class="hint">Если звука нет: проверьте беззвучный режим iPhone и держите приложение открытым.</div>
    </div>
  </section>

  <!-- ФАЙЛЫ -->
  <section class="view" id="v-files">
    <div class="sec" style="padding:8px">
      <div class="fpath" id="fPath">Этот компьютер</div>
      <div class="ftools">
        <button class="k" id="fUp" title="Вверх">↑</button>
        <button class="k" id="fHome" title="Места и диски">🏠</button>
        <button class="k" id="fNew" title="Новая папка">＋📁</button>
        <button class="k" id="fUpload" title="Загрузить с телефона">⬆️</button>
        <button class="k" id="fSort" title="Сортировка">Имя</button>
        <button class="k" id="fHid" title="Скрытые файлы">👁</button>
      </div>
      <input type="file" id="fPick" multiple style="display:none">
    </div>
    <div id="fProg"><div id="fProgBar"></div><span id="fProgTx"></span></div>
    <div id="fList"></div>
  </section>

  <!-- СИСТЕМА -->
  <section class="view scroll" id="v-sys">
    <div class="sec">
      <div class="lbl">Нагрузка ПК</div>
      <div id="sysBars"><div class="hint">Загрузка…</div></div>
    </div>
    <div class="sec">
      <div class="lbl">Быстрые запуски</div>
      <div class="g3" id="shortGrid"></div>
      <div class="hint">Список настраивается в лаунчере, кнопка «Ярлыки»</div>
    </div>
    <div class="sec">
      <label class="chk" style="margin-top:0"><input type="checkbox" id="chkAwake"> Не давать ПК засыпать и гасить экран</label>
    </div>
    <div class="sec">
      <div class="row">
        <div class="lbl" style="flex:1;margin:0">Процессы</div>
        <button class="k" id="procSort" style="min-height:34px;padding:6px 12px">по CPU</button>
      </div>
      <div id="procList" style="margin-top:6px"></div>
    </div>
  </section>

  <!-- ПК -->
  <section class="view scroll" id="v-pc">
    <div class="sec">
      <div class="lbl">Быстрые действия</div>
      <div class="g3">
        <button class="k" data-key="win">Win</button>
        <button class="k" data-combo="win+d">Рабочий стол</button>
        <button class="k" data-combo="win+e">Проводник</button>
        <button class="k" data-combo="win+r">Выполнить</button>
        <button class="k" data-combo="win+tab">Win+Tab</button>
        <button class="k" data-combo="win+p">Экраны</button>
        <button class="k" data-combo="ctrl+shift+esc">Диспетчер задач</button>
        <button class="k" data-combo="alt+tab">Alt+Tab</button>
        <button class="k" data-key="printscreen">PrtScr</button>
      </div>
    </div>
    <div class="sec">
      <div class="lbl">Открыть ссылку на ПК</div>
      <div class="row">
        <input type="url" id="url" placeholder="example.com" autocomplete="off" autocorrect="off" autocapitalize="none" spellcheck="false">
        <button class="k hot" id="openUrl" style="padding:0 16px">Открыть</button>
      </div>
    </div>
    <div class="sec">
      <div class="lbl">Буфер обмена</div>
      <div class="row">
        <button class="k big" id="getClip">← с ПК</button>
        <button class="k big" id="copyClip">Скопировать</button>
      </div>
      <textarea id="clipOut" rows="2" placeholder="Текст из буфера ПК появится здесь"></textarea>
      <div class="row" style="margin-top:8px">
        <textarea id="clipIn" rows="2" placeholder="Текст для отправки в буфер ПК…" style="flex:1"></textarea>
        <button class="k hot" id="setClip" style="padding:0 14px">Отпр.</button>
      </div>
      <div class="hint">«Отпр.» кидает текст прямо в буфер Windows — потом Ctrl+V на ПК.</div>
    </div>
    <div class="sec">
      <div class="lbl">Терминал (CMD)</div>
      <div class="row">
        <input type="text" id="cmdIn" placeholder="ipconfig /all   или   dir C:\\" autocomplete="off" autocorrect="off" autocapitalize="none" spellcheck="false" style="flex:1">
        <button class="k hot" id="cmdRun" style="padding:0 14px">Выполнить</button>
      </div>
      <pre id="cmdOut" style="margin-top:8px;max-height:180px;overflow:auto;background:#0b0c0f;border:1px solid var(--line);border-radius:10px;padding:10px;font-size:12px;white-space:pre-wrap;color:#cfd3da;display:none"></pre>
      <div class="hint">Команда бежит на ПК, вывод сюда. Таймаут 20 сек.</div>
    </div>
    <div class="sec">
      <div class="lbl">Wake-on-LAN</div>
      <div class="row">
        <input type="text" id="wolMac" placeholder="AA:BB:CC:DD:EE:FF" autocomplete="off" autocorrect="off" autocapitalize="characters" spellcheck="false" style="flex:1;font-family:monospace">
        <button class="k hot" id="wolSend" style="padding:0 14px">Разбудить</button>
      </div>
      <div class="hint">ПК должен быть в сне/гибернации с включённым WoL в BIOS и сетевухе. MAC смотри в ipconfig /all.</div>
    </div>
    <div class="sec">
      <div class="lbl">Питание</div>
      <div class="g3">
        <button class="k" data-power="lock">Блокировка</button>
        <button class="k" data-power="sleep">Сон</button>
        <button class="k" data-power="monitor_off">Погасить экран</button>
        <button class="k warn" data-power="restart">Перезагрузка</button>
        <button class="k warn" data-power="shutdown">Выключение</button>
        <button class="k hot" data-power="cancel">Отмена</button>
      </div>
      <div class="hint">Выключение и перезагрузка стартуют через 30 секунд — их можно отменить.</div>
    </div>
    <div class="sec">
      <div class="lbl">Выключить через…</div>
      <div class="g4">
        <button class="k" data-timer="15">15 мин</button>
        <button class="k" data-timer="30">30 мин</button>
        <button class="k" data-timer="60">1 час</button>
        <button class="k" data-timer="120">2 часа</button>
      </div>
      <div class="hint">Таймер сна для фильмов. Отменить можно кнопкой «Отмена» выше.</div>
    </div>
    <div class="sec">
      <div class="lbl">Настройки тачпада</div>
      <div class="slrow">
        <span style="flex:0 0 70px;font-size:14px;color:var(--mut)">Скорость</span>
        <input type="range" id="sens" min="5" max="40" value="14">
        <span class="val" id="sensVal">1.4</span>
      </div>
      <label class="chk"><input type="checkbox" id="chkAccel"> Ускорение при быстром свайпе</label>
      <label class="chk"><input type="checkbox" id="chkInvert"> Обратное направление скролла</label>
      <button class="k" id="reload" style="width:100%;margin-top:12px">Перезагрузить страницу</button>
    </div>
  </section>
</div>

<!-- Мини-экран ПК -->
<div id="screenBox">
  <div id="boxHead">
    <span class="grip">⠿</span>
    <button id="bxFull" title="Во весь экран">⛶</button>
    <button id="bxQ">⚖️</button>
    <button id="bxMon">1</button>
    <button id="bxClick">👆</button>
    <button id="bxSize">⤢</button>
    <button id="bxClose">✕</button>
  </div>
  <canvas id="screen" width="320" height="180"></canvas>
</div>
<!-- Просмотр экрана на весь экран -->
<div id="viewer">
  <div id="vstage"><div id="vcontent"></div></div>
  <div id="vtop" class="vglass">
    <button class="vb" id="vClose">✕</button>
    <span id="vstats">—</span>
    <button class="vb" id="vMon">🖥1</button>
    <button class="vb" id="vZoomOut">−</button>
    <button class="vb" id="vZoomIn">＋</button>
    <button class="vb" id="vFit">⤢</button>
  </div>
  <button class="vb" id="vShow">👁</button>
  <div id="vdock" class="vglass">
    <div id="vkeys">
      <input type="text" id="vtxt" placeholder="Текст на русском или английском" autocomplete="off" autocorrect="off" autocapitalize="none" spellcheck="false" enterkeyhint="send">
      <div class="vrow">
        <button class="vk" id="vSend">Вставить</button>
        <button class="vk hot" id="vSendEnter">Вставить + Enter</button>
      </div>
      <div class="vrow">
        <button class="vk" data-key="esc">Esc</button>
        <button class="vk" data-key="tab">Tab</button>
        <button class="vk" data-key="enter">Enter</button>
        <button class="vk" data-key="backspace">⌫</button>
        <button class="vk" data-combo="alt+tab">Alt+Tab</button>
        <button class="vk" data-key="win">Win</button>
      </div>
    </div>
    <div id="vtools">
      <button id="vMode"><b id="vModeIc">👆</b><span id="vModeTx">Тап</span></button>
      <button id="vQ"><b id="vQIc">🖼</b><span id="vQTx">HD</span></button>
      <button id="vRot"><b>⟳</b><span>Поворот</span></button>
      <button id="vFollow"><b>🎯</b><span>Курсор</span></button>
      <button id="vFreeze"><b id="vFreezeIc">❄️</b><span id="vFreezeTx">Пауза</span></button>
      <button id="vShot"><b>📷</b><span>Снимок</span></button>
      <button id="vPip"><b>🪟</b><span>PiP</span></button>
      <button id="vKeysBtn"><b>⌨️</b><span>Ввод</span></button>
      <button id="vHide"><b>👁</b><span>Скрыть</span></button>
      <button id="vMini"><b>⇲</b><span>Свернуть</span></button>
    </div>
  </div>
</div>
<div id="fsheetBg"><div id="fsheet">
  <div id="fsheetTitle"></div>
  <div id="fsheetBtns"></div>
  <button class="k" id="fsheetClose" style="width:100%">Отмена</button>
</div></div>
<div id="fpreview"><button class="vb" id="fpClose">✕</button><div id="fpBody"></div></div>
<div id="fedit" style="display:none;position:fixed;left:0;top:0;width:100%;height:var(--app-h,100vh);background:var(--bg);z-index:96;flex-direction:column">
  <div style="display:flex;gap:8px;padding:10px 12px;border-bottom:1px solid var(--line);align-items:center">
    <button class="k" id="feClose">✕</button>
    <span id="feName" style="flex:1;font-weight:700;overflow:hidden;text-overflow:ellipsis;white-space:nowrap"></span>
    <button class="k hot" id="feSave">Сохранить</button>
  </div>
  <textarea id="feText" style="flex:1;width:100%;border:0;background:#0b0c0f;color:#cfd3da;padding:12px;font-family:Consolas,monospace;font-size:13px;resize:none"></textarea>
</div>
<div id="toast"></div>

<script>
(function(){
'use strict';
const $ = id => document.getElementById(id);
const qa = s => Array.prototype.slice.call(document.querySelectorAll(s));
const store = {
  get(k, d){ try{ const v = localStorage.getItem('pcr_' + k); return v === null ? d : JSON.parse(v); }catch(e){ return d; } },
  set(k, v){ try{ localStorage.setItem('pcr_' + k, JSON.stringify(v)); }catch(e){} }
};
const S = {
  sens: store.get('sens', 1.4), accel: store.get('accel', true), invert: store.get('invert', false),
  preset: store.get('preset', 'balanced'), gain: store.get('gain', 1)
};
const proto = location.protocol === 'https:' ? 'wss://' : 'ws://';

let toastT = 0;
function toast(msg){
  const t = $('toast'); t.textContent = msg; t.classList.add('show');
  clearTimeout(toastT); toastT = setTimeout(() => t.classList.remove('show'), 2200);
}

/* ---------- Высота под Safari и защита от зума ---------- */
function fitHeight(){
  const h = window.visualViewport ? window.visualViewport.height : window.innerHeight;
  document.documentElement.style.setProperty('--app-h', h + 'px');
  window.scrollTo(0, 0);
}
fitHeight();
window.addEventListener('resize', fitHeight);
window.addEventListener('orientationchange', () => setTimeout(fitHeight, 250));
if(window.visualViewport){
  window.visualViewport.addEventListener('resize', fitHeight);
  window.visualViewport.addEventListener('scroll', () => window.scrollTo(0, 0));
}
['gesturestart', 'gesturechange', 'gestureend'].forEach(n => document.addEventListener(n, e => e.preventDefault()));

/* ---------- Вкладки ---------- */
function showTab(name){
  qa('.view').forEach(v => v.classList.toggle('on', v.id === 'v-' + name));
  qa('#tabs button').forEach(b => b.classList.toggle('on', b.dataset.tab === name));
  onTab(name);
  if(name === 'game'){ /* nothing special yet */ }
  else { releaseAllGameKeys(); }
}
qa('#tabs button').forEach(b => b.addEventListener('click', () => showTab(b.dataset.tab)));

/* ---------- Игровой режим: стики + кнопки ---------- */
const heldKeys = {};
function holdKey(name, on){
  name = String(name).toLowerCase();
  if(on){
    if(heldKeys[name]) return;
    heldKeys[name] = true;
    send({action: 'keydown', key: name});
  } else {
    if(!heldKeys[name]) return;
    delete heldKeys[name];
    send({action: 'keyup', key: name});
  }
}
function releaseAllGameKeys(){
  Object.keys(heldKeys).forEach(k => holdKey(k, false));
  // также отпустить мышь если зажата
  if(gLmbDown){ gLmbDown = false; send({action: 'mouseup'}); }
}

// ---- Левый стик = WASD ----
function dirToKeys(nx, ny){
  // nx, ny от -1 до 1
  const dead = 0.28;
  holdKey('a', nx < -dead);
  holdKey('d', nx >  dead);
  holdKey('w', ny < -dead);
  holdKey('s', ny >  dead);
}

// ---- Универсальный стик ----
function makeStick(el, knob, onMove, onEnd){
  let active = false, cx = 0, cy = 0, maxR = 40;
  function center(){
    const r = el.getBoundingClientRect();
    cx = r.left + r.width / 2;
    cy = r.top + r.height / 2;
    maxR = Math.min(r.width, r.height) * 0.32;
  }
  function setKnob(dx, dy){
    knob.style.transform = 'translate(' + dx + 'px,' + dy + 'px)';
  }
  function handle(x, y){
    let dx = x - cx, dy = y - cy;
    const len = Math.hypot(dx, dy) || 1;
    if(len > maxR){ dx = dx / len * maxR; dy = dy / len * maxR; }
    setKnob(dx, dy);
    onMove(dx / maxR, dy / maxR);
  }
  el.addEventListener('touchstart', e => {
    e.preventDefault();
    active = true;
    center();
    const t = e.targetTouches[0];
    handle(t.clientX, t.clientY);
  }, {passive: false});
  el.addEventListener('touchmove', e => {
    if(!active) return;
    e.preventDefault();
    const t = e.targetTouches[0];
    handle(t.clientX, t.clientY);
  }, {passive: false});
  function end(){
    if(!active) return;
    active = false;
    setKnob(0, 0);
    onEnd();
  }
  el.addEventListener('touchend', end);
  el.addEventListener('touchcancel', end);
}

// Движение (WASD)
makeStick($('stickMove'), $('knobMove'),
  (nx, ny) => dirToKeys(nx, ny),
  () => { holdKey('w', false); holdKey('a', false); holdKey('s', false); holdKey('d', false); }
);

// Обзор / мышь
let lookAccX = 0, lookAccY = 0, lookRaf = 0;
const LOOK_SENS = 14; // скорость мыши
function flushLook(){
  lookRaf = 0;
  const ix = Math.trunc(lookAccX), iy = Math.trunc(lookAccY);
  if(ix || iy){
    lookAccX -= ix; lookAccY -= iy;
    send({action: 'move', dx: ix, dy: iy});
  }
}
makeStick($('stickLook'), $('knobLook'),
  (nx, ny) => {
    lookAccX += nx * LOOK_SENS;
    lookAccY += ny * LOOK_SENS;
    if(!lookRaf) lookRaf = requestAnimationFrame(flushLook);
  },
  () => { lookAccX = lookAccY = 0; }
);

// Кнопки мыши
let gLmbDown = false;
$('gLmb').addEventListener('touchstart', e => {
  e.preventDefault();
  gLmbDown = true;
  send({action: 'mousedown'});
  $('gLmb').classList.add('hot');
}, {passive: false});
['touchend', 'touchcancel'].forEach(ev => $('gLmb').addEventListener(ev, () => {
  if(gLmbDown){ gLmbDown = false; send({action: 'mouseup'}); $('gLmb').classList.remove('hot'); }
}));
$('gRmb').addEventListener('touchstart', e => {
  e.preventDefault();
  send({action: 'click', button: 'right'});
}, {passive: false});

// Простые кнопки (тап = key)
['gEsc', 'gTab', 'gF', 'gR', 'gE', 'gQ'].forEach(id => {
  const b = $(id);
  if(!b) return;
  b.addEventListener('touchstart', e => {
    e.preventDefault();
    const k = b.dataset.key || b.textContent.trim().toLowerCase();
    send({action: 'key', key: k});
  }, {passive: false});
});

// Зажимаемые: Shift, Ctrl, Space
function bindHoldBtn(id, key){
  const b = $(id);
  if(!b) return;
  b.addEventListener('touchstart', e => { e.preventDefault(); holdKey(key, true); b.classList.add('hot'); }, {passive: false});
  ['touchend', 'touchcancel'].forEach(ev => b.addEventListener(ev, () => { holdKey(key, false); b.classList.remove('hot'); }));
}
bindHoldBtn('gShift', 'shift');
bindHoldBtn('gCtrl', 'ctrl');
bindHoldBtn('gSpace', 'space');

// На всякий случай отпускаем всё при уходе со страницы
window.addEventListener('pagehide', releaseAllGameKeys);
document.addEventListener('visibilitychange', () => { if(document.hidden) releaseAllGameKeys(); });

/* ---------- Управляющий WebSocket с автопереподключением ---------- */
let ws = null, wsOk = false, retry = 0;
function connect(){
  if(ws && ws.readyState <= 1) return;
  ws = new WebSocket(proto + location.host + '/ws');
  ws.onopen = () => { wsOk = true; retry = 0; $('dot').classList.add('ok'); send({action: 'get_shortcuts'}); };
  ws.onmessage = onCtl;
  ws.onclose = () => {
    wsOk = false; $('dot').classList.remove('ok');
    fetch('/ping').then(r => { if(r.status === 401) location.reload(); }).catch(() => {});
    setTimeout(connect, Math.min(3000, 400 + (retry++) * 400));
  };
  ws.onerror = () => { try{ ws.close(); }catch(e){} };
}
function send(o){ if(wsOk){ try{ ws.send(JSON.stringify(o)); }catch(e){} } }
connect();

let volTouchAt = 0, briTouchAt = 0;
function onCtl(ev){
  let m; try{ m = JSON.parse(ev.data); }catch(e){ return; }
  if(m.t === 'status'){
    $('np').textContent = m.title || '—';
    if(m.vol !== null && m.vol !== undefined && Date.now() - volTouchAt > 1500) setVol(m.vol);
    if(m.muted !== null && m.muted !== undefined) qa('.muteBtn').forEach(b => b.textContent = m.muted ? '🔇' : '🔊');
    if(m.bri !== null && m.bri !== undefined && Date.now() - briTouchAt > 1500) setBri(m.bri);
    $('briMode').textContent = m.bri_mode ? '(' + m.bri_mode + ')' : '';
    $('chkAwake').checked = !!m.awake;
  } else if(m.t === 'clipboard'){
    $('clipOut').value = m.text; toast(m.text ? 'Буфер получен' : 'Буфер ПК пуст');
  } else if(m.t === 'cmd_out'){
    const o = $('cmdOut'); o.style.display = 'block'; o.textContent = m.text || '(пусто)';
  } else if(m.t === 'sysinfo'){ renderSys(m); }
  else if(m.t === 'sessions'){ renderSessions(m.items); }
  else if(m.t === 'shortcuts'){ renderShortcuts(m.items); }
  else if(m.t === 'toast'){ toast(m.msg); }
}
document.addEventListener('visibilitychange', () => {
  if(document.hidden){ closeScreenWs(); }
  else { connect(); if(scr.on) openScreenWs(); if(aud.on) openAudioWs(); fitHeight(); }
});

/* ---------- Универсальные кнопки ---------- */
document.addEventListener('click', e => {
  const b = e.target.closest('button'); if(!b) return;
  if(b.dataset.combo){ send({action: 'combo', keys: b.dataset.combo.split('+')}); }
  else if(b.dataset.key && !b.classList.contains('rep')){ send({action: 'key', key: b.dataset.key}); }
  else if(b.dataset.power){
    const c = b.dataset.power;
    if((c === 'shutdown' || c === 'restart') && !confirm(c === 'shutdown' ? 'Выключить ПК через 30 секунд?' : 'Перезагрузить ПК через 30 секунд?')) return;
    send({action: 'power', cmd: c});
    toast({lock: 'ПК заблокирован', sleep: 'ПК уходит в сон', monitor_off: 'Экран погашен', shutdown: 'Выключение через 30 с', restart: 'Перезагрузка через 30 с', cancel: 'Отмена отправлена'}[c] || 'Готово');
  }
});
// Клавиши с автоповтором при удержании
qa('button.rep').forEach(b => {
  let t1 = 0, t2 = 0, t3 = 0;
  const stop = () => { clearTimeout(t1); clearInterval(t2); clearTimeout(t3); };
  b.addEventListener('pointerdown', e => {
    e.preventDefault(); stop();
    send({action: 'key', key: b.dataset.key});
    t1 = setTimeout(() => { t2 = setInterval(() => send({action: 'key', key: b.dataset.key}), 55); }, 380);
    t3 = setTimeout(stop, 8000);
  });
  ['pointerup', 'pointercancel', 'pointerleave'].forEach(n => b.addEventListener(n, stop));
});

/* ---------- Тачпад ---------- */
const pad = $('pad');
const pm = {n: 0, t0: 0, sx: 0, sy: 0, lx: 0, ly: 0, moved: false, accX: 0, accY: 0, raf: 0, midY: 0, mv: 0, sc: 0};
function padFlush(){
  pm.raf = 0;
  const ix = Math.trunc(pm.accX), iy = Math.trunc(pm.accY);
  if(ix || iy){ pm.accX -= ix; pm.accY -= iy; send({action: 'move', dx: ix, dy: iy}); }
}
function scrollBy(dy){
  pm.sc += (S.invert ? -1 : 1) * dy * 2.2;
  if(Math.abs(pm.sc) >= 12){ const d = Math.round(pm.sc); pm.sc = 0; send({action: 'scroll', delta: d}); }
}
pad.addEventListener('touchstart', e => {
  e.preventDefault();
  const ts = e.targetTouches;
  if(ts.length === 1){
    pm.n = 1; pm.t0 = Date.now(); pm.sx = pm.lx = ts[0].clientX; pm.sy = pm.ly = ts[0].clientY;
    pm.moved = false; pm.accX = pm.accY = 0; pm.mv = 0;
  } else if(ts.length >= 2){
    pm.n = 2; pm.midY = (ts[0].clientY + ts[1].clientY) / 2; pm.sc = 0;
  }
}, {passive: false});
pad.addEventListener('touchmove', e => {
  e.preventDefault();
  const ts = e.targetTouches;
  if(pm.n >= 2 && ts.length >= 2){
    const my = (ts[0].clientY + ts[1].clientY) / 2, dy = pm.midY - my; pm.midY = my;
    pm.mv += Math.abs(dy); if(pm.mv > 8) pm.moved = true;
    scrollBy(dy);
    return;
  }
  if(pm.n === 1 && ts.length === 1){
    const x = ts[0].clientX, y = ts[0].clientY, dx = x - pm.lx, dy = y - pm.ly;
    pm.lx = x; pm.ly = y;
    if(!pm.moved && Math.hypot(x - pm.sx, y - pm.sy) > 8) pm.moved = true;
    const v = Math.hypot(dx, dy);
    const g = S.sens * (S.accel ? 1 + Math.min(v / 18, 1.6) : 1);
    pm.accX += dx * g; pm.accY += dy * g;
    if(!pm.raf) pm.raf = requestAnimationFrame(padFlush);
  }
}, {passive: false});
pad.addEventListener('touchend', e => {
  e.preventDefault();
  if(e.targetTouches.length === 0){
    padFlush();
    if(!pm.moved && Date.now() - pm.t0 < 260){
      if(pm.n === 1) send({action: 'click', button: 'left'});
      else if(pm.n >= 2) send({action: 'click', button: 'right'});
    }
    pm.n = 0;
  }
}, {passive: false});
pad.addEventListener('touchcancel', () => { pm.n = 0; });

const strip = $('strip'); let stripY = 0;
strip.addEventListener('touchstart', e => { e.preventDefault(); stripY = e.targetTouches[0].clientY; pm.sc = 0; }, {passive: false});
strip.addEventListener('touchmove', e => {
  e.preventDefault(); const y = e.targetTouches[0].clientY; scrollBy((stripY - y) * 1.6); stripY = y;
}, {passive: false});

// Левая кнопка: зажатие = нажатие мыши (можно тащить вторым пальцем по тачпаду)
const lmb = $('lmb');
lmb.addEventListener('pointerdown', e => { e.preventDefault(); lmb.classList.add('down'); send({action: 'mousedown'}); });
['pointerup', 'pointercancel'].forEach(n => lmb.addEventListener(n, () => {
  if(lmb.classList.contains('down')){ lmb.classList.remove('down'); send({action: 'mouseup'}); }
}));
$('rmb').addEventListener('click', () => send({action: 'click', button: 'right'}));
let dragging = false;
$('dragBtn').addEventListener('click', () => {
  dragging = !dragging;
  send({action: dragging ? 'mousedown' : 'mouseup'});
  const b = $('dragBtn'); b.classList.toggle('on', dragging); b.textContent = dragging ? 'Отпустить' : 'Зажать';
});

/* ---------- Клавиатура ---------- */
function sendText(){
  const t = $('txt').value; if(!t) return;
  send({action: 'type', text: t, enter: $('chkEnter').checked}); $('txt').value = '';
}
$('sendTxt').addEventListener('click', sendText);
$('txt').addEventListener('keydown', e => { if(e.key === 'Enter'){ e.preventDefault(); sendText(); } });

/* ---------- Громкость и яркость ---------- */
function throttle(fn, ms){
  let last = 0, timer = 0, args;
  return function(){
    args = arguments; const now = Date.now();
    if(now - last >= ms){ last = now; fn.apply(null, args); }
    else if(!timer){ timer = setTimeout(() => { timer = 0; last = Date.now(); fn.apply(null, args); }, ms - (now - last)); }
  };
}
function paint(el){ el.style.setProperty('--p', ((el.value - el.min) / (el.max - el.min) * 100) + '%'); }
function setVol(v){
  qa('.vol').forEach(e => { e.value = v; paint(e); });
  qa('.volVal').forEach(e => e.textContent = v + '%');
}
function setBri(v){ $('bri').value = v; paint($('bri')); $('briVal').textContent = v + '%'; }
const sendVol = throttle(v => send({action: 'volume', value: v}), 120);
qa('.vol').forEach(e => {
  paint(e);
  e.addEventListener('input', () => { volTouchAt = Date.now(); const v = +e.value; setVol(v); sendVol(v); });
  e.addEventListener('change', () => { volTouchAt = Date.now(); send({action: 'volume', value: +e.value}); });
});
qa('.muteBtn').forEach(b => b.addEventListener('click', () => send({action: 'mute_toggle'})));
const sendBri = throttle(v => send({action: 'brightness', value: v}), 250);
$('bri').addEventListener('input', () => { briTouchAt = Date.now(); const v = +$('bri').value; setBri(v); sendBri(v); });
$('bri').addEventListener('change', () => { briTouchAt = Date.now(); send({action: 'brightness', value: +$('bri').value}); });
paint($('bri'));

/* ---------- Раздел «ПК» ---------- */
$('openUrl').addEventListener('click', () => {
  const u = $('url').value.trim(); if(!u) return;
  send({action: 'open_url', url: u}); $('url').value = ''; toast('Ссылка открыта на ПК');
});
$('getClip').addEventListener('click', () => send({action: 'get_clipboard'}));
$('copyClip').addEventListener('click', () => {
  const ta = $('clipOut'); if(!ta.value){ toast('Сначала нажмите «Получить»'); return; }
  ta.focus(); ta.select(); ta.setSelectionRange(0, ta.value.length);
  let ok = false; try{ ok = document.execCommand('copy'); }catch(e){}
  toast(ok ? 'Скопировано' : 'Текст выделен — скопируйте через меню iPhone');
});
$('setClip').addEventListener('click', () => {
  const t = $('clipIn').value; if(!t){ toast('Напиши текст'); return; }
  send({action: 'set_clipboard', text: t}); $('clipIn').value = '';
});
$('cmdRun').addEventListener('click', () => {
  const c = $('cmdIn').value.trim(); if(!c) return;
  $('cmdOut').style.display = 'block'; $('cmdOut').textContent = 'Жди…';
  send({action: 'cmd', cmd: c});
});
$('cmdIn').addEventListener('keydown', e => { if(e.key === 'Enter'){ e.preventDefault(); $('cmdRun').click(); } });
$('wolSend').addEventListener('click', () => {
  const m = $('wolMac').value.trim(); if(!m){ toast('Введи MAC'); return; }
  send({action: 'wol', mac: m});
});
$('reload').addEventListener('click', () => location.reload());
$('sens').value = Math.round(S.sens * 10); $('sensVal').textContent = S.sens.toFixed(1); paint($('sens'));
$('sens').addEventListener('input', () => {
  S.sens = $('sens').value / 10; $('sensVal').textContent = S.sens.toFixed(1); paint($('sens')); store.set('sens', S.sens);
});
$('chkAccel').checked = S.accel; $('chkInvert').checked = S.invert;
$('chkAccel').addEventListener('change', () => { S.accel = $('chkAccel').checked; store.set('accel', S.accel); });
$('chkInvert').addEventListener('change', () => { S.invert = $('chkInvert').checked; store.set('invert', S.invert); });

/* ---------- Трансляция экрана ---------- */
const scr = {ws: null, on: false, monitors: 1, monitor: 0, click: true, size: 0};
const cv = $('screen'), g2d = cv.getContext('2d');
const SIZES = ['60%', '80%', '96%'], PRESETS = ['fast', 'balanced', 'quality'], PICON = {fast: '⚡', balanced: '⚖️', quality: '💎'};
function paintFrame(src, w, h){ if(cv.width !== w || cv.height !== h){ cv.width = w; cv.height = h; if(V.open) layoutViewer(); } g2d.drawImage(src, 0, 0); }
function drawFrame(buf, done){
  const blob = new Blob([buf], {type: 'image/jpeg'});
  if(window.createImageBitmap){
    createImageBitmap(blob).then(bmp => { paintFrame(bmp, bmp.width, bmp.height); if(bmp.close) bmp.close(); done(); }).catch(done);
  } else {
    const url = URL.createObjectURL(blob), img = new Image();
    img.onload = () => { paintFrame(img, img.width, img.height); URL.revokeObjectURL(url); done(); };
    img.onerror = () => { URL.revokeObjectURL(url); done(); };
    img.src = url;
  }
}
function scrSend(o){ if(scr.ws && scr.ws.readyState === 1) scr.ws.send(JSON.stringify(o)); }
function openScreenWs(){
  if(scr.ws && scr.ws.readyState <= 1) return;
  const w = new WebSocket(proto + location.host + '/ws_screen'); w.binaryType = 'arraybuffer'; scr.ws = w;
  w.onopen = () => w.send(JSON.stringify({t: 'cfg', preset: V.open ? V.preset : S.preset, monitor: scr.monitor, paused: V.open && V.paused}));
  w.onmessage = ev => {
    if(typeof ev.data === 'string'){
      let m; try{ m = JSON.parse(ev.data); }catch(e){ return; }
      if(m.t === 'hello'){ scr.monitors = m.monitors; if(scr.monitor >= m.monitors) scr.monitor = 0; $('bxMon').textContent = scr.monitor + 1; refreshViewerMon(); }
      else if(m.t === 'cur'){ onCursor(m); }
      return;
    }
    V.frames++; V.bytes += ev.data.byteLength;
    drawFrame(ev.data, () => { if(w.readyState === 1) w.send('{"t":"ack"}'); });
  };
  w.onclose = () => { if(scr.on && scr.ws === w && !document.hidden) setTimeout(() => { if(scr.on) openScreenWs(); }, 800); };
}
function closeScreenWs(){ if(scr.ws){ const w = scr.ws; scr.ws = null; try{ w.close(); }catch(e){} } }
function boxShow(){ const b = $('screenBox'); b.classList.remove('out'); b.classList.add('vis'); }
function boxHide(){
  const b = $('screenBox'); if(!b.classList.contains('vis')) return;
  b.classList.add('out'); setTimeout(() => { if(b.classList.contains('out')) b.classList.remove('vis', 'out'); }, 210);
}
function startScreen(noBox){
  scr.on = true; if(!noBox) boxShow(); $('chipScreen').classList.add('on'); $('bxQ').textContent = PICON[S.preset]; openScreenWs();
}
function stopScreen(){
  if(V.open) closeViewer(true);
  scr.on = false; boxHide(); $('chipScreen').classList.remove('on'); closeScreenWs();
}
// Нажатие на «Экран»: сразу открывается большой просмотр; свернуть → маленькое окно
$('chipScreen').addEventListener('click', () => scr.on ? stopScreen() : openViewer());
$('bxFull').addEventListener('click', openViewer);
$('bxClose').addEventListener('click', stopScreen);
$('bxQ').addEventListener('click', () => {
  S.preset = PRESETS[(PRESETS.indexOf(S.preset) + 1) % 3]; store.set('preset', S.preset);
  $('bxQ').textContent = PICON[S.preset]; scrSend({t: 'cfg', preset: S.preset});
  toast({fast: 'Быстро: меньше деталей, выше плавность', balanced: 'Баланс', quality: 'Качество: чётче, но тяжелее'}[S.preset]);
});
$('bxMon').addEventListener('click', () => {
  if(scr.monitors < 2){ toast('У ПК один монитор'); return; }
  scr.monitor = (scr.monitor + 1) % scr.monitors; $('bxMon').textContent = scr.monitor + 1; scrSend({t: 'cfg', monitor: scr.monitor});
});
$('bxClick').addEventListener('click', () => {
  scr.click = !scr.click; $('bxClick').textContent = scr.click ? '👆' : '🎯';
  toast(scr.click ? 'Тап по экрану: перейти и кликнуть' : 'Тап по экрану: только переместить курсор');
});
$('bxSize').addEventListener('click', () => { scr.size = (scr.size + 1) % 3; $('screenBox').style.width = SIZES[scr.size]; clampBox(); });
cv.addEventListener('click', e => {
  if(V.open) return;
  const r = cv.getBoundingClientRect();
  send({action: 'move_abs', x: (e.clientX - r.left) / r.width, y: (e.clientY - r.top) / r.height});
  if(scr.click) send({action: 'click', button: 'left'});
});
// Перетаскивание окна за заголовок
const box = $('screenBox'), head = $('boxHead'); let off = null;
function clampBox(){
  const r = box.getBoundingClientRect();
  box.style.left = Math.max(0, Math.min(window.innerWidth - r.width, r.left)) + 'px';
  box.style.top = Math.max(0, Math.min(window.innerHeight - 60, r.top)) + 'px';
}
head.addEventListener('touchstart', e => {
  if(e.target.tagName === 'BUTTON') return;
  const t = e.touches[0], r = box.getBoundingClientRect(); off = {x: t.clientX - r.left, y: t.clientY - r.top};
}, {passive: true});
head.addEventListener('touchmove', e => {
  if(!off) return; e.preventDefault();
  const t = e.touches[0];
  box.style.left = (t.clientX - off.x) + 'px'; box.style.top = (t.clientY - off.y) + 'px'; clampBox();
}, {passive: false});
head.addEventListener('touchend', () => { off = null; });

/* ---------- Просмотр экрана ПК на весь экран ---------- */
const V = {open: false, z: 1, tx: 0, ty: 0, rot: store.get('vrot', 0), mode: store.get('vmode', 'tap'), preset: store.get('vpreset', 'hd'),
  follow: store.get('vfollow', true), paused: false, touching: false, cssW: 1, cssH: 1, bw: 1, bh: 1, SW: 1, SH: 1, frames: 0, bytes: 0};
const vwrap = $('viewer'), vstage = $('vstage'), vcontent = $('vcontent');
const VMODES = {
  tap: ['👆', 'Тап', 'Тап — клик, удержание — правый клик. Два пальца — зум и сдвиг'],
  view: ['🔍', 'Лупа', 'Только просмотр. Двойной тап — приблизить'],
  pad: ['🖱', 'Тачпад', 'Палец двигает курсор, два пальца — скролл. Зум — кнопками ＋ −']
};
const VPRESETS = ['fast', 'balanced', 'quality', 'hd', 'native'];
const VPN = {fast: ['⚡', 'Быстро'], balanced: ['⚖️', 'Баланс'], quality: ['💎', 'Чётко'], hd: ['🖼', 'HD'], native: ['🔬', 'Макс']};
let vTimer = 0;

function clampView(){
  const cw = V.bw * V.z, ch = V.bh * V.z;
  V.tx = cw <= V.SW ? (V.SW - cw) / 2 : Math.min(0, Math.max(V.SW - cw, V.tx));
  V.ty = ch <= V.SH ? (V.SH - ch) / 2 : Math.min(0, Math.max(V.SH - ch, V.ty));
}
function applyView(){
  clampView();
  vcontent.style.transform = 'translate3d(' + V.tx + 'px,' + V.ty + 'px,0) scale(' + V.z + ')';
}
function layoutViewer(){
  const SW = vstage.clientWidth, SH = vstage.clientHeight, fw = cv.width, fh = cv.height;
  if(!SW || !SH || !fw || !fh) return;
  const rot = V.rot === 90;
  const fit = rot ? Math.min(SW / fh, SH / fw) : Math.min(SW / fw, SH / fh);
  V.SW = SW; V.SH = SH; V.cssW = fw * fit; V.cssH = fh * fit;
  V.bw = rot ? V.cssH : V.cssW; V.bh = rot ? V.cssW : V.cssH;
  cv.style.width = V.cssW + 'px'; cv.style.height = V.cssH + 'px';
  cv.style.transform = rot ? 'translate(' + V.bw + 'px,0) rotate(90deg)' : 'none';
  vcontent.style.width = V.bw + 'px'; vcontent.style.height = V.bh + 'px';
  applyView();
}
function zoomAt(cx, cy, nz){
  nz = Math.max(1, Math.min(8, nz));
  const k = nz / V.z; V.tx = cx - (cx - V.tx) * k; V.ty = cy - (cy - V.ty) * k; V.z = nz; applyView();
}
// экран телефона -> координаты кадра 0..1 (с учётом зума и поворота)
function toFrame(cx, cy){
  const u = (cx - V.tx) / V.z, v = (cy - V.ty) / V.z;
  let nx, ny;
  if(V.rot === 90){ nx = v / V.cssW; ny = (V.cssH - u) / V.cssH; } else { nx = u / V.cssW; ny = v / V.cssH; }
  return {x: nx, y: ny, inside: nx >= 0 && nx <= 1 && ny >= 0 && ny <= 1};
}
function fromFrame(nx, ny){
  const a = nx * V.cssW, b = ny * V.cssH;
  const u = V.rot === 90 ? V.cssH - b : a, v = V.rot === 90 ? a : b;
  return {x: V.tx + u * V.z, y: V.ty + v * V.z};
}
// Слежение за курсором в режиме «Тачпад»
function onCursor(m){
  if(!V.open || !V.follow || V.mode !== 'pad' || V.z <= 1.05 || V.touching) return;
  const p = fromFrame(m.x, m.y); let dx = 0, dy = 0;
  if(p.x < 50) dx = 50 - p.x; else if(p.x > V.SW - 50) dx = V.SW - 50 - p.x;
  if(p.y < 90) dy = 90 - p.y; else if(p.y > V.SH - 120) dy = V.SH - 120 - p.y;
  if(dx || dy){ V.tx += dx; V.ty += dy; applyView(); }
}

const vg = {n: 0, t0: 0, sx: 0, sy: 0, lx: 0, ly: 0, moved: false, long: false, d0: 0, mx: 0, my: 0, mv: 0,
  lastTap: 0, lastTapX: 0, lastTapY: 0, lp: 0, accX: 0, accY: 0, raf: 0};
function vFlush(){
  vg.raf = 0;
  const ix = Math.trunc(vg.accX), iy = Math.trunc(vg.accY);
  if(ix || iy){ vg.accX -= ix; vg.accY -= iy; send({action: 'move', dx: ix, dy: iy}); }
}
function vRipple(x, y){
  const r = document.createElement('i'); r.className = 'rip'; r.style.left = x + 'px'; r.style.top = y + 'px';
  vwrap.appendChild(r); setTimeout(() => r.remove(), 500);
}
function vTap(x, y){
  const f = toFrame(x, y), now = Date.now();
  if(V.mode === 'tap'){
    if(f.inside){ send({action: 'move_abs', x: f.x, y: f.y}); send({action: 'click', button: 'left'}); vRipple(x, y); }
  } else if(V.mode === 'view'){
    if(now - vg.lastTap < 320 && Math.hypot(x - vg.lastTapX, y - vg.lastTapY) < 40){
      if(V.z > 1.05){ V.z = 1; applyView(); } else zoomAt(x, y, 2.6);
      vg.lastTap = 0;
    } else { vg.lastTap = now; vg.lastTapX = x; vg.lastTapY = y; }
  } else { send({action: 'click', button: 'left'}); }
}
vstage.addEventListener('touchstart', e => {
  e.preventDefault(); V.touching = true;
  const ts = e.touches;
  if(ts.length === 1){
    vg.n = 1; vg.t0 = Date.now(); vg.sx = vg.lx = ts[0].clientX; vg.sy = vg.ly = ts[0].clientY;
    vg.moved = false; vg.long = false; vg.accX = vg.accY = 0; clearTimeout(vg.lp);
    if(V.mode === 'tap'){
      vg.lp = setTimeout(() => {
        if(!vg.moved && vg.n === 1){
          vg.long = true; const f = toFrame(vg.sx, vg.sy);
          if(f.inside){ send({action: 'move_abs', x: f.x, y: f.y}); send({action: 'click', button: 'right'}); vRipple(vg.sx, vg.sy); }
        }
      }, 550);
    }
  } else {
    clearTimeout(vg.lp); vg.n = 2;
    const a = ts[0], b = ts[1];
    vg.d0 = Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY);
    vg.mx = (a.clientX + b.clientX) / 2; vg.my = (a.clientY + b.clientY) / 2; vg.mv = 0; pm.sc = 0;
  }
}, {passive: false});
vstage.addEventListener('touchmove', e => {
  e.preventDefault();
  const ts = e.touches;
  if(ts.length >= 2 && vg.n >= 2){
    const a = ts[0], b = ts[1], d = Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY);
    const mx = (a.clientX + b.clientX) / 2, my = (a.clientY + b.clientY) / 2, dmx = mx - vg.mx, dmy = my - vg.my;
    vg.mv += Math.abs(dmx) + Math.abs(dmy) + Math.abs(d - vg.d0); if(vg.mv > 10) vg.moved = true;
    if(V.mode === 'pad'){
      scrollBy(V.rot === 90 ? dmx : -dmy);
    } else {
      const nz = Math.max(1, Math.min(8, V.z * (vg.d0 > 0 ? d / vg.d0 : 1))), k = nz / V.z;
      V.tx = mx - (vg.mx - V.tx) * k; V.ty = my - (vg.my - V.ty) * k; V.z = nz; applyView();
    }
    vg.d0 = d; vg.mx = mx; vg.my = my;
    return;
  }
  if(ts.length === 1 && vg.n === 1){
    const x = ts[0].clientX, y = ts[0].clientY, dx = x - vg.lx, dy = y - vg.ly; vg.lx = x; vg.ly = y;
    if(!vg.moved && Math.hypot(x - vg.sx, y - vg.sy) > 8){ vg.moved = true; clearTimeout(vg.lp); }
    if(V.mode === 'pad'){
      const v = Math.hypot(dx, dy), gn = S.sens * (S.accel ? 1 + Math.min(v / 18, 1.6) : 1);
      vg.accX += (V.rot === 90 ? dy : dx) * gn; vg.accY += (V.rot === 90 ? -dx : dy) * gn;
      if(!vg.raf) vg.raf = requestAnimationFrame(vFlush);
    } else if(V.z > 1.001 && vg.moved){
      V.tx += dx; V.ty += dy; applyView();
    }
  }
}, {passive: false});
vstage.addEventListener('touchend', e => {
  e.preventDefault();
  const ts = e.touches;
  if(ts.length === 0){
    V.touching = false; clearTimeout(vg.lp); vFlush();
    if(!vg.moved && !vg.long && Date.now() - vg.t0 < 300){
      if(vg.n === 1) vTap(vg.sx, vg.sy);
      else if(vg.n >= 2 && V.mode === 'pad') send({action: 'click', button: 'right'});
    }
    vg.n = 0;
  } else if(ts.length === 1 && vg.n >= 2 && V.mode !== 'pad'){
    vg.n = 1; vg.moved = true; vg.lx = vg.sx = ts[0].clientX; vg.ly = vg.sy = ts[0].clientY;
  }
}, {passive: false});
vstage.addEventListener('touchcancel', () => { vg.n = 0; V.touching = false; clearTimeout(vg.lp); });

function updMode(){ const d = VMODES[V.mode]; $('vModeIc').textContent = d[0]; $('vModeTx').textContent = d[1]; }
function updQ(){ const d = VPN[V.preset]; $('vQIc').textContent = d[0]; $('vQTx').textContent = d[1]; }
function updToggles(){
  $('vFollow').classList.toggle('on', V.follow);
  $('vFreeze').classList.toggle('on', V.paused);
  $('vFreezeIc').textContent = V.paused ? '▶️' : '❄️'; $('vFreezeTx').textContent = V.paused ? 'Пуск' : 'Пауза';
}
function refreshViewerMon(){
  $('vMon').style.display = scr.monitors > 1 ? '' : 'none'; $('vMon').textContent = '🖥' + (scr.monitor + 1);
}
function updStats(){
  $('vstats').textContent = V.frames + ' к/с · ' + Math.round(V.bytes / 1024) + ' КБ/с';
  V.frames = 0; V.bytes = 0;
}

function openViewer(){
  if(V.open) return;
  if(!scr.on) startScreen(true);
  V.open = true; V.z = 1; V.paused = false; V.frames = 0; V.bytes = 0;
  boxHide();
  vcontent.appendChild(cv); cv.removeAttribute('style');
  vwrap.classList.remove('noui'); vwrap.classList.add('vis');
  void vwrap.offsetWidth; vwrap.classList.add('on');
  try{
    const rq = vwrap.requestFullscreen || vwrap.webkitRequestFullscreen;
    if(rq && !document.fullscreenElement && !document.webkitFullscreenElement){ const p = rq.call(vwrap); if(p && p.catch) p.catch(() => {}); }
  }catch(e){}
  scrSend({t: 'cfg', preset: V.preset, paused: false});
  updMode(); updQ(); updToggles(); refreshViewerMon(); layoutViewer();
  clearInterval(vTimer); vTimer = setInterval(updStats, 1000);
}
function closeViewer(noBox){
  if(!V.open) return;
  V.open = false; clearInterval(vTimer);
  vwrap.classList.remove('on');
  try{
    const ex = document.exitFullscreen || document.webkitExitFullscreen;
    if((document.fullscreenElement || document.webkitFullscreenElement) && ex) ex.call(document);
  }catch(e){}
  if(document.activeElement && document.activeElement.blur) document.activeElement.blur();
  scrSend({t: 'cfg', preset: S.preset, paused: false});
  setTimeout(() => {
    if(V.open) return;
    box.appendChild(cv); cv.removeAttribute('style'); vwrap.classList.remove('vis');
    if(scr.on && !noBox) boxShow();
  }, 320);
}

$('vClose').addEventListener('click', stopScreen);
$('vMini').addEventListener('click', () => closeViewer(false));
$('vMode').addEventListener('click', () => {
  const o = ['tap', 'view', 'pad']; V.mode = o[(o.indexOf(V.mode) + 1) % 3]; store.set('vmode', V.mode); updMode(); toast(VMODES[V.mode][2]);
});
$('vQ').addEventListener('click', () => {
  V.preset = VPRESETS[(VPRESETS.indexOf(V.preset) + 1) % VPRESETS.length]; store.set('vpreset', V.preset); updQ();
  scrSend({t: 'cfg', preset: V.preset}); toast('Качество: ' + VPN[V.preset][1]);
});
$('vRot').addEventListener('click', () => {
  V.rot = V.rot === 90 ? 0 : 90; store.set('vrot', V.rot); V.z = 1; layoutViewer();
  toast(V.rot ? 'Экран ПК повёрнут: удобно держать телефон вертикально' : 'Обычная ориентация');
});
$('vFollow').addEventListener('click', () => {
  V.follow = !V.follow; store.set('vfollow', V.follow); updToggles(); toast(V.follow ? 'Вид следует за курсором (режим «Тачпад»)' : 'Слежение выключено');
});
$('vFreeze').addEventListener('click', () => { V.paused = !V.paused; scrSend({t: 'cfg', paused: V.paused}); updToggles(); });
$('vShot').addEventListener('click', () => {
  cv.toBlob(b => {
    if(!b){ toast('Не удалось сохранить снимок'); return; }
    const url = URL.createObjectURL(b), a = document.createElement('a');
    a.href = url; a.download = 'pc-screen-' + Date.now() + '.jpg'; document.body.appendChild(a); a.click();
    setTimeout(() => { URL.revokeObjectURL(url); a.remove(); }, 3000);
    toast('Снимок готов');
  }, 'image/jpeg', 0.95);
});
$('vKeysBtn').addEventListener('click', () => {
  const k = $('vkeys'); k.classList.toggle('on'); $('vKeysBtn').classList.toggle('on', k.classList.contains('on'));
  if(k.classList.contains('on')) setTimeout(() => $('vtxt').focus(), 50); else if(document.activeElement) document.activeElement.blur();
});
$('vHide').addEventListener('click', () => vwrap.classList.add('noui'));
$('vShow').addEventListener('click', () => vwrap.classList.remove('noui'));
$('vMon').addEventListener('click', () => {
  if(scr.monitors < 2) return;
  scr.monitor = (scr.monitor + 1) % scr.monitors; $('bxMon').textContent = scr.monitor + 1; scrSend({t: 'cfg', monitor: scr.monitor}); refreshViewerMon();
});
$('vZoomIn').addEventListener('click', () => zoomAt(V.SW / 2, V.SH / 2, V.z * 1.6));
$('vZoomOut').addEventListener('click', () => zoomAt(V.SW / 2, V.SH / 2, V.z / 1.6));
$('vFit').addEventListener('click', () => { V.z = 1; applyView(); });
function vType(enter){
  const t = $('vtxt').value;
  if(t) send({action: 'type', text: t, enter: enter}); else if(enter) send({action: 'key', key: 'enter'});
  $('vtxt').value = '';
}
$('vSend').addEventListener('click', () => vType(false));
$('vSendEnter').addEventListener('click', () => vType(true));
$('vtxt').addEventListener('keydown', e => { if(e.key === 'Enter'){ e.preventDefault(); vType(true); } });

// Картинка в картинке (Safari): экран ПК превращается в видео и уходит в плавающее окно поверх других приложений
const pipVideo = document.createElement('video');
pipVideo.muted = true; pipVideo.playsInline = true;
pipVideo.setAttribute('playsinline', ''); pipVideo.setAttribute('webkit-playsinline', '');
pipVideo.style.cssText = 'position:fixed;left:0;top:0;width:4px;height:4px;opacity:0;pointer-events:none';
document.body.appendChild(pipVideo);
async function togglePip(){
  try{
    if(document.pictureInPictureElement && document.exitPictureInPicture){ await document.exitPictureInPicture(); return; }
    if(pipVideo.webkitPresentationMode === 'picture-in-picture'){ pipVideo.webkitSetPresentationMode('inline'); return; }
    if(!cv.captureStream){ toast('PiP требует iOS 15+ (нет captureStream)'); return; }
    if(!pipVideo.srcObject) pipVideo.srcObject = cv.captureStream(30);
    await pipVideo.play();
    if(pipVideo.requestPictureInPicture) await pipVideo.requestPictureInPicture();
    else if(pipVideo.webkitSupportsPresentationMode && pipVideo.webkitSupportsPresentationMode('picture-in-picture')) pipVideo.webkitSetPresentationMode('picture-in-picture');
    else toast('Картинка в картинке не поддерживается');
  }catch(e){ toast('PiP недоступен' + (e && e.name ? ': ' + e.name : '')); }
}
$('vPip').addEventListener('click', togglePip);

function relayout(){ if(V.open) setTimeout(layoutViewer, 60); }
window.addEventListener('resize', relayout);
window.addEventListener('orientationchange', () => setTimeout(relayout, 300));
if(window.visualViewport) window.visualViewport.addEventListener('resize', relayout);

/* ---------- Файловый менеджер ---------- */
function el(tag, cls, text){ const e = document.createElement(tag); if(cls) e.className = cls; if(text !== undefined) e.textContent = text; return e; }
const F = {path: store.get('fpath', ''), parent: null, items: [], sort: store.get('fsort', 'name'), hidden: false, loaded: false, readonly: false};
const KINDS = {img: 'jpg jpeg png gif webp bmp', vid: 'mp4 m4v mov webm', aud: 'mp3 m4a wav flac ogg aac', pdf: 'pdf', txt: 'txt log md json xml csv ini'};
const EXT = {}; Object.keys(KINDS).forEach(k => KINDS[k].split(' ').forEach(e => { EXT[e] = k; }));
const ICON = {dir: '📁', drive: '💽', place: '⭐', img: '🖼', vid: '🎬', aud: '🎵', pdf: '📕', txt: '📄', file: '📦'};
const SORTN = {name: 'Имя', date: 'Дата', size: 'Размер'};
function kindOf(n){ const i = n.lastIndexOf('.'); return i < 0 ? 'file' : (EXT[n.slice(i + 1).toLowerCase()] || 'file'); }
function fmtSize(b){
  if(b < 1024) return Math.round(b) + ' Б';
  const u = ['КБ', 'МБ', 'ГБ', 'ТБ']; let i = -1;
  do{ b /= 1024; i++; }while(b >= 1024 && i < 3);
  return b.toFixed(b < 10 ? 1 : 0) + ' ' + u[i];
}
function fmtDate(t){
  const d = new Date(t * 1000), p = n => ('0' + n).slice(-2);
  return p(d.getDate()) + '.' + p(d.getMonth() + 1) + '.' + String(d.getFullYear()).slice(2) + ' ' + p(d.getHours()) + ':' + p(d.getMinutes());
}
function fmtUp(s){ const d = Math.floor(s / 86400), h = Math.floor(s % 86400 / 3600), m = Math.floor(s % 3600 / 60); return (d ? d + ' д ' : '') + h + ' ч ' + m + ' мин'; }
const fApi = (p, q) => '/api/fs/' + p + '?' + Object.keys(q).map(k => k + '=' + encodeURIComponent(q[k])).join('&');
const fsJoin = (dir, name) => /[\\\/]$/.test(dir) ? dir + name : dir + '\\' + name;

function fsLoad(path){
  fetch(fApi('list', {path: path, hidden: F.hidden ? 1 : 0}))
    .then(r => { if(r.status === 401){ location.reload(); throw 0; } return r.json(); })
    .then(j => {
      if(j.error){ toast(j.error); if(path) fsLoad(''); return; }
      F.path = j.path; F.parent = j.parent; F.items = j.items; F.readonly = j.readonly; F.loaded = true;
      store.set('fpath', F.path); fsRender();
    }).catch(e => { if(e !== 0) toast('Нет связи с ПК'); });
}
function fsRender(){
  $('fPath').textContent = F.path || 'Этот компьютер';
  $('fSort').textContent = SORTN[F.sort];
  const list = $('fList'); list.textContent = '';
  const items = F.items.slice(), key = F.sort, root = !F.path;
  if(!root) items.sort((a, b) => (b.dir - a.dir) || (key === 'date' ? b.mtime - a.mtime : key === 'size' ? b.size - a.size : a.name.toLowerCase().localeCompare(b.name.toLowerCase(), 'ru')));
  if(!items.length){ const h = el('div', 'hint', 'Папка пуста'); h.style.padding = '16px'; list.appendChild(h); return; }
  items.forEach(it => {
    const full = root ? it.path : fsJoin(F.path, it.name), kind = root ? it.kind : (it.dir ? 'dir' : kindOf(it.name));
    const row = el('div', 'frow'), ic = el('div', 'fic');
    if(kind === 'img' && it.size < 30e6){
      const im = el('img'); im.loading = 'lazy'; im.src = fApi('thumb', {path: full, m: it.mtime});
      im.onerror = () => { ic.textContent = ICON.img; }; ic.appendChild(im);
    } else ic.textContent = ICON[kind] || ICON.file;
    const tx = el('div', 'ftx'); tx.appendChild(el('div', 'fn', it.name));
    tx.appendChild(el('div', 'fm', root ? (it.meta || '') : (it.dir ? fmtDate(it.mtime) : fmtSize(it.size) + ' · ' + fmtDate(it.mtime))));
    row.appendChild(ic); row.appendChild(tx);
    if(!root){ const mb = el('button', 'fmore', '⋯'); mb.onclick = e => { e.stopPropagation(); fsSheet(it, full); }; row.appendChild(mb); }
    row.onclick = () => (root || it.dir) ? fsLoad(full) : fsSheet(it, full);
    list.appendChild(row);
  });
}
function fsOp(op, path, extra){
  fetch('/api/fs/op', {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(Object.assign({op: op, path: path}, extra || {}))})
    .then(r => r.json()).then(j => {
      toast(j.ok ? (j.msg || 'Готово') : (j.error || 'Ошибка'));
      if(j.ok && (op === 'mkdir' || op === 'rename' || op === 'delete')) fsLoad(F.path);
    }).catch(() => toast('Нет связи с ПК'));
}
function fsDownload(p){
  const a = document.createElement('a'); a.href = fApi('file', {path: p, dl: 1}); a.download = ''; document.body.appendChild(a); a.click(); a.remove();
}
function fsPreview(p, kind, name){
  const body = $('fpBody'); body.textContent = '';
  const url = fApi('file', {path: p});
  let node;
  if(kind === 'img'){ node = el('img'); node.src = url; }
  else { node = el(kind === 'vid' ? 'video' : 'audio'); node.src = url; node.controls = true; node.autoplay = true; node.setAttribute('playsinline', ''); if(kind === 'aud') node.style.width = '90%'; }
  body.appendChild(node); $('fpreview').classList.add('on');
}
function closePreview(){
  const v = $('fpBody').firstChild; if(v && v.pause) v.pause();
  $('fpBody').textContent = ''; $('fpreview').classList.remove('on');
}
function closeSheet(){ $('fsheetBg').classList.remove('on'); }
function fsSheet(it, full){
  $('fsheetTitle').textContent = it.name; const box = $('fsheetBtns'); box.textContent = '';
  const add = (label, fn, cls) => { const b = el('button', 'k ' + (cls || ''), label); b.onclick = () => { closeSheet(); fn(); }; box.appendChild(b); };
  const k = it.dir ? 'dir' : kindOf(it.name);
  if(k === 'img' || k === 'vid' || k === 'aud') add('👁 Смотреть / слушать здесь', () => fsPreview(full, k, it.name));
  else if(k === 'pdf' || k === 'txt') add('👁 Открыть в Safari', () => window.open(fApi('file', {path: full}), '_blank'));
  if(k === 'txt' || (k === 'file' && /\.(txt|log|md|json|ini|cfg|csv|xml|py|js|html|css|bat|cmd)$/i.test(it.name))){
    add('✏️ Редактировать текст', () => fsEdit(full, it.name));
  }
  if(!it.dir) add('⬇️ Скачать на телефон', () => fsDownload(full));
  add('🖥 Открыть на ПК', () => fsOp('open', full));
  add('📂 Показать в проводнике', () => fsOp('reveal', full));
  if(!F.readonly){
    add('✏️ Переименовать', () => { const n = prompt('Новое имя:', it.name); if(n && n !== it.name) fsOp('rename', full, {name: n}); });
    add('🗑 В корзину', () => { if(confirm('Переместить в корзину «' + it.name + '»?')) fsOp('delete', full); }, 'warn');
  }
  $('fsheetBg').classList.add('on');
}
let _editPath = '';
function fsEdit(path, name){
  _editPath = path;
  $('feName').textContent = name;
  $('feText').value = 'Загрузка…';
  $('fedit').style.display = 'flex';
  fetch(fApi('text', {path: path})).then(r => r.json()).then(j => {
    if(j.error){ toast(j.error); $('fedit').style.display = 'none'; return; }
    $('feText').value = j.text || '';
  }).catch(() => { toast('Не удалось открыть'); $('fedit').style.display = 'none'; });
}
$('feClose').addEventListener('click', () => { $('fedit').style.display = 'none'; });
$('feSave').addEventListener('click', () => {
  if(!_editPath) return;
  fetch('/api/fs/text', {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify({path: _editPath, text: $('feText').value})})
    .then(r => r.json()).then(j => {
      toast(j.ok ? (j.msg || 'Сохранено') : (j.error || 'Ошибка'));
      if(j.ok) $('fedit').style.display = 'none';
    }).catch(() => toast('Нет связи'));
});
function fsUpload(files){
  const list = Array.prototype.slice.call(files); let i = 0;
  const prog = $('fProg'), bar = $('fProgBar'), txt = $('fProgTx'); prog.style.display = 'block';
  const next = () => {
    if(i >= list.length){ prog.style.display = 'none'; bar.style.width = '0'; toast('Загружено файлов: ' + list.length); fsLoad(F.path); return; }
    const f = list[i++], x = new XMLHttpRequest();
    x.open('POST', fApi('upload', {dir: F.path, name: f.name}));
    x.upload.onprogress = e => {
      if(!e.lengthComputable) return; const pc = Math.round(e.loaded / e.total * 100);
      bar.style.width = pc + '%'; txt.textContent = f.name + ' · ' + pc + '% (' + i + '/' + list.length + ')';
    };
    x.onload = () => { if(x.status !== 200){ let m = 'Ошибка загрузки'; try{ m = JSON.parse(x.responseText).error || m; }catch(e){} toast(m + ': ' + f.name); } next(); };
    x.onerror = () => { prog.style.display = 'none'; toast('Обрыв связи при загрузке'); };
    x.send(f);
  };
  next();
}
$('fUp').addEventListener('click', () => { if(F.path) fsLoad(F.parent || ''); else toast('Это верхний уровень'); });
$('fHome').addEventListener('click', () => fsLoad(''));
$('fNew').addEventListener('click', () => {
  if(!F.path){ toast('Сначала откройте папку'); return; } if(F.readonly){ toast('Режим «только чтение»'); return; }
  const n = prompt('Имя новой папки:'); if(n) fsOp('mkdir', F.path, {name: n});
});
$('fUpload').addEventListener('click', () => {
  if(!F.path){ toast('Сначала откройте папку на ПК'); return; } if(F.readonly){ toast('Режим «только чтение»'); return; }
  $('fPick').click();
});
$('fPick').addEventListener('change', e => { if(e.target.files.length) fsUpload(e.target.files); e.target.value = ''; });
$('fSort').addEventListener('click', () => { const o = ['name', 'date', 'size']; F.sort = o[(o.indexOf(F.sort) + 1) % 3]; store.set('fsort', F.sort); fsRender(); });
$('fHid').addEventListener('click', () => { F.hidden = !F.hidden; $('fHid').classList.toggle('on', F.hidden); fsLoad(F.path); });
$('fsheetClose').addEventListener('click', closeSheet);
$('fsheetBg').addEventListener('click', e => { if(e.target === $('fsheetBg')) closeSheet(); });
$('fpClose').addEventListener('click', closePreview);

/* ---------- Система: нагрузка, процессы, ярлыки, микшер ---------- */
let sysTimer = 0, sysSort = 'cpu';
function onTab(name){
  if(name === 'files' && !F.loaded) fsLoad(F.path);
  clearInterval(sysTimer);
  if(name === 'sys'){ sysPoll(); sysTimer = setInterval(sysPoll, 2000); }
  if(name === 'media') send({action: 'sessions'});
}
function sysPoll(){ send({action: 'sysinfo', sort: sysSort}); }
function bar(label, val, text, color){
  const r = el('div', 'srow'), t = el('div', 't'); t.appendChild(el('span', '', label)); t.appendChild(el('span', '', text)); r.appendChild(t);
  const b = el('div', 'bar'), i = el('i'); i.style.width = Math.max(0, Math.min(100, val)) + '%'; if(color) i.style.background = color;
  b.appendChild(i); r.appendChild(b); return r;
}
function renderSys(m){
  const box = $('sysBars'); box.textContent = '';
  if(m.error){ box.appendChild(el('div', 'hint', m.error)); return; }
  box.appendChild(bar('Процессор', m.cpu, Math.round(m.cpu) + '%', m.cpu > 85 ? 'var(--red)' : ''));
  const rp = m.ram.used / m.ram.total * 100;
  box.appendChild(bar('Память', rp, fmtSize(m.ram.used) + ' из ' + fmtSize(m.ram.total), rp > 90 ? 'var(--red)' : ''));
  m.disks.forEach(d => box.appendChild(bar('Диск ' + d.name, d.used / d.total * 100, fmtSize(d.used) + ' из ' + fmtSize(d.total), 'var(--teal)')));
  box.appendChild(el('div', 'hint', '⬇ ' + fmtSize(m.down) + '/с   ⬆ ' + fmtSize(m.up) + '/с   ·   работает ' + fmtUp(m.uptime) +
    (m.battery ? '   ·   🔋 ' + m.battery.pct + '%' + (m.battery.plugged ? ' (заряжается)' : '') : '')));
  const pl = $('procList'); pl.textContent = '';
  m.procs.forEach(p => {
    const row = el('div', 'prow'); row.appendChild(el('span', 'pn', p.name));
    row.appendChild(el('span', 'pv', p.cpu.toFixed(1) + '%')); row.appendChild(el('span', 'pv', fmtSize(p.mem)));
    const kb = el('button', '', '✕');
    kb.onclick = () => { if(confirm('Завершить «' + p.name + '»?')){ send({action: 'kill', pid: p.pid}); setTimeout(sysPoll, 800); } };
    row.appendChild(kb); pl.appendChild(row);
  });
}
$('procSort').addEventListener('click', () => { sysSort = sysSort === 'cpu' ? 'mem' : 'cpu'; $('procSort').textContent = sysSort === 'cpu' ? 'по CPU' : 'по памяти'; sysPoll(); });
$('chkAwake').addEventListener('change', () => send({action: 'keep_awake', on: $('chkAwake').checked}));
function renderShortcuts(names){
  const g = $('shortGrid'); g.textContent = '';
  names.forEach((n, i) => { const b = el('button', 'k', n); b.onclick = () => { send({action: 'run_shortcut', index: i}); toast('Запускаю: ' + n); }; g.appendChild(b); });
}
const sendSess = throttle((pid, v) => send({action: 'session_vol', pid: pid, value: v}), 150);
function renderSessions(items){
  const box = $('mixList'); box.textContent = '';
  if(!items.length){ box.appendChild(el('div', 'hint', 'Сейчас нет приложений со звуком')); return; }
  items.forEach(s => {
    const row = el('div', 'slrow'), nm = el('span', '', s.name);
    nm.style.cssText = 'flex:0 0 88px;font-size:13px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap';
    const r = el('input'); r.type = 'range'; r.min = 0; r.max = 100; r.value = s.vol; paint(r);
    const v = el('span', 'val', s.vol + '%');
    r.addEventListener('input', () => { v.textContent = r.value + '%'; paint(r); sendSess(s.pid, +r.value); });
    row.appendChild(nm); row.appendChild(r); row.appendChild(v); box.appendChild(row);
  });
}
$('mixRefresh').addEventListener('click', () => send({action: 'sessions'}));
qa('[data-timer]').forEach(b => b.addEventListener('click', () => {
  const m = +b.dataset.timer;
  if(confirm('Выключить ПК через ' + m + ' мин?')){ send({action: 'shutdown_in', minutes: m}); toast('ПК выключится через ' + m + ' мин'); }
}));

/* ---------- Звук ПК -> телефон (Web Audio) ---------- */
const aud = {on: false, ws: null, ctx: null, gain: null, next: 0, rate: 48000, ch: 2, keep: null, wav: null};
function setAudStat(s){ $('audStat').textContent = s; }
function silentWav(){
  const n = 8000, buf = new ArrayBuffer(44 + n * 2), v = new DataView(buf);
  const s = (o, t) => { for(let i = 0; i < t.length; i++) v.setUint8(o + i, t.charCodeAt(i)); };
  s(0, 'RIFF'); v.setUint32(4, 36 + n * 2, true); s(8, 'WAVE'); s(12, 'fmt '); v.setUint32(16, 16, true);
  v.setUint16(20, 1, true); v.setUint16(22, 1, true); v.setUint32(24, 8000, true); v.setUint32(28, 16000, true);
  v.setUint16(32, 2, true); v.setUint16(34, 16, true); s(36, 'data'); v.setUint32(40, n * 2, true);
  return URL.createObjectURL(new Blob([buf], {type: 'audio/wav'}));
}
// Беззвучный <audio> переводит iOS в режим «воспроизведение»: звук не глохнет от переключателя «без звука»
function keepAlive(on){
  if(on){
    if(!aud.keep){ aud.wav = silentWav(); aud.keep = new Audio(aud.wav); aud.keep.loop = true; }
    const p = aud.keep.play(); if(p && p.catch) p.catch(() => {});
  } else if(aud.keep){ aud.keep.pause(); }
}
function playPcm(buf){
  const ctx = aud.ctx; if(!ctx) return;
  const i16 = new Int16Array(buf), ch = aud.ch, frames = Math.floor(i16.length / ch);
  if(!frames) return;
  const now = ctx.currentTime;
  if(aud.next < now + 0.02) aud.next = now + 0.12;         // буфер опустел — пересинхронизация с запасом 120 мс
  else if(aud.next - now > 0.45) return;                   // накопилась задержка — пропускаем кусок
  const ab = ctx.createBuffer(ch, frames, aud.rate);
  for(let c = 0; c < ch; c++){
    const out = ab.getChannelData(c);
    for(let i = 0, j = c; i < frames; i++, j += ch) out[i] = i16[j] / 32768;
  }
  const src = ctx.createBufferSource(); src.buffer = ab; src.connect(aud.gain);
  src.start(aud.next); aud.next += ab.duration;
}
function openAudioWs(){
  if(aud.ws && aud.ws.readyState <= 1) return;
  const w = new WebSocket(proto + location.host + '/ws_audio'); w.binaryType = 'arraybuffer'; aud.ws = w;
  w.onmessage = ev => {
    if(typeof ev.data === 'string'){
      let m; try{ m = JSON.parse(ev.data); }catch(e){ return; }
      if(m.t === 'fmt'){ aud.rate = m.rate; aud.ch = m.channels; setAudStat('Играет звук с ПК (' + m.rate + ' Гц)'); }
      else if(m.t === 'error'){ toast(m.msg); stopAudio(); setAudStat(m.msg); }
      return;
    }
    playPcm(ev.data);
  };
  w.onclose = () => { if(aud.on && aud.ws === w) setTimeout(() => { if(aud.on) openAudioWs(); }, 1000); };
}
function startAudio(){
  const AC = window.AudioContext || window.webkitAudioContext;
  if(!AC){ toast('Этот браузер не поддерживает Web Audio'); return; }
  aud.on = true; $('chipAudio').classList.add('on');
  if(!aud.ctx){
    aud.ctx = new AC(); aud.gain = aud.ctx.createGain(); aud.gain.gain.value = S.gain; aud.gain.connect(aud.ctx.destination);
  }
  if(aud.ctx.resume) aud.ctx.resume();
  try{ if(navigator.audioSession) navigator.audioSession.type = 'playback'; }catch(e){}
  try{ const b = aud.ctx.createBuffer(1, 1, 22050), s = aud.ctx.createBufferSource(); s.buffer = b; s.connect(aud.ctx.destination); s.start(0); }catch(e){}
  keepAlive(true); aud.next = 0; setAudStat('Подключение…'); openAudioWs();
}
function stopAudio(){
  aud.on = false; $('chipAudio').classList.remove('on');
  if(aud.ws){ const w = aud.ws; aud.ws = null; try{ w.close(); }catch(e){} }
  keepAlive(false); aud.next = 0;
  if(aud.ctx && aud.ctx.suspend) aud.ctx.suspend();
  setAudStat('Выключен — нажмите «Звук ПК» вверху');
}
$('chipAudio').addEventListener('click', () => aud.on ? stopAudio() : startAudio());
$('gain').value = Math.round(S.gain * 100); $('gainVal').textContent = Math.round(S.gain * 100) + '%'; paint($('gain'));
$('gain').addEventListener('input', () => {
  S.gain = $('gain').value / 100; $('gainVal').textContent = $('gain').value + '%'; paint($('gain')); store.set('gain', S.gain);
  if(aud.gain) aud.gain.gain.value = S.gain;
});
})();
</script>
</body>
</html>
"""


@app.get('/qr')
async def qr_page(request: Request):
    """Страница с QR-кодом для быстрого подключения с телефона."""
    ip = local_ip()
    url = 'http://%s:%d' % (ip, PORT)
    # Пробуем сгенерить PNG через публичный API (если нет интернета — просто текст)
    img_html = '<p style="color:#8a909b">QR не загрузился (нет интернета на ПК). Введи адрес руками.</p>'
    try:
        import urllib.request
        from urllib.parse import quote as uq
        api = 'https://api.qrserver.com/v1/create-qr-code/?size=280x280&margin=12&data=' + uq(url)
        data = urllib.request.urlopen(api, timeout=4).read()
        import base64
        b64 = base64.b64encode(data).decode('ascii')
        img_html = '<img src="data:image/png;base64,%s" width="280" height="280" alt="QR" style="border-radius:16px;background:#fff;padding:8px">' % b64
    except Exception:
        pass
    html = '''<!DOCTYPE html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>QR — Пульт ПК</title>
<style>body{margin:0;min-height:100vh;display:flex;flex-direction:column;align-items:center;justify-content:center;
font-family:Segoe UI,system-ui,sans-serif;background:#0e0f12;color:#ebe8e1;text-align:center;padding:24px}
h1{font-size:22px;margin:0 0 8px} .u{font-family:Consolas,monospace;font-size:20px;color:#ffb454;margin:12px 0 20px;word-break:break-all}
.hint{color:#8a909b;font-size:14px;max-width:320px;line-height:1.4}</style></head>
<body><h1>Подключение с iPhone</h1>
<div class="u">%s</div>
%s
<p class="hint">Открой Камеру на iPhone, наведи на QR — появится ссылка. Или введи адрес вручную в Safari.</p>
<p class="hint">PIN: %s</p>
</body></html>''' % (url, img_html, PIN or 'не задан')
    return HTMLResponse(html, headers={'Cache-Control': 'no-store'})


def local_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(('8.8.8.8', 80))      # пакеты не отправляются, нужен только адрес интерфейса
        return s.getsockname()[0]
    except Exception:
        try:
            return socket.gethostbyname(socket.gethostname())
        except Exception:
            return '127.0.0.1'
    finally:
        s.close()


if __name__ == '__main__':
    print('=' * 52, flush=True)
    print(' Открой на iPhone в Safari:  http://%s:%d' % (local_ip(), PORT), flush=True)
    print(' PIN: %s' % (PIN or 'не задан (доступ без пароля!)'), flush=True)
    print('=' * 52, flush=True)
    uvicorn.run(app, host=HOST, port=PORT, log_level='info',
                ws_per_message_deflate=False,
                ws_ping_timeout=40)
