import io
import json
import logging
import os
import random
import re
import shutil
import subprocess
import tempfile
import time
import urllib.request
from dataclasses import dataclass

import cv2
import ddddocr
import requests
import websocket
from api_client import RainyunAPI

from config import (
    APP_BASE_URL,
    APP_VERSION,
    CAPTCHA_RETRY_LIMIT,
    CAPTCHA_RETRY_UNLIMITED,
    CHROME_LOW_MEMORY,
    COOKIE_FILE,
    DOWNLOAD_MAX_RETRIES,
    DOWNLOAD_RETRY_DELAY,
    DOWNLOAD_TIMEOUT,
    POINTS_TO_CNY_RATE,
)

# 自定义异常：验证码处理过程中可重试的错误
class CaptchaRetryableError(Exception):
    """可重试的验证码处理错误（如下载失败、网络问题等）"""
    pass

try:
    from notify import send

    print("✅ 通知模块加载成功")
except Exception as e:
    print(f"⚠️ 通知模块加载失败：{e}")

    def send(title, content):
        pass

# 服务器管理模块（可选功能，需要配置 API_KEY）
ServerManager = None
_server_manager_error = None
try:
    from server_manager import ServerManager

    print("✅ 服务器管理模块加载成功")
except Exception as e:
    print(f"⚠️ 服务器管理模块加载失败：{e}")
    _server_manager_error = str(e)
# 创建一个内存缓冲区，用于存储所有日志
log_capture_string = io.StringIO()
logging.basicConfig(level=logging.INFO, format='%(asctime)s - %(levelname)s - %(message)s')
# 配置 logger
logger = logging.getLogger(__name__)
logger.setLevel(logging.INFO)
formatter = logging.Formatter('%(asctime)s - %(levelname)s - %(message)s')

#输出到字符串 (新增功能)
string_handler = logging.StreamHandler(log_capture_string)
string_handler.setFormatter(formatter)
logger.addHandler(string_handler)

# 浏览器默认 UA（有界面 Chrome 自己报的就是这个值，写出来只用于
# /json/version 这类裸 HTTP 请求，不用于覆盖浏览器 UA）
_DEFAULT_UA = ("Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
               "(KHTML, like Gecko) Chrome/156.0.0.0 Safari/537.36")


def _http_get(url, timeout=30):
    req = urllib.request.Request(url, headers={"User-Agent": _DEFAULT_UA})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read().decode("utf-8", "replace")


class CDPClient:
    """裸 CDP 客户端（websocket-client），带事件捕获。

    call() 读到匹配 id 的响应才返回，途中收到的事件（带 method 的
    消息，如 Runtime.executionContextCreated）会存进 self.events，
    供之后查找 iframe 的执行上下文。
    """

    def __init__(self, ws_url, timeout=120):
        self.ws = websocket.create_connection(ws_url, timeout=timeout)
        self.mid = 0
        self.events = []

    def call(self, method, params=None, session_id=None, timeout=120):
        self.mid += 1
        mid = self.mid
        msg = {"id": mid, "method": method, "params": params or {}}
        if session_id:
            msg["sessionId"] = session_id
        self.ws.settimeout(timeout)
        self.ws.send(json.dumps(msg))
        while True:
            d = json.loads(self.ws.recv())
            if d.get("id") == mid:
                if "error" in d:
                    raise RuntimeError("%s: %s" % (method, d["error"]))
                return d.get("result", {})
            if "method" in d:
                self.events.append(d)

    def eval(self, session_id, expr, context_id=None, await_promise=False,
             timeout=120):
        params = {"expression": expr, "awaitPromise": await_promise,
                  "returnByValue": True}
        if context_id:
            params["contextId"] = context_id
        r = self.call("Runtime.evaluate", params, session_id, timeout=timeout)
        if "exceptionDetails" in r:
            raise RuntimeError("evaluate exception: %s"
                               % json.dumps(r["exceptionDetails"])[:600])
        return r.get("result", {}).get("value")

    def close(self):
        try:
            self.ws.close()
        except Exception:
            pass


def _el_js(xpath, body):
    """在当前 document 里按 XPath 找元素，再对它执行 body（body 里用 el）。

    找不到元素返回 null。xpath 用 json.dumps 安全地嵌进 JS 字符串。
    """
    return ("(function(){var el=document.evaluate(%s, document, null,"
            "XPathResult.FIRST_ORDERED_NODE_TYPE, null).singleNodeValue;"
            "if(!el) return null; return (%s);})()"
            % (json.dumps(xpath), body))


def _qs_js(selector, body):
    """querySelector 版：按 CSS 选择器找元素，再对它执行 body。"""
    return ("(function(){var el=document.querySelector(%s);"
            "if(!el) return null; return (%s);})()"
            % (json.dumps(selector), body))


# 元素“可见”的 JS 判定（Selenium is_displayed 的近似实现）
_VISIBLE_JS = ("(function(){var r=el.getBoundingClientRect();"
               "var cs=getComputedStyle(el);"
               "return r.width>0 && r.height>0 && cs.display!=='none'"
               " && cs.visibility!=='hidden';})()")


class Browser:
    """Xvfb 下的有界面 Chromium，用裸 CDP 驱动。

    普通点击/读取走 CDP（可信输入，和 Selenium 的底层方式相同）。
    只有 Cap 验证组件用真实的 X11 输入（xdotool）点击，并且点之前
    先断开 CDP——Cap 的 instrumentation 会检测到挂着的调试器
    （cdp_trap），服务端在解题时检测到就会拒绝 redeem。
    点完立刻重连 CDP 继续读结果。
    """

    DISPLAY = ":99"
    PORT = 9222
    WINDOW = (1280, 800)

    def __init__(self, chrome_bin="/usr/bin/chromium", low_memory=False):
        self.chrome_bin = chrome_bin
        self.low_memory = low_memory
        self.display = self.DISPLAY
        self.port = self.PORT
        self.profile_dir = tempfile.mkdtemp(prefix="rainyun-chrome-")
        self.xvfb_proc = None
        self.chrome_proc = None
        self.cdp = None
        self.sid = None
        self._start_xvfb()
        self._start_chrome()
        self._attach()

    # ---------- 生命周期 ----------

    def _run(self, cmd, timeout=30):
        env = dict(os.environ)
        env["DISPLAY"] = self.display
        return subprocess.run(cmd, env=env, capture_output=True, text=True,
                              timeout=timeout)

    def _start_xvfb(self):
        # 清掉上次崩溃残留的同端口 Xvfb / Chrome，避免端口冲突
        subprocess.run(["pkill", "-f", "Xvfb %s" % self.display],
                       capture_output=True)
        subprocess.run(["pkill", "-f", "remote-debugging-port=%d" % self.port],
                       capture_output=True)
        time.sleep(1)
        self.xvfb_proc = subprocess.Popen(
            ["Xvfb", self.display, "-screen", "0", "1280x1024x24"],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(20):
            r = self._run(["xdotool", "getdisplaygeometry"])
            if r.returncode == 0 and r.stdout.strip():
                logger.info("Xvfb 已启动: %s" % r.stdout.strip())
                return
            time.sleep(0.5)
        raise Exception("Xvfb 未能启动")

    def _start_chrome(self):
        args = [self.chrome_bin, "--no-sandbox", "--disable-gpu",
                "--disable-dev-shm-usage", "--no-first-run",
                "--disable-background-networking",
                "--remote-debugging-port=%d" % self.port,
                "--user-data-dir=%s" % self.profile_dir,
                "--window-size=%d,%d" % self.WINDOW,
                "--window-position=0,0", "about:blank"]
        if self.low_memory:
            logger.info("启用 Chrome 低内存模式")
            args += ["--disable-extensions", "--disable-sync",
                     "--disable-translate", "--disable-default-apps",
                     "--disable-software-rasterizer",
                     "--js-flags=--max-old-space-size=256"]
        env = dict(os.environ)
        env["DISPLAY"] = self.display
        self.chrome_proc = subprocess.Popen(
            args, env=env,
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def _attach(self, timeout=30):
        ver = None
        for _ in range(timeout):
            try:
                ver = json.loads(_http_get("http://127.0.0.1:%d/json/version"
                                           % self.port, timeout=5))
                break
            except Exception:
                time.sleep(1)
        if not ver:
            raise Exception("Chrome DevTools 未能启动")
        logger.info("Chrome: %s" % ver.get("Browser", "")[:80])
        cdp = CDPClient(ver["webSocketDebuggerUrl"])
        tgt = cdp.call("Target.createTarget", {"url": "about:blank"})
        att = cdp.call("Target.attachToTarget",
                       {"targetId": tgt["targetId"], "flatten": True})
        self.cdp = cdp
        self.sid = att["sessionId"]
        self.cdp.call("Page.enable", session_id=self.sid)
        self.cdp.call("Runtime.enable", session_id=self.sid)
        self.cdp.call("Network.enable", session_id=self.sid)
        # 有界面 Chrome 的 UA 本来就是普通 Chrome，不需要像 headless
        # 那样覆盖 HeadlessChrome；这里只确认并记录。
        ua = self.eval("navigator.userAgent")
        if ua and "HeadlessChrome" in ua:
            normal_ua = ua.replace("HeadlessChrome", "Chrome")
            self.cdp.call("Emulation.setUserAgentOverride",
                          {"userAgent": normal_ua}, session_id=self.sid)
            logger.info("已覆盖 User-Agent（去掉 HeadlessChrome 标记）")
        else:
            logger.info("User-Agent 正常: %s" % (ua or "")[:100])

    def quit(self, keep=False):
        """关闭 CDP 连接；默认同时杀掉 Chrome 和 Xvfb 并清掉 profile。

        keep=True（DEBUG 模式）时只断开 CDP，留着浏览器供排查。
        """
        if self.cdp is not None:
            self.cdp.close()
            self.cdp = None
            self.sid = None
        if keep:
            logger.info("DEBUG 模式：保留 Chrome / Xvfb 供排查")
            return
        if self.chrome_proc is not None:
            self.chrome_proc.terminate()
            try:
                self.chrome_proc.wait(timeout=10)
            except Exception:
                self.chrome_proc.kill()
            self.chrome_proc = None
        if self.xvfb_proc is not None:
            self.xvfb_proc.terminate()
            try:
                self.xvfb_proc.wait(timeout=10)
            except Exception:
                self.xvfb_proc.kill()
            self.xvfb_proc = None
        shutil.rmtree(self.profile_dir, ignore_errors=True)

    # ---------- CDP 断开 / 重连（只用于 Cap 点击前后） ----------

    def detach(self):
        """断开调试器连接。页面本身不受影响，继续正常运行。"""
        if self.cdp is not None:
            self.cdp.close()
            self.cdp = None
            self.sid = None
        logger.info("CDP 已断开（解题期间不挂调试器）")

    def reattach(self, timeout=30):
        """重新连上页面 target（直连页面 websocket，不经过 session）。"""
        for _ in range(timeout):
            try:
                targets = json.loads(_http_get(
                    "http://127.0.0.1:%d/json/list" % self.port, timeout=5))
                page = None
                for t in targets:
                    if t.get("type") == "page" and "rainyun.com" in t.get("url", ""):
                        page = t
                        break
                if page:
                    self.cdp = CDPClient(page["webSocketDebuggerUrl"])
                    self.sid = None
                    self.cdp.call("Runtime.enable")
                    self.cdp.call("Page.enable")
                    self.cdp.call("Network.enable")
                    logger.info("CDP 已重连")
                    return True
            except Exception:
                pass
            time.sleep(1)
        logger.error("CDP 重连失败")
        return False

    # ---------- 导航 / 求值 ----------

    def navigate(self, url, wait_s=3):
        self.cdp.call("Page.navigate", {"url": url}, session_id=self.sid)
        time.sleep(wait_s)
        return self.current_url()

    def current_url(self):
        return self.eval("location.href") or ""

    def eval(self, expr, context_id=None, await_promise=False, timeout=120):
        return self.cdp.eval(self.sid, expr, context_id=context_id,
                             await_promise=await_promise, timeout=timeout)

    def wait_js(self, cond_js, timeout, frame_ctx=None, poll=0.5):
        """轮询 JS 条件，直到为真或超时。"""
        deadline = time.time() + timeout
        while time.time() < deadline:
            try:
                if self.eval(cond_js, context_id=frame_ctx):
                    return True
            except Exception:
                pass
            time.sleep(poll)
        return False

    # ---------- XPath / 选择器 ----------

    def xpath_eval(self, xpath, body, frame_ctx=None):
        return self.eval(_el_js(xpath, body), context_id=frame_ctx)

    def xpath_exists(self, xpath, frame_ctx=None):
        return bool(self.xpath_eval(xpath, "true", frame_ctx))

    def xpath_text(self, xpath, frame_ctx=None):
        return self.xpath_eval(xpath, "el.textContent", frame_ctx) or ""

    def xpath_visible(self, xpath, frame_ctx=None):
        return bool(self.xpath_eval(xpath, _VISIBLE_JS, frame_ctx))

    def xpath_click(self, xpath, frame_ctx=None):
        return bool(self.xpath_eval(xpath, "(el.click(), true)", frame_ctx))

    def xpath_attr(self, xpath, attr, frame_ctx=None):
        return self.xpath_eval(xpath, "el.getAttribute(%s)" % json.dumps(attr),
                               frame_ctx)

    def wait_xpath(self, xpath, timeout, visible=False, frame_ctx=None):
        body = _VISIBLE_JS if visible else "true"
        return self.wait_js(_el_js(xpath, body), timeout, frame_ctx=frame_ctx)

    def qs_eval(self, selector, body, frame_ctx=None):
        return self.eval(_qs_js(selector, body), context_id=frame_ctx)

    def qs_click(self, selector, frame_ctx=None):
        return bool(self.qs_eval(selector, "(el.click(), true)", frame_ctx))

    # ---------- Cookie ----------

    def set_cookies(self, cookies):
        # mimic 原 load_cookies：去掉 expiry + sameSite（expiry 已过期，
        # 留着会让 Chrome 直接丢掉 session cookie）
        cdp_cookies = []
        for c in cookies:
            cc = {"name": c["name"], "value": c["value"],
                  "domain": c.get("domain", ""), "path": c.get("path", "/")}
            if c.get("httpOnly"):
                cc["httpOnly"] = True
            if c.get("secure"):
                cc["secure"] = True
            cdp_cookies.append(cc)
        self.cdp.call("Network.setCookies", {"cookies": cdp_cookies},
                      session_id=self.sid)
        return len(cdp_cookies)

    def get_cookies(self):
        r = self.cdp.call("Network.getAllCookies", session_id=self.sid)
        return r.get("cookies", [])

    # ---------- 输入 ----------

    def mouse_click(self, vx, vy):
        """CDP 可信鼠标点击（视口坐标）。用于除 Cap 之外的所有点击，
        和 Selenium 元素点击的底层方式相同。"""
        self.cdp.call("Input.dispatchMouseEvent",
                      {"type": "mouseMoved", "x": vx, "y": vy},
                      session_id=self.sid)
        self.cdp.call("Input.dispatchMouseEvent",
                      {"type": "mousePressed", "x": vx, "y": vy,
                       "button": "left", "clickCount": 1}, session_id=self.sid)
        self.cdp.call("Input.dispatchMouseEvent",
                      {"type": "mouseReleased", "x": vx, "y": vy,
                       "button": "left", "clickCount": 1}, session_id=self.sid)

    def window_geometry(self):
        return self.eval(
            "(function(){return {screenX:window.screenX,"
            " screenY:window.screenY, outerH:window.outerHeight,"
            " innerH:window.innerHeight};})()") or {}

    def viewport_to_screen(self, vx, vy, win=None):
        """视口坐标 -> 屏幕坐标（xdotool 用）。"""
        win = win or self.window_geometry()
        sx = (win.get("screenX") or 0) + vx
        sy = (win.get("screenY") or 0) + ((win.get("outerH") or 0)
                                          - (win.get("innerH") or 0)) + vy
        return int(sx), int(sy)

    def xdotool_click(self, sx, sy):
        """真实的 X11 鼠标输入（屏幕坐标）。只用于 Cap 验证组件。"""
        r = self._run(["xdotool", "search", "--onlyvisible",
                       "--class", "chromium"])
        win = r.stdout.strip().split("\n")[0] if r.stdout.strip() else ""
        if win:
            self._run(["xdotool", "windowactivate", "--sync", win])
        start_x, start_y = 420, 180
        steps = 14
        for k in range(1, steps + 1):
            t = k / steps
            ease = 1 - (1 - t) * (1 - t)
            mx = int(start_x + (sx - start_x) * ease + random.uniform(-3, 3))
            my = int(start_y + (sy - start_y) * ease + random.uniform(-3, 3))
            self._run(["xdotool", "mousemove", str(mx), str(my)])
            time.sleep(random.uniform(0.02, 0.05))
        time.sleep(0.2)
        self._run(["xdotool", "mousemove", str(int(sx)), str(int(sy))])
        self._run(["xdotool", "click", "1"])

    # ---------- iframe ----------

    def get_frame_tree(self):
        return self.cdp.call("Page.getFrameTree", session_id=self.sid)

    def find_frame_id(self, name=None, url_substr=None):
        """在 frame 树里找 iframe：按 name 或 URL 子串匹配。"""
        tree = self.get_frame_tree()
        stack = [tree.get("frameTree", {})]
        while stack:
            node = stack.pop()
            fr = node.get("frame", {})
            if name and fr.get("name") == name:
                return fr.get("id")
            if url_substr and url_substr in (fr.get("url") or ""):
                return fr.get("id")
            for child in node.get("childFrames", []) or []:
                stack.append(child)
        return None

    def find_frame_context(self, frame_id, timeout=10):
        """从已捕获的 Runtime.executionContextCreated 事件里找
        某个 frame 的默认执行上下文 id。"""
        deadline = time.time() + timeout
        while time.time() < deadline:
            live = {}
            for ev in self.cdp.events:
                if ev.get("method") == "Runtime.executionContextCreated":
                    ctx = ev["params"]["context"]
                    aux = ctx.get("auxData", {})
                    if aux.get("isDefault"):
                        live[aux.get("frameId")] = ctx["id"]
                elif ev.get("method") == "Runtime.executionContextDestroyed":
                    ctx_id = ev["params"].get("executionContextId")
                    for fid, cid in list(live.items()):
                        if cid == ctx_id:
                            del live[fid]
            if frame_id in live:
                return live[frame_id]
            try:
                self.eval("1")
            except Exception:
                pass
            time.sleep(0.5)
        return None


@dataclass
class RuntimeContext:
    browser: Browser
    timeout: int
    ocr: ddddocr.DdddOcr
    det: ddddocr.DdddOcr
    temp_dir: str
    api: RainyunAPI
    captcha_ctx: str | None = None  # 腾讯验证码 iframe 的执行上下文 id
    captcha_frame_id: str | None = None


def build_app_url(path: str) -> str:
    return f"{APP_BASE_URL}/{path.lstrip('/')}"


def temp_path(ctx: RuntimeContext, filename: str) -> str:
    return os.path.join(ctx.temp_dir, filename)


def clear_temp_dir(temp_dir: str) -> None:
    if not os.path.exists(temp_dir):
        return
    for filename in os.listdir(temp_dir):
        file_path = os.path.join(temp_dir, filename)
        if os.path.isfile(file_path) or os.path.islink(file_path):
            os.remove(file_path)


def save_cookies(ctx: RuntimeContext):
    """保存 cookies 到文件"""
    cookies = ctx.browser.get_cookies()
    with open(COOKIE_FILE, "w") as f:
        json.dump(cookies, f)
    logger.info(f"Cookies 已保存到 {COOKIE_FILE}")


def load_cookies(ctx: RuntimeContext) -> bool:
    """从文件加载 cookies"""
    if not os.path.exists(COOKIE_FILE):
        logger.info("未找到 cookies 文件")
        return False
    try:
        with open(COOKIE_FILE, "r") as f:
            cookies = json.load(f)
        # 先访问域名以便设置 cookie
        ctx.browser.navigate(build_app_url("/"))
        for cookie in cookies:
            # 移除可能导致问题的字段
            cookie.pop("sameSite", None)
            cookie.pop("expiry", None)
        n = ctx.browser.set_cookies(cookies)
        logger.info(f"Cookies 已加载 ({n} 个)")
        return True
    except Exception as e:
        logger.error(f"加载 cookies 失败: {e}")
        return False


def check_login_status(ctx: RuntimeContext) -> bool:
    """检查是否已登录"""
    ctx.browser.navigate(build_app_url("/dashboard"), wait_s=3)
    url = ctx.browser.current_url()
    # 如果跳转到登录页面，说明 cookie 失效
    if "login" in url:
        logger.info("Cookie 已失效，需要重新登录")
        return False
    # 检查是否成功加载 dashboard
    if url == build_app_url("/dashboard"):
        logger.info("Cookie 有效，已登录")
        return True
    return False


# 定位符常量化 (让维护更简单)
XPATH_CONFIG = {
    "LOGIN_BTN": "//button[@type='submit' and contains(., '登') and contains(., '录')]",
    # 每日签到卡片：改版后是一整个 <button>，徽标为“去签到”/“已完成”
    "CHECKIN_CARD": "//button[contains(@class, 'daily-check-in-task')]",
    # 签到弹窗：改版后先选奖励，只选积分，绝不点抽奖券
    "CHECKIN_MODAL": "//div[contains(@class, 'daily-check-in-modal')]",
    "CHECKIN_REWARD_POINT": "//button[contains(@class, 'daily-check-in__reward') and .//span[contains(text(), '积分')]]",
    # Cap 人机验证弹窗（改版后取代腾讯验证码）
    "CAP_DIALOG": "//div[contains(@class, 'cap-captcha-dialog')]",
    # 腾讯验证码定位符只用于登录流程，签到流程已改用 Cap 验证
    "CAPTCHA_SUBMIT": "//div[@id='tcStatus']/div[2]/div[2]/div/div",
    "CAPTCHA_RELOAD_ID": "reload",
    "CAPTCHA_BG_ID": "slideBg",
    "CAPTCHA_OP_ID": "tcOperation",
    "CAPTCHA_IMG_INSTRUCTION": "#instruction img",
    "CAPTCHA_IFRAME_ID": "tcaptcha_iframe_dy",
}

# Cap 验证弹窗出现后，等待签到完成的轮询上限（秒）
CHECKIN_RESULT_TIMEOUT = 120


def _click_earn_link(ctx: RuntimeContext) -> bool:
    """点页面里指向赚取积分页的站内链接，返回是否点到了。

    直接整页 GET /account/reward/earn 会被 SPA 的路由守卫弹回
    /dashboard（冷启动时守卫跑在应用启动完成之前），而站内链接
    走 Vue Router 的客户端跳转，应用已启动完成，守卫能通过
    （实测 2026-12-13：整页 GET 三次全弹回，点链接一次即达）。
    公告弹窗是异步渲染的，点之前先等链接出现。
    """
    found = ctx.browser.wait_js(
        "(function(){var as=document.querySelectorAll('a');"
        "for(var i=0;i<as.length;i++){var h=as[i].getAttribute('href')||'';"
        "if(h.indexOf('/account/reward/earn')>=0) return true;}"
        "return false;})()",
        15)
    if not found:
        logger.info("页面里没有指向赚取积分页的站内链接")
        return False
    href = ctx.browser.eval(
        "(function(){var as=document.querySelectorAll('a');"
        "for(var i=0;i<as.length;i++){var h=as[i].getAttribute('href')||'';"
        "if(h.indexOf('/account/reward/earn')>=0){as[i].click();return h;}}"
        "return null;})()")
    if href:
        logger.info(f"已点站内链接进入赚取积分页: {href}")
        return True
    return False


def _open_earn_page_once(ctx: RuntimeContext) -> bool:
    """单轮打开赚取积分页，卡片出现返回 True。

    优先点站内链接（客户端跳转，绕过冷启动路由守卫）；
    找不到链接或跳转后卡片未出现时，退回整页 GET（原逻辑）。
    """
    ctx.browser.navigate(build_app_url("/dashboard"), wait_s=3)
    # 等应用启动完成再跳转（readyState + 额外沉淀），否则路由守卫
    # 可能因应用未就绪而拦截
    ctx.browser.wait_js("document.readyState==='complete'", ctx.timeout)
    time.sleep(3)
    if _click_earn_link(ctx):
        if ctx.browser.wait_xpath(XPATH_CONFIG["CHECKIN_CARD"], ctx.timeout):
            return True
        logger.warning("站内链接跳转后未出现签到卡片，改用整页 GET")
    for attempt in (1, 2):
        ctx.browser.navigate(build_app_url("/account/reward/earn"), wait_s=3)
        if ctx.browser.wait_xpath(XPATH_CONFIG["CHECKIN_CARD"], ctx.timeout):
            return True
        if attempt == 1:
            logger.warning("赚取积分页未加载出签到卡片，重试一次")
    return False


def open_earn_page(ctx: RuntimeContext) -> None:
    """打开赚取积分页，整轮最多重试 3 次（间隔 20 秒）。

    2026-12-14 08:00 定时运行单轮全程未加载出卡片而终止，
    08:26 外部补跑一次即成——是页面偶发慢/未渲染，不是结构变更。
    把重试收进脚本内部，定时运行可自愈，不必等外部盯守补跑。
    """
    for round_no in (1, 2, 3):
        if _open_earn_page_once(ctx):
            return
        try:
            where = ctx.browser.eval(
                "location.href + ' | ' + document.title")
        except Exception:
            where = "未知"
        logger.warning(
            f"赚取积分页第 {round_no}/3 轮未加载出签到卡片，当前页面: {where}")
        if round_no < 3:
            time.sleep(20)
    raise Exception("赚取积分页未加载出签到卡片（3 轮重试后仍失败），"
                    "可能页面结构已变更")


# Cap widget 的 shadow DOM 内可点元素（实测是 DIV.captcha-trigger，
# 不是 <button>；按这个顺序找）
_CAP_TRIGGER_JS = (
    "(function(){var w=document.querySelector('cap-widget');"
    "if(!w||!w.shadowRoot) return null;"
    "var el=w.shadowRoot.querySelector('.captcha-trigger')"
    "||w.shadowRoot.querySelector('button')"
    "||w.shadowRoot.querySelector('[role=button]')"
    "||w.shadowRoot.querySelector('.captcha');"
    "if(!el) return null; var r=el.getBoundingClientRect();"
    "return {x:r.x+r.width/2, y:r.y+r.height/2,"
    " w:r.width, h:r.height, text:(el.textContent||'').slice(0,40)};})()")


def click_cap_widget(ctx: RuntimeContext) -> bool:
    """点击 Cap 验证组件。

    混合驱动的关键一步：先用 CDP 把 widget 滚到视口内并测好屏幕坐标，
    然后断开 CDP，再用 xdotool 发真实的系统鼠标事件去点，
    点完立刻重连 CDP。Cap 的 instrumentation 在解题时检测到挂着的
    调试器就会判 cdp_trap、服务端拒绝 redeem，所以点击和解题期间
    不能挂调试器；点之前断开即可绕过（实测 2026-12-13）。
    """
    ctx.browser.eval(
        "(function(){var w=document.querySelector('cap-widget');"
        "if(!w) return false; w.scrollIntoView({block:'center'});"
        "return true;})()")
    time.sleep(1)
    geom = ctx.browser.eval(_CAP_TRIGGER_JS)
    if not geom:
        logger.error("找不到 Cap 验证组件的可点元素")
        return False
    win = ctx.browser.window_geometry()
    sx, sy = ctx.browser.viewport_to_screen(geom["x"], geom["y"], win)
    logger.info("Cap 验证组件屏幕坐标: (%d, %d)，断开 CDP 后用真实鼠标点击"
                % (sx, sy))
    ctx.browser.detach()
    time.sleep(1)
    try:
        ctx.browser.xdotool_click(sx, sy)
    except Exception as e:
        logger.warning(f"xdotool 点击失败: {e}")
        ctx.browser.reattach()
        return False
    logger.info("已用真实鼠标点击 Cap 验证，等待验证完成")
    time.sleep(1)
    if not ctx.browser.reattach():
        logger.error("点击后 CDP 重连失败")
        return False
    return True


def wait_for_checkin_result(ctx: RuntimeContext, start_points: int) -> int:
    """等待签到完成，返回本次获得的积分。

    成功标志（二选一）：API 积分上涨，或弹窗文案出现“已领取”。
    失败标志：出现“人机验证失败”提示，或超时。
    """
    deadline = time.time() + CHECKIN_RESULT_TIMEOUT
    while time.time() < deadline:
        # 优先用 API 积分判断，最可靠
        try:
            current_points = ctx.api.get_user_points()
            if current_points > start_points:
                return current_points - start_points
        except Exception:
            pass
        try:
            modal_text = ctx.browser.xpath_text(XPATH_CONFIG["CHECKIN_MODAL"])
            modal_visible = ctx.browser.xpath_visible(XPATH_CONFIG["CHECKIN_MODAL"])
            if modal_visible and "已领取" in modal_text:
                current_points = ctx.api.get_user_points()
                return current_points - start_points
        except Exception:
            pass
        try:
            body_text = ctx.browser.eval(
                "document.body ? document.body.innerText : ''") or ""
            if "人机验证失败" in body_text:
                raise Exception("Cap 人机验证失败，请检查后重试")
        except Exception as e:
            if "Cap 人机验证失败" in str(e):
                raise
        time.sleep(5)
    raise Exception(f"签到未在 {CHECKIN_RESULT_TIMEOUT} 秒内完成")


def do_daily_checkin(ctx: RuntimeContext, start_points: int) -> int:
    """执行每日签到，只选积分奖励。返回本次获得的积分。

    新流程（2026-12-09 雨云改版）：
    每日签到卡片 -> 弹窗选奖励（500 积分 / 抽奖券 × 1）-> 只点积分
    -> Cap 人机验证弹窗 -> 点验证组件 -> 等积分到账。
    已签到判断只看每日签到卡片自身的徽标/弹窗文案，
    绝不再全页搜“已完成”（其他任务卡片全是“已完成”，会误判）。
    """
    open_earn_page(ctx)
    if not ctx.browser.wait_xpath(XPATH_CONFIG["CHECKIN_CARD"], ctx.timeout):
        raise Exception("赚取积分页未加载出签到卡片")
    card_text = ctx.browser.xpath_text(XPATH_CONFIG["CHECKIN_CARD"])
    if "已完成" in card_text or "已领取" in card_text:
        logger.info("今日已签到（每日签到卡片显示已完成），跳过签到流程")
        return 0

    logger.info("点击每日签到卡片")
    if not ctx.browser.wait_xpath(XPATH_CONFIG["CHECKIN_CARD"], ctx.timeout,
                                  visible=True):
        raise Exception("签到卡片不可点")
    ctx.browser.xpath_click(XPATH_CONFIG["CHECKIN_CARD"])
    if not ctx.browser.wait_xpath(XPATH_CONFIG["CHECKIN_MODAL"], ctx.timeout,
                                  visible=True):
        raise Exception("签到弹窗未出现")
    modal_text = ctx.browser.xpath_text(XPATH_CONFIG["CHECKIN_MODAL"])
    if "已领取" in modal_text or "明天再来" in modal_text:
        logger.info("今日已签到（弹窗显示已领取），跳过签到流程")
        return 0

    logger.info("选择奖励：500 积分（不选抽奖券）")
    if not ctx.browser.wait_xpath(XPATH_CONFIG["CHECKIN_REWARD_POINT"],
                                  ctx.timeout, visible=True):
        raise Exception("奖励选择按钮未出现")
    ctx.browser.xpath_click(XPATH_CONFIG["CHECKIN_REWARD_POINT"])

    if ctx.browser.wait_xpath(XPATH_CONFIG["CAP_DIALOG"], 20, visible=True):
        logger.info("出现 Cap 人机验证，正在验证")
        if not click_cap_widget(ctx):
            raise Exception("无法点击 Cap 验证组件")
        logger.info("已点击验证，等待 Cap 完成验证")
    else:
        # 没弹验证也可能直接成功，等积分结果判定
        logger.info("未出现 Cap 验证弹窗，直接等待签到结果")

    earned = wait_for_checkin_result(ctx, start_points)
    logger.info(f"签到成功，本次获得 {earned} 积分")
    return earned


def _set_input_value(browser: Browser, name: str, value: str) -> bool:
    """给 input 赋值（Vue 兼容：走原生 setter + 派发 input/change 事件）。

    注意：value 里是账号/密码，调用处不要把这段 JS 打进日志。
    """
    js = ("(function(){var el=document.querySelector(%s);"
          "if(!el) return false;"
          "var setter=Object.getOwnPropertyDescriptor("
          "window.HTMLInputElement.prototype,'value').set;"
          "setter.call(el, %s);"
          "el.dispatchEvent(new Event('input',{bubbles:true}));"
          "el.dispatchEvent(new Event('change',{bubbles:true}));"
          "return true;})()"
          % (json.dumps('[name="%s"]' % name), json.dumps(value)))
    return bool(browser.eval(js))


def do_login(ctx: RuntimeContext, user: str, pwd: str) -> bool:
    """执行登录流程"""
    logger.info("发起登录请求")
    ctx.browser.navigate(build_app_url("/auth/login"), wait_s=3)
    if not ctx.browser.wait_js(
            "!!document.querySelector('[name=\"login-field\"]')", ctx.timeout):
        logger.error("页面加载超时，请尝试延长超时时间或切换到国内网络环境！")
        return False
    if not ctx.browser.wait_js(
            "!!document.querySelector('[name=\"login-password\"]')",
            ctx.timeout):
        logger.error("页面加载超时，请尝试延长超时时间或切换到国内网络环境！")
        return False
    if not ctx.browser.wait_xpath(XPATH_CONFIG["LOGIN_BTN"], ctx.timeout,
                                  visible=True):
        logger.error("页面加载超时，请尝试延长超时时间或切换到国内网络环境！")
        return False
    _set_input_value(ctx.browser, "login-field", user)
    _set_input_value(ctx.browser, "login-password", pwd)
    ctx.browser.xpath_click(XPATH_CONFIG["LOGIN_BTN"])
    # 腾讯验证码在 iframe 里（cross-origin，只能用 CDP 的 frame 执行上下文读）
    iframe_id = XPATH_CONFIG["CAPTCHA_IFRAME_ID"]
    if ctx.browser.wait_js(
            "!!document.getElementById(%s)" % json.dumps(iframe_id),
            ctx.timeout):
        logger.warning("触发验证码！")
        frame_id = ctx.browser.find_frame_id(name=iframe_id,
                                             url_substr="captcha")
        if not frame_id:
            logger.error("找不到验证码 iframe 的 frame")
            return False
        frame_ctx = ctx.browser.find_frame_context(frame_id, timeout=10)
        if not frame_ctx:
            logger.error("找不到验证码 iframe 的执行上下文")
            return False
        ctx.captcha_frame_id = frame_id
        ctx.captcha_ctx = frame_ctx
        if not process_captcha(ctx):
            logger.error("登录验证码识别失败")
            return False
    else:
        logger.info("未触发验证码")
    time.sleep(2)  # 给页面一点点缓冲时间
    deadline = time.time() + ctx.timeout
    logged_in = False
    while time.time() < deadline:
        if "dashboard" in ctx.browser.current_url():
            logged_in = True
            break
        time.sleep(1)
    if logged_in:
        logger.info("登录成功！")
        save_cookies(ctx)
        return True
    logger.error(f"登录超时或失败！当前 URL: {ctx.browser.current_url()}")
    return False


def init_browser(debug: bool = False) -> Browser:
    """启动混合驱动浏览器：Xvfb + 有界面 Chromium + 裸 CDP。

    注意：不要注入 stealth.min.js 之类的反检测脚本。
    Cap 人机验证的 instrumentation 会检测被 patch 的原生函数，
    注入后验证永远超时失败（实测 2026-12-09）。
    有界面 Chrome 的 UA 本来就是普通 Chrome，不用覆盖。
    另外 Cap 挑战接口会直接 403 HeadlessChrome UA 的请求，
    有界面模式下不存在这个问题。
    （登录流程的腾讯验证码处理函数 process_captcha 不受影响）
    """
    chrome_bin = os.environ.get("CHROME_BIN", "/usr/bin/chromium")
    if chrome_bin and not os.path.exists(chrome_bin):
        logger.warning(f"CHROME_BIN 不存在: {chrome_bin}，改用 /usr/bin/chromium")
        chrome_bin = "/usr/bin/chromium"
    logger.info("初始化浏览器（Xvfb 有界面 Chrome + CDP）")
    browser = Browser(chrome_bin=chrome_bin, low_memory=CHROME_LOW_MEMORY)
    return browser

def download_image(url: str, output_path: str) -> bool:
    output_dir = os.path.dirname(output_path)
    if output_dir:
        os.makedirs(output_dir, exist_ok=True)
    last_error = None
    for attempt in range(1, DOWNLOAD_MAX_RETRIES + 1):
        try:
            response = requests.get(url, timeout=DOWNLOAD_TIMEOUT)
            if response.status_code == 200:
                with open(output_path, "wb") as f:
                    f.write(response.content)
                return True
            last_error = f"status_code={response.status_code}"
            logger.warning(f"下载图片失败 (第 {attempt} 次): {last_error}, URL: {url}")
        except requests.RequestException as e:
            last_error = str(e)
            logger.warning(f"下载图片失败 (第 {attempt} 次): {e}, URL: {url}")
        if attempt < DOWNLOAD_MAX_RETRIES:
            time.sleep(DOWNLOAD_RETRY_DELAY)
    logger.error(f"下载图片失败，已重试 {DOWNLOAD_MAX_RETRIES} 次: {last_error}, URL: {url}")
    return False


def get_url_from_style(style):
    # 修复：添加空值保护
    if not style:
        raise ValueError("style 属性为空，无法解析 URL")
    match = re.search(r"url\(([^)]+)\)", style, re.IGNORECASE)
    if not match:
        raise ValueError(f"无法从 style 中解析 URL: {style}")
    url = match.group(1).strip().strip('"').strip("'")
    return url


def get_width_from_style(style):
    # 修复：添加空值保护
    if not style:
        raise ValueError("style 属性为空，无法解析宽度")
    match = re.search(r"width\s*:\s*([\d.]+)px", style, re.IGNORECASE)
    if not match:
        raise ValueError(f"无法从 style 中解析宽度: {style}")
    return float(match.group(1))


def get_height_from_style(style):
    # 修复：添加空值保护
    if not style:
        raise ValueError("style 属性为空，无法解析高度")
    match = re.search(r"height\s*:\s*([\d.]+)px", style, re.IGNORECASE)
    if not match:
        raise ValueError(f"无法从 style 中解析高度: {style}")
    return float(match.group(1))


def _frame_el_visible_js(selector):
    """iframe 内某个选择器的元素是否可见（供 wait_js 用）。"""
    return ("(function(){var el=document.querySelector(%s);"
            "if(!el) return false; var r=el.getBoundingClientRect();"
            "var cs=getComputedStyle(el);"
            "return r.width>0 && r.height>0 && cs.display!=='none'"
            " && cs.visibility!=='hidden';})()" % json.dumps(selector))


def process_captcha(ctx: RuntimeContext, retry_count: int = 0):
    """
    处理验证码逻辑（循环实现，避免递归栈溢出）
    - 整体重试上限由 CAPTCHA_RETRY_LIMIT (config.py) 控制
    - 启用 CAPTCHA_RETRY_UNLIMITED 后无限重试直到成功
    - 内部图片下载重试由 DOWNLOAD_MAX_RETRIES (config.py) 独立控制

    腾讯验证码在 cross-origin iframe 里，DOM 读写走 CDP 的 frame
    执行上下文（ctx.captcha_ctx）；位置点击走 CDP 可信鼠标事件
    （视口坐标），不需要断开 CDP——腾讯验证码没有 Cap 那种
    cdp_trap 检测，Selenium（底层同样是 CDP）本来就能过。
    """
    def refresh_captcha() -> bool:
        try:
            ok = ctx.browser.qs_eval(
                "#%s" % XPATH_CONFIG["CAPTCHA_RELOAD_ID"],
                "(el.click(), true)", frame_ctx=ctx.captcha_ctx)
            if not ok:
                raise RuntimeError("找不到刷新按钮")
            time.sleep(2)
            time.sleep(2)
            return True
        except Exception as refresh_error:
            logger.error(f"无法刷新验证码，放弃重试: {refresh_error}")
            return False

    current_retry = retry_count
    while True:
        # 检查重试次数上限
        if not CAPTCHA_RETRY_UNLIMITED and current_retry >= CAPTCHA_RETRY_LIMIT:
            logger.error("验证码重试次数过多，任务失败")
            return False
        if CAPTCHA_RETRY_UNLIMITED and current_retry > 0:
            logger.info(f"无限重试模式，当前第 {current_retry + 1} 次尝试")

        try:
            download_captcha_img(ctx)
            if check_captcha(ctx):
                logger.info(f"开始识别验证码 (第 {current_retry + 1} 次尝试)")
                captcha = cv2.imread(temp_path(ctx, "captcha.jpg"))
                # 修复：检查图片是否成功读取
                if captcha is None:
                    logger.error("验证码背景图读取失败，可能下载不完整")
                    raise CaptchaRetryableError("验证码图片读取失败")
                with open(temp_path(ctx, "captcha.jpg"), 'rb') as f:
                    captcha_b = f.read()
                bboxes = ctx.det.detection(captcha_b)
                result = dict()
                for i in range(len(bboxes)):
                    x1, y1, x2, y2 = bboxes[i]
                    spec = captcha[y1:y2, x1:x2]
                    cv2.imwrite(temp_path(ctx, f"spec_{i + 1}.jpg"), spec)
                    for j in range(3):
                        similarity, matched = compute_similarity(
                            temp_path(ctx, f"sprite_{j + 1}.jpg"),
                            temp_path(ctx, f"spec_{i + 1}.jpg")
                        )
                        similarity_key = f"sprite_{j + 1}.similarity"
                        position_key = f"sprite_{j + 1}.position"
                        if similarity_key in result.keys():
                            if float(result[similarity_key]) < similarity:
                                result[similarity_key] = similarity
                                result[position_key] = f"{int((x1 + x2) / 2)},{int((y1 + y2) / 2)}"
                        else:
                            result[similarity_key] = similarity
                            result[position_key] = f"{int((x1 + x2) / 2)},{int((y1 + y2) / 2)}"
                if check_answer(result):
                    # 先取 iframe 和滑块在主视口里的位置（只取一次，循环内复用）
                    iframe_rect = ctx.browser.eval(
                        "(function(){var f=document.getElementById(%s);"
                        "if(!f) return null; var r=f.getBoundingClientRect();"
                        "return {x:r.x, y:r.y};})()"
                        % json.dumps(XPATH_CONFIG["CAPTCHA_IFRAME_ID"]))
                    if not iframe_rect:
                        raise CaptchaRetryableError("验证码 iframe 已消失")
                    for i in range(3):
                        similarity_key = f"sprite_{i + 1}.similarity"
                        position_key = f"sprite_{i + 1}.position"
                        positon = result[position_key]
                        logger.info(f"图案 {i + 1} 位于 ({positon})，匹配率：{result[similarity_key]:.4f}")
                        style = ctx.browser.qs_eval(
                            "#%s" % XPATH_CONFIG["CAPTCHA_BG_ID"],
                            "el.getAttribute('style')",
                            frame_ctx=ctx.captcha_ctx)
                        bg_rect = ctx.browser.eval(
                            "(function(){var el=document.getElementById(%s);"
                            "if(!el) return null; var r=el.getBoundingClientRect();"
                            "return {x:r.x, y:r.y, w:r.width, h:r.height};})()"
                            % json.dumps(XPATH_CONFIG["CAPTCHA_BG_ID"]),
                            context_id=ctx.captcha_ctx)
                        if not bg_rect:
                            raise CaptchaRetryableError("验证码滑块已消失")
                        x, y = int(positon.split(",")[0]), int(positon.split(",")[1])
                        width_raw, height_raw = captcha.shape[1], captcha.shape[0]
                        try:
                            width = get_width_from_style(style)
                            height = get_height_from_style(style)
                        except ValueError:
                            width, height = bg_rect["w"], bg_rect["h"]
                        # 目标点在滑块内的坐标（相对左上角），再换算到主视口
                        tx = x / width_raw * width
                        ty = y / height_raw * height
                        vx = iframe_rect["x"] + bg_rect["x"] + tx
                        vy = iframe_rect["y"] + bg_rect["y"] + ty
                        ctx.browser.mouse_click(vx, vy)
                    if not ctx.browser.wait_js(
                            _el_js(XPATH_CONFIG["CAPTCHA_SUBMIT"], _VISIBLE_JS),
                            ctx.timeout, frame_ctx=ctx.captcha_ctx):
                        raise CaptchaRetryableError("验证码提交按钮未出现")
                    logger.info("提交验证码")
                    ctx.browser.xpath_click(XPATH_CONFIG["CAPTCHA_SUBMIT"],
                                            frame_ctx=ctx.captcha_ctx)
                    time.sleep(5)
                    if not ctx.browser.wait_js(
                            _frame_el_visible_js(
                                "#%s" % XPATH_CONFIG["CAPTCHA_OP_ID"]),
                            ctx.timeout, frame_ctx=ctx.captcha_ctx):
                        raise CaptchaRetryableError("验证码结果元素未出现")
                    op_class = ctx.browser.qs_eval(
                        "#%s" % XPATH_CONFIG["CAPTCHA_OP_ID"],
                        "el.getAttribute('class')",
                        frame_ctx=ctx.captcha_ctx) or ""
                    if 'show-success' in op_class:
                        logger.info("验证码通过")
                        return True
                    else:
                        logger.error("验证码未通过，正在重试")
                else:
                    # 输出匹配率信息，方便调试
                    for i in range(3):
                        similarity_key = f"sprite_{i + 1}.similarity"
                        position_key = f"sprite_{i + 1}.position"
                        sim = result.get(similarity_key, 0)
                        pos = result.get(position_key, "N/A")
                        logger.warning(f"图案 {i + 1}: 位置={pos}, 匹配率={sim:.4f}" if isinstance(sim, float) else f"图案 {i + 1}: 位置={pos}, 匹配率={sim}")
                    logger.error("验证码识别失败，正在重试")
            else:
                logger.error("当前验证码识别率低，尝试刷新")

            if not refresh_captcha():
                return False
            current_retry += 1
        except (ValueError, CaptchaRetryableError) as e:
            # 修复：仅捕获预期异常（超时、解析失败、下载失败），其他程序错误直接抛出便于排查
            logger.error(f"验证码处理异常: {type(e).__name__} - {e}")
            # 尝试刷新验证码重试
            if not refresh_captcha():
                return False
            current_retry += 1


def download_captcha_img(ctx: RuntimeContext):
    clear_temp_dir(ctx.temp_dir)
    if not ctx.browser.wait_js(
            _frame_el_visible_js("#%s" % XPATH_CONFIG["CAPTCHA_BG_ID"]),
            ctx.timeout, frame_ctx=ctx.captcha_ctx):
        raise CaptchaRetryableError("验证码背景元素未出现")
    img1_style = ctx.browser.qs_eval(
        "#%s" % XPATH_CONFIG["CAPTCHA_BG_ID"],
        "el.getAttribute('style')", frame_ctx=ctx.captcha_ctx)
    img1_url = get_url_from_style(img1_style)
    logger.info("开始下载验证码图片(1): " + img1_url)
    # 修复：检查下载是否成功
    if not download_image(img1_url, temp_path(ctx, "captcha.jpg")):
        raise CaptchaRetryableError("验证码背景图下载失败")
    if not ctx.browser.wait_js(
            _frame_el_visible_js(XPATH_CONFIG["CAPTCHA_IMG_INSTRUCTION"]),
            ctx.timeout, frame_ctx=ctx.captcha_ctx):
        raise CaptchaRetryableError("验证码小图元素未出现")
    img2_url = ctx.browser.qs_eval(
        XPATH_CONFIG["CAPTCHA_IMG_INSTRUCTION"],
        "el.getAttribute('src')", frame_ctx=ctx.captcha_ctx)
    logger.info("开始下载验证码图片(2): " + img2_url)
    # 修复：检查下载是否成功
    if not download_image(img2_url, temp_path(ctx, "sprite.jpg")):
        raise CaptchaRetryableError("验证码小图下载失败")


def check_captcha(ctx: RuntimeContext) -> bool:
    raw = cv2.imread(temp_path(ctx, "sprite.jpg"))
    # 修复：检查图片是否成功读取
    if raw is None:
        logger.error("验证码小图读取失败，可能下载不完整")
        return False
    for i in range(3):
        w = raw.shape[1]
        temp = raw[:, w // 3 * i: w // 3 * (i + 1)]
        cv2.imwrite(temp_path(ctx, f"sprite_{i + 1}.jpg"), temp)
        with open(temp_path(ctx, f"sprite_{i + 1}.jpg"), mode="rb") as f:
            temp_rb = f.read()
        if ctx.ocr.classification(temp_rb) in ["0", "1"]:
            return False
    return True


# 检查是否存在重复坐标,快速判断识别错误
def check_answer(d: dict) -> bool:
    # 修复：空字典或不完整结果直接返回 False
    # 需要 3 个 sprite 的 similarity + position = 6 个键
    if not d or len(d) < 6:
        logger.warning(f"验证码识别结果不完整，当前仅有 {len(d) if d else 0} 个键，预期至少 6 个")
        return False
    positions = [value for key, value in d.items() if key.endswith(".position")]
    if len(positions) < 3:
        logger.warning("验证码识别坐标不足，无法校验")
        return False
    if len(positions) != len(set(positions)):
        logger.warning(f"验证码识别坐标重复: {positions}")
        return False
    return True


def compute_similarity(img1_path, img2_path):
    img1 = cv2.imread(img1_path, cv2.IMREAD_GRAYSCALE)
    img2 = cv2.imread(img2_path, cv2.IMREAD_GRAYSCALE)

    sift = cv2.SIFT_create()
    kp1, des1 = sift.detectAndCompute(img1, None)
    kp2, des2 = sift.detectAndCompute(img2, None)

    if des1 is None or des2 is None:
        return 0.0, 0

    bf = cv2.BFMatcher()
    matches = bf.knnMatch(des1, des2, k=2)

    good = [m for m_n in matches if len(m_n) == 2 for m, n in [m_n] if m.distance < 0.8 * n.distance]

    if len(good) == 0:
        return 0.0, 0

    similarity = len(good) / len(matches)
    return similarity, len(good)


def run():
    ctx = None
    browser = None
    temp_dir = None
    debug = False
    try:
        # 从环境变量读取配置
        timeout = int(os.environ.get("TIMEOUT", "15"))
        max_delay = int(os.environ.get("MAX_DELAY", "90"))
        user = os.environ.get("RAINYUN_USER", "")
        pwd = os.environ.get("RAINYUN_PWD", "")
        debug = os.environ.get("DEBUG", "false").lower() == "true"

        # 检查必要配置
        if not user or not pwd:
            logger.error("请设置 RAINYUN_USER 和 RAINYUN_PWD 环境变量")
            return

        api_key = os.environ.get("RAINYUN_API_KEY", "")
        api_client = RainyunAPI(api_key)

        logger.info(f"━━━━━━ 雨云签到 v{APP_VERSION} ━━━━━━")
        if CAPTCHA_RETRY_UNLIMITED:
            logger.warning("已启用无限重试模式，验证码将持续重试直到成功或手动停止")

        # 初始积分记录
        start_points = 0
        if api_key:
            try:
                start_points = api_client.get_user_points()
                logger.info(f"签到前初始积分: {start_points}")
            except Exception as e:
                logger.warning(f"获取初始积分失败: {e}")

        delay = random.randint(0, max_delay)
        delay_sec = random.randint(0, 60)
        if not debug:
            logger.info(f"随机延时等待 {delay} 分钟 {delay_sec} 秒")
            time.sleep(delay * 60 + delay_sec)
        logger.info("初始化 ddddocr")
        ocr = ddddocr.DdddOcr(ocr=True, show_ad=False)
        det = ddddocr.DdddOcr(det=True, show_ad=False)
        browser = init_browser(debug=debug)
        temp_dir = tempfile.mkdtemp(prefix="rainyun-")
        ctx = RuntimeContext(
            browser=browser,
            timeout=timeout,
            ocr=ocr,
            det=det,
            temp_dir=temp_dir,
            api=api_client
        )

        # 尝试使用 cookie 登录
        logged_in = False
        if load_cookies(ctx):
            logged_in = check_login_status(ctx)

        # cookie 无效则进行正常登录
        if not logged_in:
            logged_in = do_login(ctx, user, pwd)

        if not logged_in:
            logger.error("登录失败，任务终止")
            return

        # 每日签到（新流程：选积分奖励 + Cap 人机验证）
        earned = do_daily_checkin(ctx, start_points)

        # 签到成功后，通过 API 刷新积分余额
        try:
            current_points = ctx.api.get_user_points()
            logger.info(f"当前剩余积分: {current_points} (本次获得 {earned} 分) | 约为 {current_points / POINTS_TO_CNY_RATE:.2f} 元")
        except Exception:
            logger.info("签到后通过 API 更新积分失败")

        logger.info("任务执行成功！")
    except Exception as e:
        logger.error(f"脚本执行异常终止: {e}")

    finally:
        # === 核心逻辑：无论成功失败，这里都会执行 ===

        # 1. 关闭浏览器
        if browser:
            try:
                browser.quit(keep=debug)
            except Exception:
                pass

        # 2. 服务器到期检查和自动续费（需要配置 API_KEY）
        server_report = ""
        api_key = os.environ.get("RAINYUN_API_KEY", "")
        if api_key and ServerManager:
            logger.info("━━━━━━ 开始检查服务器状态 ━━━━━━")
            try:
                manager = ServerManager(api_key)
                result = manager.check_and_renew()
                server_report = "\n\n" + manager.generate_report(result)
                logger.info("服务器检查完成")
            except Exception as e:
                logger.error(f"服务器检查失败: {e}")
                server_report = f"\n\n⚠️ 服务器检查失败: {e}"
        elif api_key and not ServerManager:
            # 修复：配置了 API_KEY 但模块加载失败时明确告警
            logger.error(f"已配置 RAINYUN_API_KEY 但服务器管理模块加载失败: {_server_manager_error}")
            server_report = f"\n\n⚠️ 服务器管理模块加载失败: {_server_manager_error}"
        elif not api_key:
            logger.info("未配置 RAINYUN_API_KEY，跳过服务器管理功能")

        # 3. 获取所有日志内容
        log_content = log_capture_string.getvalue()

        # 4. 发送通知（签到日志 + 服务器状态，一次性推送）
        logger.info("正在发送通知...")
        send("雨云签到", log_content + server_report)

        # 5. 释放内存
        log_capture_string.close()
        if temp_dir and not debug:
            shutil.rmtree(temp_dir, ignore_errors=True)


if __name__ == "__main__":
    run()
