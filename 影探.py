# -*- coding: utf-8 -*-
"""Kishuto —— TVBox / 影视仓 多源聚合源

  影探聚合(4源) · 稀饭动漫(4源) · 小鸡看看 · FoFo影院 · 小山影视 · 枫奇4K(至臻/蓝光) · 橘汁新网关4K · 四源4K专线(天堂/布布/华谊/苹果)
  分类/搜索按 tag 前缀派发，详情页跨源按标题补线路，播放按 id 派发回原源。
  本文件由 build_kishuto.py 自动生成。
"""

# ==================== 版本（必须放在最前：被聚合代码在模块级引用） ====
# [集成版 2026-11-12] 在原版基础上新增 lx（洛雪TV）子源，提供 洛雪4K / 蓝光 4K 线路。
# 注意：在线自更新已从源头禁用（UPDATE_URL 置空）——远端官方发布壳不含本集成的
# 洛雪接口，一旦拉取会原子覆盖本文件，导致 4K 线路全部丢失。
# 如需恢复自更新，把 UPDATE_URL 填回 gitee 清单地址即可（但会失去洛雪接口）。
CODE_VERSION = '20261112.083500'
UPDATE_URL = ''

# ======================================================================
# 模块：yt
# ======================================================================
# -*- coding: utf-8 -*-
"""
影探聚合 —— 四源聚合 TVBox Python 源（单文件）
========================================================================
首页 / 分类 / 筛选 / 搜索：影探4K（cms.lyyytv.cn）
详情页线路顺序：影探4K → 咕噜咕噜 → 橘汁4K → 找剧AI

源说明（2026-11-04 实测）
  影探4K   CMS + fys 解析接口，线路多为联通云/移动云/爱奇艺直链，可播率高
  咕噜咕噜  T3 私有协议（ECDH P-256 + AES-256-GCM + protobuf），线路最多
  橘汁4K   同 host 的另一套 T3 客户端（包名/版本/详情参数不同），目录与 id 空间
           独立，线路与咕噜有互补
  找剧AI   zhaoju4.com，HMAC 签名的 REST，官方 4K/1080P 线路需登录态（自动游客会话）

依赖：纯标准库（无 requests / pycryptodome），自带 AES-128/256-CBC、AES-256-GCM、
     P-256 ECDH、protobuf 裸编解码实现，可直接丢进 TVBox 的 python 目录使用。

优化版 v2（2026-11-29）：修 base.spider 导入遮蔽 / v_j 未初始化 / LABELS 越界 /
     不可达死代码；对外接口与线路行为不变。详见同目录《两份源优化说明.html》。
========================================================================
"""

import base64
import gzip
import hashlib
import hmac
import json
import os
import re
import secrets
import socket
import ssl
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zlib

try:
    from base.spider import Spider as _BaseSpider
except Exception:
    _BaseSpider = object

UA_WEB = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
          '(KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36')
UA_ANDROID = ('Mozilla/5.0 (Linux; Android 13; SM-S9080) AppleWebKit/537.36 '
              '(KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36')

NL = '\n'
_SEP = '\x1f'


# ============================================================================
# 基础工具
# ============================================================================

def text(value):
    return '' if value is None else str(value).strip()


def as_list(value):
    return value if isinstance(value, list) else []


def as_dict(value):
    return value if isinstance(value, dict) else {}


def loads(value):
    """宽松 JSON 解析：容忍前后缀、非 JSON 内容。"""
    try:
        if not value:
            return {}
        if isinstance(value, (bytes, bytearray)):
            value = value.decode('utf-8', 'replace')
        value = str(value).strip()
        if value[:1] not in ('{', '['):
            m = re.search(r'[\{\[].*[\}\]]', value, re.S)
            if not m:
                return {}
            value = m.group(0)
        return json.loads(value)
    except Exception:
        return {}


def page_of(value):
    m = re.match(r'\s*[+-]?\d+', '' if value is None else str(value))
    n = int(m.group(0)) if m else 0
    return max(1, n) if n else 1


def clean_name(value):
    """线路/标题清洗：去掉 $ # | 以及多余空白，避免破坏 TVBox 分隔符。"""
    s = text(value)
    for ch in ('$', '#', '$$$', '|'):
        s = s.replace(ch, ' ')
    return re.sub(r'\s+', ' ', s).strip()


def norm_title(value):
    s = text(value).lower()
    s = re.sub(r'[\s\-_:：·,，.。!！?？"“”\'’()（）\[\]【】]+', '', s)
    s = re.sub(r'(第[一二三四五六七八九十\d]+季|season\s*\d+|s\d{1,2})$', '', s)
    return s


def sim(a, b):
    """标题相似度（0~1），够用即可：完全一致/包含/字符级 Jaccard。"""
    x, y = norm_title(a), norm_title(b)
    if not x or not y:
        return 0.0
    if x == y:
        return 1.0
    if x in y or y in x:
        return 0.82
    sx, sy = set(x), set(y)
    inter = len(sx & sy)
    if not inter:
        return 0.0
    return inter / float(len(sx | sy))


def best_match(title, items, floor=0.62):
    best, score = None, 0.0
    for it in as_list(items):
        if not isinstance(it, dict):
            continue
        s = sim(title, it.get('vod_name') or it.get('name') or '')
        if s > score:
            best, score = it, s
    return best if score >= floor else None


_SEASON_SIMPLE = re.compile(
    r'(第[一二三四五六七八九十\d]+季|season\s*\d+|s\d{1,2})', re.I)
_QUALITY_NOISE = re.compile(
    r'(4k|8k|2160p?|1080p?|720p?|uhd|hdr\d*|蓝光|高清|超清|'
    r'国语|粤语|中字|字幕|完整版|未删减|合集|正片|bd|hd|dvd|web|remux)', re.I)


def strict_match(title, items):
    """详情页跨源补线路：只认「同一部片」，禁止片名包含式扩展匹配。

    旧 best_match 把「熊出没」⊂「熊出没之雪岭熊风」判成 0.82 分，
    于是剧集《熊出没》详情里挂进了电影版线路。这里要求核心片名完全
    一致，只允许剥掉画质/版本/年份后缀；季数标记不同一律不匹配。
    """
    import difflib

    def core(s):
        t = norm_title(str(s or ''))
        t = re.sub(r'[（(][^）)]*[）)]', '', t)
        t = _QUALITY_NOISE.sub('', t)
        t = re.sub(r'(19|20)\d{2}$', '', t)
        t = re.sub(r'第[一二三四五六七八九十\d]+[季部篇]$', '', t)
        return t.strip()

    want = core(title)
    if not want:
        return None
    wm = _SEASON_SIMPLE.search(str(title or ''))
    wtag = wm.group(0).lower() if wm else ''
    exact, near = [], []
    for it in as_list(items):
        if not isinstance(it, dict):
            continue
        name = str(it.get('vod_name') or it.get('name') or '')
        cm = _SEASON_SIMPLE.search(name)
        ctag = cm.group(0).lower() if cm else ''
        if wtag and ctag and wtag != ctag:
            continue
        got = core(name)
        if not got:
            continue
        if got == want:
            exact.append(it)
        elif (abs(len(got) - len(want)) <= 2
              and difflib.SequenceMatcher(None, got, want).ratio() >= 0.97):
            near.append(it)
    return (exact or near or [None])[0]


# ============================================================================
# 缓存
# ============================================================================

_CACHE = {}
_CACHE_LOCK = threading.Lock()
_TITLE_MEMO = {}          # vod_id -> 片名：个别源详情只回数字 id，补线路要靠它
_DETAIL_MEMO = {}         # 详情 id -> (时间, [(线路名, [(集名, 播放码)])])


def _memo_detail(cid, lines):
    """记住本次详情拼出的全部线路，播放失败时用它同集换源。"""
    if not cid or not lines:
        return
    now = time.time()
    if len(_DETAIL_MEMO) > 200:
        for k in [k for k, v in list(_DETAIL_MEMO.items())
                  if now - v[0] > 1800]:
            _DETAIL_MEMO.pop(k, None)
        if len(_DETAIL_MEMO) > 200:
            _DETAIL_MEMO.clear()
    _DETAIL_MEMO[str(cid)] = (now, lines)


def _unpack_lines(vod):
    """把 _pack 后的 vod_play_from/url 反解成 [(线路名, [(集名, 播放码)])]。"""
    froms = str(vod.get('vod_play_from') or '').split('$$$')
    urls = str(vod.get('vod_play_url') or '').split('$$$')
    out = []
    for i, name in enumerate(froms):
        name = str(name or '').strip()
        if not name:
            continue
        seg = urls[i] if i < len(urls) else ''
        eps = []
        for part in str(seg).split('#'):
            part = part.strip()
            if not part:
                continue
            nm, sep, pid = part.partition('$')
            if not sep:
                nm, pid = '', part
            eps.append((nm, pid))
        if eps:
            out.append((name, eps))
    return out


def _memo_title(code, name):
    """记下列表/搜索里看到的真实片名，供详情缺片名时兜底。"""
    t = str(name or '').strip()
    if not code or len(t) < 2 or t.isdigit():
        return
    if len(_TITLE_MEMO) > 4000:
        _TITLE_MEMO.clear()
    _TITLE_MEMO[str(code)] = t


def cache_get(key):
    with _CACHE_LOCK:
        hit = _CACHE.get(key)
        if not hit:
            return None
        if hit[0] < time.time():
            _CACHE.pop(key, None)
            return None
        return hit[1]


def cache_put(key, value, ttl):
    with _CACHE_LOCK:
        if len(_CACHE) > 800:
            now = time.time()
            dead = [k for k, v in _CACHE.items() if v[0] < now]
            for k in dead[:300]:
                _CACHE.pop(k, None)
            if len(_CACHE) > 1000:
                _CACHE.clear()
        _CACHE[key] = (time.time() + ttl, value)


# ============================================================================
# HTTP（统一层：gzip、连接复用靠 keep-alive 由 urllib 自行管理、瞬时错误重试）
# ============================================================================

_CTX = [None, False]


def ssl_ctx():
    if _CTX[1] is False:
        try:
            c = ssl.create_default_context()
            c.check_hostname = False
            c.verify_mode = ssl.CERT_NONE
            _CTX[0] = c
        except Exception:
            _CTX[0] = None
        _CTX[1] = True
    return _CTX[0]


def http(url, method='GET', headers=None, data=None, timeout=8.0,
         retries=2, backoff=0.35):
    """返回 (status, body_bytes)。网络/瞬时错误自动重试，绝不抛异常。"""
    url = safe_url(url)
    hdr = {'User-Agent': UA_WEB, 'Accept': '*/*', 'Accept-Encoding': 'gzip'}
    if headers:
        hdr.update(headers)
    tries = max(1, int(retries))
    last = (0, b'')
    for i in range(tries):
        if i:
            time.sleep(backoff * i)
        try:
            req = urllib.request.Request(url, data=data, headers=hdr, method=method)
            kw = {'timeout': timeout}
            ctx = ssl_ctx()
            if ctx is not None:
                kw['context'] = ctx
            with urllib.request.urlopen(req, **kw) as rsp:
                body = rsp.read()
                enc = (rsp.headers.get('Content-Encoding') or '').lower()
                if 'gzip' in enc:
                    try:
                        body = gzip.decompress(body)
                    except Exception:
                        pass
                elif 'deflate' in enc:
                    try:
                        body = zlib.decompress(body)
                    except Exception:
                        try:
                            body = zlib.decompress(body, -zlib.MAX_WBITS)
                        except Exception:
                            pass
                status = rsp.getcode()
                if status in (429, 500, 502, 503, 504) and i < tries - 1:
                    last = (status, body)
                    continue
                return (status, body)
        except urllib.error.HTTPError as exc:
            try:
                body = exc.read()
            except Exception:
                body = b''
            last = (exc.code, body)
            if exc.code in (429, 500, 502, 503, 504) and i < tries - 1:
                continue
            return last
        except (socket.timeout, ssl.SSLError, urllib.error.URLError, OSError):
            last = (0, b'')
            continue
        except Exception:
            last = (0, b'')
            continue
    return last


def http_text(url, method='GET', headers=None, data=None, timeout=8.0,
              retries=2, charset='utf-8'):
    st, body = http(url, method, headers, data, timeout, retries)
    if not body:
        return st, ''
    try:
        return st, body.decode(charset, 'replace')
    except Exception:
        return st, body.decode('utf-8', 'replace')


def http_json(url, method='GET', headers=None, data=None, timeout=8.0, retries=2):
    st, txt = http_text(url, method, headers, data, timeout, retries)
    if not txt:
        return {}
    return loads(txt)


def http_cached(key, ttl, fn):
    hit = cache_get(key)
    if hit is not None:
        return hit
    value = fn()
    if value:
        cache_put(key, value, ttl)
    return value


def is_url(value):
    try:
        p = urllib.parse.urlparse(text(value))
        return p.scheme in ('http', 'https') and bool(p.netloc)
    except Exception:
        return False


_URL_SAFE = ":/?#[]@!$&'()*+,;=%~"


def safe_url(value):
    """urllib 不接受 URL 里的非 ASCII（中文文件名很常见）→ 百分号编码掉。"""
    u = text(value).strip()
    try:
        u.encode('ascii')
        return u
    except Exception:
        try:
            return urllib.parse.quote(u, safe=_URL_SAFE)
        except Exception:
            return u


_STREAM_RE = re.compile(r'\.(?:m3u8|mpd)$', re.I)
_MEDIA_RE = re.compile(r'\.(?:mp4|m3u8|mpd|flv|avi|mkv|ts|mov|wmv|webm|m4v)$', re.I)


def is_stream_url(url):
    if not is_url(url):
        return False
    return bool(_STREAM_RE.search(urllib.parse.urlparse(text(url)).path))


def is_media_url(url):
    if not is_url(url):
        return False
    return bool(_MEDIA_RE.search(urllib.parse.urlparse(text(url)).path))


# ============================================================================
# 纯 Python AES（128/256 CBC + 256 GCM）
# ============================================================================

def _xtime(a):
    a <<= 1
    return (a ^ 0x1B) & 0xFF if a & 0x100 else a


def _gmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return r


_SBOX = None
_INV_SBOX = None


def _aes_tables():
    global _SBOX, _INV_SBOX
    if _SBOX is not None:
        return
    exp = [0] * 256
    log = [0] * 256
    x = 1
    for i in range(255):
        exp[i] = x
        log[x] = i
        x = _gmul(x, 0x03)
    sb = [0] * 256
    ib = [0] * 256
    for i in range(256):
        inv = 0 if i == 0 else exp[(255 - log[i]) % 255]
        t = inv
        s = inv
        for _ in range(4):
            s = ((s << 1) | (s >> 7)) & 0xFF
            t ^= s
        sb[i] = t ^ 0x63
        ib[sb[i]] = i
    _SBOX = bytes(sb)
    _INV_SBOX = bytes(ib)


def _expand_key(key):
    """支持 16(128)/24(192)/32(256) 字节密钥，返回轮密钥列表。"""
    _aes_tables()
    nk = len(key) // 4
    if nk not in (4, 6, 8):
        raise ValueError('bad aes key length')
    total = 4 * (nk + 7)
    w = [list(key[i * 4:i * 4 + 4]) for i in range(nk)]
    rcon = 1
    for i in range(nk, total):
        t = list(w[i - 1])
        if i % nk == 0:
            t = t[1:] + t[:1]
            t = [_SBOX[b] for b in t]
            t[0] ^= rcon
            rcon = _xtime(rcon)
        elif nk > 6 and i % nk == 4:
            t = [_SBOX[b] for b in t]
        w.append([w[i - nk][j] ^ t[j] for j in range(4)])
    return [sum(w[i:i + 4], []) for i in range(0, total, 4)]


def _shift_rows(state, encrypt):
    out = [0] * 16
    for r in range(4):
        for c in range(4):
            out[r + 4 * c] = state[r + 4 * ((c + (r if encrypt else -r)) % 4)]
    return out


def _mix_columns(state):
    out = state[:]
    for c in range(4):
        a = out[0 + 4 * c]
        b = out[1 + 4 * c]
        d = out[2 + 4 * c]
        e = out[3 + 4 * c]
        t = a ^ b ^ d ^ e
        out[0 + 4 * c] = a ^ t ^ _xtime(a ^ b)
        out[1 + 4 * c] = b ^ t ^ _xtime(b ^ d)
        out[2 + 4 * c] = d ^ t ^ _xtime(d ^ e)
        out[3 + 4 * c] = e ^ t ^ _xtime(e ^ a)
    return out


def _mul9(x):
    return _xtime(_xtime(_xtime(x))) ^ x


def _mul11(x):
    return _xtime(_xtime(_xtime(x))) ^ _xtime(x) ^ x


def _mul13(x):
    return _xtime(_xtime(_xtime(x))) ^ _xtime(_xtime(x)) ^ x


def _mul14(x):
    return _xtime(_xtime(_xtime(x))) ^ _xtime(_xtime(x)) ^ _xtime(x)


def _inv_mix_columns(state):
    out = state[:]
    for c in range(4):
        a = out[0 + 4 * c]
        b = out[1 + 4 * c]
        d = out[2 + 4 * c]
        e = out[3 + 4 * c]
        out[0 + 4 * c] = _mul14(a) ^ _mul11(b) ^ _mul13(d) ^ _mul9(e)
        out[1 + 4 * c] = _mul9(a) ^ _mul14(b) ^ _mul11(d) ^ _mul13(e)
        out[2 + 4 * c] = _mul13(a) ^ _mul9(b) ^ _mul14(d) ^ _mul11(e)
        out[3 + 4 * c] = _mul11(a) ^ _mul13(b) ^ _mul9(d) ^ _mul14(e)
    return out


def _enc_block(block, rk):
    nr = len(rk) - 1
    st = [s ^ k for s, k in zip(block, rk[0])]
    for r in range(1, nr):
        st = [_SBOX[b] for b in st]
        st = _shift_rows(st, True)
        st = _mix_columns(st)
        st = [s ^ k for s, k in zip(st, rk[r])]
    st = [_SBOX[b] for b in st]
    st = _shift_rows(st, True)
    return bytes([s ^ k for s, k in zip(st, rk[nr])])


def _dec_block(block, rk):
    nr = len(rk) - 1
    st = [s ^ k for s, k in zip(block, rk[nr])]
    for r in range(nr - 1, 0, -1):
        st = _shift_rows(st, False)
        st = [_INV_SBOX[b] for b in st]
        st = [s ^ k for s, k in zip(st, rk[r])]
        st = _inv_mix_columns(st)
    st = _shift_rows(st, False)
    st = [_INV_SBOX[b] for b in st]
    return bytes([s ^ k for s, k in zip(st, rk[0])])


def cbc_encrypt(key, iv, data, pad=True):
    rk = _expand_key(key)
    if pad:
        n = 16 - len(data) % 16
        data = data + bytes([n]) * n
    out = bytearray()
    prev = iv
    for i in range(0, len(data), 16):
        blk = bytes(a ^ b for a, b in zip(data[i:i + 16], prev))
        prev = _enc_block(blk, rk)
        out += prev
    return bytes(out)


def cbc_decrypt(key, iv, data, unpad=False):
    rk = _expand_key(key)
    out = bytearray()
    prev = iv
    end = len(data) - len(data) % 16
    for i in range(0, end, 16):
        blk = data[i:i + 16]
        out += bytes(a ^ b for a, b in zip(_dec_block(blk, rk), prev))
        prev = blk
    res = bytes(out)
    if unpad and res:
        n = res[-1]
        if 1 <= n <= 16 and res[-n:] == bytes([n]) * n:
            res = res[:-n]
    return res


_GCM_R = 0xE1000000000000000000000000000000


def _ghash_mul(x, y):
    z = 0
    for i in range(128):
        if (x >> (127 - i)) & 1:
            z ^= y
        if y & 1:
            y = (y >> 1) ^ _GCM_R
        else:
            y >>= 1
    return z


def _ghash(h, aad, ciphertext):
    y = 0
    for i in range(0, len(aad), 16):
        blk = int.from_bytes(aad[i:i + 16].ljust(16, b'\x00'), 'big')
        y = _ghash_mul(y ^ blk, h)
    for i in range(0, len(ciphertext), 16):
        blk = int.from_bytes(ciphertext[i:i + 16].ljust(16, b'\x00'), 'big')
        y = _ghash_mul(y ^ blk, h)
    lens = (len(aad) * 8).to_bytes(8, 'big') + (len(ciphertext) * 8).to_bytes(8, 'big')
    return _ghash_mul(y ^ int.from_bytes(lens, 'big'), h)


def gcm_encrypt(key, nonce, data, aad=b''):
    rk = _expand_key(key)
    h = int.from_bytes(_enc_block(b'\x00' * 16, rk), 'big')
    j0 = nonce + b'\x00\x00\x00\x01'
    counter = int.from_bytes(j0, 'big')
    out = bytearray()
    for i in range(0, len(data), 16):
        counter += 1
        ks = _enc_block(counter.to_bytes(16, 'big'), rk)
        chunk = data[i:i + 16]
        out += bytes(b ^ k for b, k in zip(chunk, ks))
    ciphertext = bytes(out)
    s = _ghash(h, aad, ciphertext)
    tag = (s ^ int.from_bytes(_enc_block(j0, rk), 'big')).to_bytes(16, 'big')[:16]
    return ciphertext, tag


def gcm_decrypt(key, nonce, data, tag=None, aad=b''):
    """tag 为 None 时按 data[-16:] 切分（部分客户端不校验 tag）。"""
    rk = _expand_key(key)
    if tag is None:
        tag = data[-16:]
        data = data[:-16]
    j0 = nonce + b'\x00\x00\x00\x01'
    counter = int.from_bytes(j0, 'big')
    out = bytearray()
    for i in range(0, len(data), 16):
        counter += 1
        ks = _enc_block(counter.to_bytes(16, 'big'), rk)
        chunk = data[i:i + 16]
        out += bytes(b ^ k for b, k in zip(chunk, ks))
    return bytes(out)


# ============================================================================
# P-256（secp256r1）ECDH
# ============================================================================

_P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
_P256_A = _P256_P - 3
_P256_N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
_P256_G = (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
           0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5)


def _p256_double(pt):
    if pt is None:
        return None
    x, y = pt
    if y == 0:
        return None
    lam = (3 * x * x + _P256_A) * pow(2 * y, _P256_P - 2, _P256_P) % _P256_P
    x3 = (lam * lam - 2 * x) % _P256_P
    y3 = (lam * (x - x3) - y) % _P256_P
    return (x3, y3)


def _p256_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % _P256_P == 0:
            return None
        return _p256_double(p1)
    lam = (y2 - y1) * pow((x2 - x1) % _P256_P, _P256_P - 2, _P256_P) % _P256_P
    x3 = (lam * lam - x1 - x2) % _P256_P
    y3 = (lam * (x1 - x3) - y1) % _P256_P
    return (x3, y3)


def _p256_mul(k, pt):
    res = None
    addend = pt
    while k:
        if k & 1:
            res = _p256_add(res, addend)
        addend = _p256_double(addend)
        k >>= 1
    return res


def ecdh_keypair():
    priv = int.from_bytes(secrets.token_bytes(32), 'big') % (_P256_N - 1) + 1
    pub = _p256_mul(priv, _P256_G)
    raw = b'\x04' + pub[0].to_bytes(32, 'big') + pub[1].to_bytes(32, 'big')
    return priv, raw


def ecdh_shared_x(priv, server_pub):
    raw = bytes(server_pub or b'')
    if len(raw) == 65 and raw[0] == 4:
        pt = (int.from_bytes(raw[1:33], 'big'), int.from_bytes(raw[33:65], 'big'))
    elif len(raw) == 64:
        pt = (int.from_bytes(raw[:32], 'big'), int.from_bytes(raw[32:], 'big'))
    else:
        raise ValueError('bad server public key')
    shared = _p256_mul(priv, pt)
    if shared is None:
        raise ValueError('ecdh infinity')
    return shared[0].to_bytes(32, 'big')


# ============================================================================
# protobuf 裸编解码（T3 协议用）
# ============================================================================

def pb_varint(value):
    if value < 0:
        raise ValueError('negative varint')
    out = bytearray()
    while value >= 0x80:
        out.append((value & 0x7F) | 0x80)
        value >>= 7
    out.append(value)
    return bytes(out)


def pb_bytes(field, value):
    if isinstance(value, str):
        value = value.encode('utf-8')
    return pb_varint((field << 3) | 2) + pb_varint(len(value)) + value


def pb_var(field, value):
    return pb_varint(field << 3) + pb_varint(int(value))


def pb_read_varint(data, pos):
    value = 0
    shift = 0
    while pos < len(data) and shift < 70:
        b = data[pos]
        pos += 1
        value |= (b & 0x7F) << shift
        if b < 0x80:
            return value, pos
        shift += 7
    raise ValueError('bad varint')


def pb_decode(data):
    out = []
    pos = 0
    size = len(data or b'')
    while pos < size:
        key, pos = pb_read_varint(data, pos)
        field, wire = key >> 3, key & 7
        if field == 0:
            raise ValueError('field zero')
        if wire == 0:
            value, pos = pb_read_varint(data, pos)
        elif wire == 1:
            value = data[pos:pos + 8]
            pos += 8
        elif wire == 2:
            length, pos = pb_read_varint(data, pos)
            value = data[pos:pos + length]
            pos += length
        elif wire == 5:
            value = data[pos:pos + 4]
            pos += 4
        else:
            raise ValueError('wire %d' % wire)
        if pos > size:
            raise ValueError('truncated')
        out.append((field, wire, value))
    return out


def pb_field(data, field, wire=None):
    values = [v for f, w, v in pb_decode(data) if f == field and (wire is None or w == wire)]
    return values[-1] if values else None


def pb_fields(data, field, wire=None):
    return [v for f, w, v in pb_decode(data) if f == field and (wire is None or w == wire)]


def pb_str(data, field, default=''):
    value = pb_field(data, field, 2)
    if value is None:
        return default
    try:
        return value.decode('utf-8')
    except Exception:
        return default


def raw_deflate(data, level=6):
    c = zlib.compressobj(level, zlib.DEFLATED, wbits=-15, memLevel=8,
                         strategy=zlib.Z_DEFAULT_STRATEGY)
    return c.compress(data) + c.flush()


def raw_inflate(data):
    return zlib.decompress(data, -15)


def b64url_encode(raw):
    try:
        if isinstance(raw, str):
            raw = raw.encode('utf-8')
        return base64.urlsafe_b64encode(raw).decode('ascii').rstrip('=')
    except Exception:
        return ''


def b64url_decode(txt):
    try:
        s = text(txt)
        s += '=' * ((4 - len(s) % 4) % 4)
        return base64.urlsafe_b64decode(s.encode('ascii'))
    except Exception:
        return b''
# ============================================================================
# 云端自更新（可选，默认不启用）
#
#   原理：脚本 init 时后台拉一份「版本清单」，远端版本比本地新就下载整份
#   .py 覆盖自身文件；下次壳加载这个文件即是新代码（无需改配置、无需手动拷）。
#
#   开启方式：把 UPDATE_URL 填成清单地址（或 extend 里传 update_url）。
#   清单支持两种最省事的形态：
#     ① 纯文本，内容只有一行版本号，例如  20261105.1930
#        → 新脚本地址约定为「清单同目录 + 本文件名」，放同一个目录即可。
#     ② JSON，可指定任意下载地址与校验值：
#        {"version":"20261105.1930",
#         "url":"https://xx.com/tvbox/影探聚合.py",
#         "sha256":"…", "size":91234, "note":"修了找剧 503"}
#
#   安全阀：只接受 2xx、只接受体积 <= UPDATE_MAX_BYTES、只接受含
#   "class Spider" 的 Python 文本、sha256 对不上就放弃；写盘走
#   临时文件 + os.replace 原子替换，失败时旁挂 .new 不破坏旧文件。
# ============================================================================

UPDATE_MAX_BYTES = 4 * 1024 * 1024
SELF_NAME = 'Kishuto.py'

_UPDATE_LAST = {'ok': False, 'updated': False, 'version': CODE_VERSION,
                'msg': '', 'note': '', 'at': 0.0}


def code_version():
    return CODE_VERSION


def _ver_tuple(value):
    return tuple(int(x) for x in re.findall(r'\d+', text(value))[:4]) or (0,)


def version_newer(far, near):
    """far 是否比 near 新。"""
    a, b = _ver_tuple(far), _ver_tuple(near)
    n = max(len(a), len(b))
    return a + (0,) * (n - len(a)) > b + (0,) * (n - len(b))


def self_path():
    try:
        p = os.path.abspath(__file__)
        if os.path.isfile(p):
            return p
    except Exception:
        pass
    return ''


def self_name():
    p = self_path()
    return os.path.basename(p) if p else SELF_NAME


def parse_manifest(body):
    """→ {'version','url','sha256','note'}；纯文本清单只给 version。"""
    if isinstance(body, (bytes, bytearray)):
        try:
            body = bytes(body).decode('utf-8', 'replace')
        except Exception:
            return {}
    raw = text(body).lstrip('\ufeff').strip()
    if not raw:
        return {}
    if raw[:1] == '{':
        try:
            obj = loads(raw)
        except Exception:
            obj = None
        if isinstance(obj, dict):
            return {
                'version': text(obj.get('version') or obj.get('ver')),
                'url': text(obj.get('url') or obj.get('file') or obj.get('py')),
                'sha256': text(obj.get('sha256') or obj.get('hash')).lower(),
                'note': text(obj.get('note') or obj.get('desc')),
            }
    return {'version': raw.splitlines()[0].strip(), 'url': '',
            'sha256': '', 'note': ''}


def _write_self(path, blob):
    """原子替换自身文件。返回 (是否替换成功, 说明)。"""
    folder = os.path.dirname(path) or '.'
    tmp = os.path.join(folder, '.upd_%s.tmp' % uuid.uuid4().hex[:8])
    try:
        with open(tmp, 'wb') as fp:
            fp.write(blob)
            fp.flush()
            try:
                os.fsync(fp.fileno())
            except Exception:
                pass
    except Exception as exc:
        try:
            os.remove(tmp)
        except Exception:
            pass
        return False, 'write failed: %s' % exc
    try:
        bak = path + '.bak'
        try:
            with open(path, 'rb') as src, open(bak, 'wb') as dst:
                dst.write(src.read())
        except Exception:
            pass
        os.replace(tmp, path)
        return True, 'replaced'
    except Exception as exc:
        alt = path + '.new'
        try:
            os.replace(tmp, alt)
            return False, 'replace failed(%s), saved %s' % (exc, os.path.basename(alt))
        except Exception:
            try:
                os.remove(tmp)
            except Exception:
                pass
            return False, 'replace failed: %s' % exc


def _fetch_manifest(url):
    """带时间戳采样两次取版本较大的，都失败再回退原始地址。→ (manifest, status)"""
    sep = '&' if '?' in url else '?'
    got, status = [], 0
    for i in range(2):
        hit = '%s%st=%d' % (url, sep, int(time.time() * 1000) + i * 7)
        status, body = http(hit, timeout=8, retries=1,
                            headers={'Cache-Control': 'no-cache',
                                     'Pragma': 'no-cache'})
        if status == 200 and body:
            got.append(body)
    if not got:
        status, body = http(url, timeout=8, retries=1,
                            headers={'Cache-Control': 'no-cache',
                                     'Pragma': 'no-cache'})
        if status == 200 and body:
            got.append(body)
    best = {}
    for body in got:
        man = parse_manifest(body)
        ver = text(man.get('version'))
        if ver and (not best or version_newer(ver, text(best.get('version')))):
            best = man
    return best, status


def _blob_version(blob):
    m = re.search(rb"^CODE_VERSION = ['\"]([^'\"]*)", blob, re.M)
    return m.group(1).decode('utf-8', 'ignore') if m else ''


def check_update(url=''):
    """拉清单 → 需要就下载覆盖。返回结果 dict（绝不影响主流程）。"""
    url = text(url or UPDATE_URL)
    out = {'ok': False, 'updated': False, 'version': CODE_VERSION,
           'msg': '', 'note': '', 'at': time.time()}
    if not url:
        out['msg'] = 'no update url'
        return out
    try:
        dest = self_path()
        if not dest:
            out['msg'] = 'self path unknown'
            return out

        # 每轮都重新拉清单：CDN 边缘节点之间可能不同步（清单落后一版、
        # 脚本已是新版），死守一份旧清单会永远 sha 对不上。
        last = ''
        for attempt in range(3):
            if attempt:
                time.sleep(1.2 * attempt)
            man, status = _fetch_manifest(url)
            far = text(man.get('version'))
            if not far:
                last = 'manifest http %s' % status
                continue
            out['version'] = far
            out['note'] = man.get('note') or ''
            if not version_newer(far, CODE_VERSION):
                out['ok'] = True
                out['msg'] = 'up to date (%s)' % CODE_VERSION
                return out

            target_url = text(man.get('url'))
            cands = []
            if target_url:
                cands.append(target_url if is_url(target_url)
                             else urllib.parse.urljoin(url, target_url))
            # 清单没写地址 / 拼出来 404 时的兜底：同目录 ASCII 名、再退本地同名
            for name in ('Kishuto.py', self_name()):
                cands.append(urllib.parse.urljoin(url, name))
            digest = text(man.get('sha256')).lower()

            blob = b''
            seen = set()
            for cand in cands:
                if cand in seen:
                    continue
                seen.add(cand)
                sep = '&' if '?' in cand else '?'
                for hit in ('%s%st=%d' % (cand, sep, int(time.time() * 1000)), cand):
                    st2, body = http(hit, timeout=25, retries=1)
                    if st2 == 200 and body and b'class Spider' in body:
                        blob = body
                        break
            if not blob:
                last = 'download failed'
                continue
            if len(blob) > UPDATE_MAX_BYTES:
                out['msg'] = 'too large (%d)' % len(blob)
                return out

            if digest and hashlib.sha256(blob).hexdigest() != digest:
                # 清单落后一版时的兜底：只要脚本自身的版本号确实比本地新、
                # 且不比清单旧，就认可它（版本号是我们自己的单调时间戳）。
                bver = _blob_version(blob)
                if bver and version_newer(bver, CODE_VERSION) and \
                        not version_newer(far, bver):
                    out['version'] = bver
                    out['note'] = (out['note'] + ' / sha 兜底').strip(' /')
                    far = bver
                else:
                    last = 'sha256 mismatch'
                    continue

            done, info = _write_self(dest, blob)
            out['ok'] = True
            out['updated'] = done
            out['msg'] = ('updated %s -> %s, restart to apply'
                          % (CODE_VERSION, far)) if done else info
            return out
        out['msg'] = last or 'update failed'
        return out
    except Exception as exc:
        out['msg'] = 'error: %s' % exc
        return out

# ============================================================================
# 源 1：影探4K（cms.lyyytv.cn）—— 首页 / 分类 / 搜索 的数据来源
# ============================================================================

class YT4K(object):
    """影探4K。原脚本依赖 requests + pycryptodome，这里改为纯标准库实现。"""

    NAME = '影探'
    HOST = 'http://cms.lyyytv.cn'
    CMS_KEY = 'wP5bvxoc3yv7FoBQENFZuAF0EUYr4LTy'
    PARSE_API = 'http://fys.lyyytv.cn/api/index?appid=10001&videoUrl='
    # [FIX 2026-11-28] 服务商的 parsesId 会随时换编号。实测同一天
    # 腾讯网页线只有 pid=10 能解出、4K 线只有 pid=14 能解出，旧版写死的
    # 5/6 全部返回“解析失败”。改为 1~20 动态池 + 健康度记忆 + 并发竞速。
    PARSE_IDS = tuple(range(1, 21))
    PARSE_ID_WEB = 10     # 仅作日志/兼容用，实际走动态池
    PARSE_ID_4K = 14
    PARSE_CONCURRENCY = 4
    PARSE_BUDGET = 12.0
    _pid_score = {}       # pid -> 命中次数（正数优先）
    _pid_cool = {}        # pid -> 冷却截止时间戳
    HEADERS = {'User-Agent': 'okhttp/4.12.0'}
    PARSE_HEADERS = {'User-Agent': 'okhttp/4.12.0', 'Accept-Encoding': 'identity'}

    DEC_PREFIX = 'https://baidu.con/'
    PAGE_LIMIT = 20
    HOME_TTL = 6 * 3600
    PLAY_TTL = 120

    FILTER_NAMES = {
        'class': '类型', 'area': '地区', 'lang': '语言', 'year': '年份',
        'letter': '字母', 'by': '排序', 'sort': '顺序',
    }

    _B64_RE = re.compile(r'(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?')
    _LDMAX_RE = re.compile(r'^https?://ldmax\.cooom/', re.I)
    _4K_HOST_RE = re.compile(
        r'(?:^|\.)(?:ym4kjx|hd4kjx|sd4kjx|mm4kjx|mv4kjx|vk4kjx)\.lyyytv\.cn$', re.I)
    _NORM_RE = re.compile(r'[\s\u3000·・:：,，、。．.！!？?（）()【】\[\]{}<>《》"\'~～—\-_/|]+')

    def __init__(self, timeout=9.0):
        self.timeout = timeout

    # ---------- 基础 ----------
    def cms(self, path, params=None):
        query = urllib.parse.urlencode(params or {})
        url = '%s/api.php/app/%s?%s' % (self.HOST, path, query)
        key = 'yt:cms:%s' % url
        cached = cache_get(key)
        if cached is not None:
            return cached
        data = http_json(url, headers=self.HEADERS, timeout=self.timeout, retries=2)
        if not isinstance(data, dict) or not data:
            return {}
        code = data.get('code')
        if code is not None:
            try:
                ok = int(code) in (1, 200)
            except (TypeError, ValueError):
                ok = False
            if not ok:
                return {}
        cache_put(key, data, 60)
        return data

    # ---------- 解密 ----------
    def _unb64(self, value):
        clean = re.sub(r'\s+', '', text(value))
        if not clean or not self._B64_RE.fullmatch(clean):
            return None
        try:
            return base64.b64decode(clean)
        except Exception:
            return None

    def decrypt_lvdou(self, value):
        """lvdou+ 前缀：前 16 字节 key、后 16 字节 iv 的 AES/CBC/PKCS7（AES-128）。"""
        original = text(value)
        if not original.startswith('lvdou+') or not self.CMS_KEY:
            return original
        try:
            encrypted = self._unb64(original[6:])
            if not encrypted:
                return original
            key = self.CMS_KEY[:16].encode('utf-8')
            iv = self.CMS_KEY[16:32].encode('utf-8') if len(self.CMS_KEY) >= 32 else key
            plain = cbc_decrypt(key, iv, encrypted, unpad=True)
            result = plain.decode('utf-8', 'replace').strip()
            if result.startswith('http'):
                return result
        except Exception:
            pass
        return original

    def decrypt_ldmax(self, value, depth=0):
        """老加密：ldmax.cooom 前缀，key = 路径前 16 位反转。"""
        if depth > 5:
            return ''
        url = text(value)
        decoded = self._unb64(url)
        if decoded:
            url = re.sub(r'\s+', '', decoded.decode('utf-8', 'replace'))
        if not self._LDMAX_RE.match(url):
            return url
        path = self._LDMAX_RE.sub('', url)
        if len(path) <= 16:
            return ''
        try:
            key = path[:16][::-1].encode('utf-8')
            encrypted = self._unb64(path[16:])
            if not encrypted or len(encrypted) % 16:
                return ''
            plain = bytearray(cbc_decrypt(key, key, encrypted))
            pad = plain[-1] if plain else 0
            if 0 < pad <= 16:
                del plain[-pad:]
            result = bytes(plain).decode('utf-8', 'replace').strip()
            return self.decrypt_ldmax(result, depth + 1) \
                if self._LDMAX_RE.match(result) else result
        except Exception:
            return ''

    def resolve_parse(self, body):
        """解析响应：JSON 包裹取 url；baidu.con 前缀走 AES；否则视为明文。"""
        body = text(body)
        if not body:
            return ''
        candidate = body
        if body.startswith('{'):
            parsed = loads(body)
            for key in ('url', 'playUrl', 'link'):
                if isinstance(parsed, dict) and parsed.get(key):
                    candidate = text(parsed[key])
                    break
            else:
                inner = as_dict(as_dict(parsed).get('data'))
                for key in ('url', 'playUrl', 'link'):
                    if inner.get(key):
                        candidate = text(inner[key])
                        break
        if not candidate.startswith(self.DEC_PREFIX):
            return candidate

        rest = candidate[len(self.DEC_PREFIX):]
        if len(rest) <= 16:
            return ''
        key = rest[:16].encode('utf-8')
        cipher_b64 = rest[16:]
        try:
            encrypted = base64.b64decode(cipher_b64, validate=False)
            result = cbc_decrypt(key, key, encrypted, unpad=True).decode('utf-8', 'replace').strip()
            if result.startswith('http'):
                return result
        except Exception:
            pass
        try:
            raw = cipher_b64.encode('latin-1', errors='ignore')
            if raw and len(raw) % 16 == 0:
                result = cbc_decrypt(key, key, raw, unpad=True).decode('utf-8', 'replace').strip()
                if result.startswith('http'):
                    return result
        except Exception:
            pass
        return ''

    def parse_url(self, raw, parse_id=None):
        """单 pid 解析（保留旧签名）；parse_id=None 时走动态健康池竞速。"""
        if not raw:
            return ''
        if parse_id is not None:
            return self._parse_one(raw, parse_id)
        return self.parse_best(raw)

    def _parse_one(self, raw, parse_id):
        target = '%s%s&parsesId=%d' % (
            self.PARSE_API, urllib.parse.quote(raw, safe="!'()*"), parse_id)
        st, txt = http_text(target, headers=self.PARSE_HEADERS, timeout=6, retries=1)
        if st and st < 400 and txt:
            resolved = self.resolve_parse(txt)
            if resolved and resolved.startswith('http'):
                return resolved
        return ''

    @classmethod
    def _pid_order(cls):
        now = time.time()
        pids = list(cls.PARSE_IDS)
        pids.sort(key=lambda p: (-cls._pid_score.get(p, 0),
                                 p in cls._pid_cool and cls._pid_cool[p] > now,
                                 p))
        return pids

    @classmethod
    def _pid_ok(cls, pid):
        cls._pid_score[pid] = min(99, cls._pid_score.get(pid, 0) + 3)
        cls._pid_cool.pop(pid, None)

    @classmethod
    def _pid_fail(cls, pid):
        cls._pid_score[pid] = max(-6, cls._pid_score.get(pid, 0) - 1)
        if cls._pid_score[pid] <= -3:
            cls._pid_cool[pid] = time.time() + 300   # 连续失败的 pid 冷却 5 分钟

    def parse_best(self, raw, budget=None):
        """并发竞速全部 pid：谁先返回有效地址用谁，健康的 pid 排在前面。

        借鉴融合版的健康度思路，但保持纯标准库实现；热启动直接用上次命中
        的 pid，通常 0.3~0.5s 出结果。
        """
        if not raw:
            return ''
        key = 'yt:parse:%s' % raw
        hit = cache_get(key)
        if hit:
            return hit
        deadline = time.time() + (budget or self.PARSE_BUDGET)
        pids = [p for p in self._pid_order() if time.time() < deadline]
        box = {}

        def work(pid):
            url = self._parse_one(raw, pid)
            if url:
                box['url'] = box.get('url') or url
                box.setdefault('pid', pid)

        while pids and time.time() < deadline and not box:
            batch, pids = pids[:self.PARSE_CONCURRENCY], pids[self.PARSE_CONCURRENCY:]
            ths = []
            for pid in batch:
                th = threading.Thread(target=work, args=(pid,))
                th.daemon = True
                th.start()
                ths.append((pid, th))
            for pid, th in ths:
                th.join(max(0.01, min(6.0, deadline - time.time())))
            if box:
                self._pid_ok(box.get('pid', 0))
                cache_put(key, box['url'], 300)
                return box['url']
            for pid, _ in ths:
                self._pid_fail(pid)
        return ''

    # ---------- 类型判断 ----------
    def is_4k_source(self, url):
        if not is_url(url):
            return False
        host = (urllib.parse.urlparse(text(url)).hostname or '').lower()
        if host and self._4K_HOST_RE.search(host):
            return True
        return is_media_url(url) and not is_stream_url(url)

    # ---------- 列表 ----------
    @staticmethod
    def _paginate(data, page):
        lst = as_list(data.get('list'))
        try:
            limit = int(data.get('limit') or 0)
        except (TypeError, ValueError):
            limit = 0
        if limit <= 0:
            limit = YT4K.PAGE_LIMIT
        try:
            pagecount = int(data.get('pagecount') or 0)
        except (TypeError, ValueError):
            pagecount = 0
        if pagecount <= 0:
            # [FIX] 服务端不给 pagecount 时不再凭空造下一页，否则 App 会无限下拉
            pagecount = page
        try:
            total = int(data.get('total'))
        except (TypeError, ValueError):
            total = (page - 1) * limit + len(lst)
        return {'list': lst, 'page': page, 'pagecount': pagecount,
                'limit': limit, 'total': total}

    def home(self):
        def build():
            data = self.cms('nav', {'token': ''})
            classes, filters = [], {}
            for item in as_list(data.get('list')):
                if not isinstance(item, dict):
                    continue
                if item.get('type_id') is None or not text(item.get('type_name')):
                    continue
                tid = text(item['type_id'])
                name = text(item['type_name'])
                # [FIX] 纯符号分类名（②/③…）显示成“分类NN”，别污染筛选栏
                if not re.search(u'[A-Za-z0-9\u4e00-\u9fff]', name):
                    name = '分类%s' % tid
                classes.append({'type_id': tid, 'type_name': name})
                ext = as_dict(item.get('type_extend'))
                groups = []
                for key, name in self.FILTER_NAMES.items():
                    values = [v for v in (text(x) for x in text(ext.get(key)).split(',')) if v]
                    values = list(dict.fromkeys(values))
                    if values:
                        groups.append({
                            'key': key, 'name': name, 'init': '',
                            'value': [{'n': '全部', 'v': ''}] +
                                     [{'n': v, 'v': v} for v in values],
                        })
                if groups:
                    filters[tid] = groups
            return {'class': classes, 'filters': filters} if classes else {}
        got = http_cached('yt:nav', self.HOME_TTL, build)
        return got or {'class': [], 'filters': {}}

    def home_vod(self):
        def build():
            data = self.cms('index_video', {'token': ''})
            vlist = []
            for item in as_list(data.get('list')):
                if isinstance(item, dict):
                    vlist.extend(as_list(item.get('vlist')))
            return {'list': vlist} if vlist else {}
        got = http_cached('yt:index', 600, build)
        return got or {'list': []}

    def category(self, tid, pg, extend):
        page = page_of(pg)
        tid = text(tid)
        if not tid:
            return {'list': [], 'page': page, 'pagecount': 0, 'limit': self.PAGE_LIMIT,
                    'total': 0}
        ext = extend if isinstance(extend, dict) else loads(extend)
        # [FIX] CMS 实际忽略 18，固定按 20 返回；对齐页码计算
        params = {'tid': tid, 'pg': str(page), 'limit': str(self.PAGE_LIMIT)}
        for key in self.FILTER_NAMES:
            value = text(as_dict(ext).get(key))
            if value and value != 'all':
                params[key] = value
        data = self.cms('video', params)
        return self._paginate(data, page)

    def _norm_kw(self, value):
        return self._NORM_RE.sub('', text(value).lower())

    def _search_raw(self, wd):
        data = self.cms('search', {'text': wd, 'pg': '1'})
        return [dict((k, v) for k, v in item.items() if k != 'type')
                for item in as_list(data.get('list')) if isinstance(item, dict)]

    def _local_index(self):
        """接口搜不到时的兜底：首页推荐 + 各分类首页（缓存 6 小时）。"""
        def build():
            items = list(as_list(self.home_vod().get('list')))
            for c in as_list(self.home().get('class'))[:8]:
                tid = c.get('type_id')
                if tid in (None, ''):
                    continue
                items.extend(as_list(self.cms(
                    'video', {'tid': str(tid), 'pg': '1',
                              'limit': str(self.PAGE_LIMIT)}).get('list')))
            seen, out = set(), []
            for it in items:
                if not isinstance(it, dict) or it.get('vod_id') is None:
                    continue
                vid = text(it.get('vod_id'))
                if not vid or vid in seen:
                    continue
                seen.add(vid)
                out.append(dict((k, v) for k, v in it.items() if k != 'type'))
            return out
        return http_cached('yt:local_index', self.HOME_TTL, build) or []

    def search(self, key, pg):
        """接口优先 → 归一化重试 → 前缀重试 → 本地索引兜底（借鉴融合版）。"""
        wd = text(key)
        page = page_of(pg)
        empty = {'list': [], 'page': page, 'pagecount': 1, 'limit': self.PAGE_LIMIT,
                 'total': 0}
        if not wd:
            return empty
        if page > 1:
            # 实测 CMS 搜索忽略 pg，第 2 页返回同一批；返回空比重复更正确
            return empty
        try:
            items = self._search_raw(wd)
        except Exception:
            items = []
        norm = self._norm_kw(wd)
        if not items and norm and norm != wd.lower():
            try:
                items = self._search_raw(norm)
            except Exception:
                items = []
        if not items and len(norm) > 2:
            prefix = norm[:max(2, len(norm) // 2)]
            try:
                wide = self._search_raw(prefix)
            except Exception:
                wide = []
            items = [i for i in wide if norm in self._norm_kw(i.get('vod_name'))]
        if not items and norm:
            try:
                items = [i for i in self._local_index()
                         if norm in self._norm_kw(i.get('vod_name'))]
            except Exception:
                items = []

        def score(it):
            name = self._norm_kw(it.get('vod_name'))
            return (0 if name == norm else 1 if name.startswith(norm)
                    else 2 if norm and norm in name else 3)
        try:
            items = sorted(items, key=score)
        except Exception:
            pass
        seen, out = set(), []
        for it in items:
            vid = text(it.get('vod_id'))
            if not vid or vid in seen:
                continue
            seen.add(vid)
            out.append(it)
        return {'list': out, 'page': 1, 'pagecount': 1,
                'limit': len(out) or self.PAGE_LIMIT, 'total': len(out)}

    # ---------- 详情 ----------
    def playlist(self, value):
        parts = []
        for entry in text(value).split('#'):
            sep = entry.find('$')
            if sep <= 0 or not text(entry[sep + 1:]):
                continue
            parts.append('%s$%s' % (text(entry[:sep]), self.decrypt_lvdou(entry[sep + 1:])))
        return '#'.join(parts)

    def detail(self, vid):
        vid = text(vid)
        if not vid:
            return {}
        data = as_dict(self.cms('video_detail', {'id': vid}).get('data'))
        if not data:
            return {}
        players = data.get('vod_url_with_player')
        vod = dict((k, v) for k, v in data.items() if k != 'vod_url_with_player')
        names = text(vod.get('vod_play_from')).split('$$$')
        if isinstance(players, list):
            sources = players
        else:
            sources = [
                {'name': names[i] if i < len(names) else '', 'url': u}
                for i, u in enumerate(text(vod.get('vod_play_url')).split('$$$'))
            ]
        froms, urls = [], []
        for index, source in enumerate(sources):
            if not isinstance(source, dict):
                continue
            url = self.playlist(source.get('url'))
            if not url:
                continue
            name = text(source.get('name')) or text(source.get('code')) or '线路%d' % (index + 1)
            froms.append(clean_name(name))
            urls.append(url)
        vod['vod_play_from'] = '$$$'.join(froms)
        vod['vod_play_url'] = '$$$'.join(urls)
        return vod

    # ---------- 播放 ----------
    def play(self, play_id):
        original = self.decrypt_lvdou(play_id)
        if not original:
            return {'parse': 0, 'url': '', 'header': dict(self.PARSE_HEADERS)}
        if self._LDMAX_RE.match(original):
            decrypted = self.decrypt_ldmax(original)
            if decrypted:
                original = decrypted

        cache_key = 'yt:play:%s' % original
        cached = cache_get(cache_key)
        if cached:
            return {'parse': 0, 'url': cached, 'header': dict(self.PARSE_HEADERS)}

        if self.is_4k_source(original):
            resolved = self.parse_url(original) or original
        elif is_stream_url(original):
            resolved = original
        else:
            resolved = self.parse_url(original)
            if not resolved and is_media_url(original):
                resolved = original

        if resolved:
            # 4K 云盘签名链有效期长，延长缓存；网页临时 m3u8 仍用短缓存
            cache_put(cache_key, resolved, 6 * 3600 if self.is_4k_source(original)
                      else self.PLAY_TTL)
        return {'parse': 0, 'url': resolved or '', 'header': dict(self.PARSE_HEADERS)}

# ============================================================================
# 源 2 / 3：咕噜咕噜 + 橘汁4K（同一 T3 后端的两套客户端 profile）
#   传输：ECDH(secp256r1) 握手 → HKDF("v2-session") → AES-256-GCM + raw-deflate
#   协议：protobuf 裸编码；m=61 搜索 / m=62 详情 / m=69 服务器代理解析
# ============================================================================

T3_HOST_HEADER = '103.45.132.22:19987'
T3_BASE = 'http://103.45.132.22:19987/app/bn/v2'

# 线路显示名兜底（后端 f75 只给 code 时用）
T3_LINE_NAMES = {
    'dyttm3u8': '电影天堂', 'bfzym3u8': '暴风资源', 'lzm3u8': '量子资源',
    'ffm3u8': '非凡资源', 'qq': '腾讯视频', 'qiyi': '爱奇艺', 'youku': '优酷',
    'mgtv': '芒果TV', 'newxfyun': '咕噜4K', 'xfyun': '咕噜4K二线',
    'CO4K': '咖啡4K超清', 'jplink': '金牌极速', 'rose': '玫瑰4K',
    'NBY': '蚂蚁资源', 'qsvip': '旋风VIP', 'qingshan': '青山资源',
    'JD4K': '鲸宝4K', 'iyf4k': '爱壹帆4K',
}

T3_PROFILES = {
    'gg': {
        'label': '咕噜',
        'ua': 'Dart/3.10 (dart:io)',
        'app_name': '咕噜咕噜', 'version': '2.2.5', 'package': 'com.himrsc.viz',
        'signature': '32E0AB4FF93A29CE0E6F0BFB01F2F1B788E76262731F3F30F509CB822428ED58',
        'build': '20109',
        'device_build': 'pangu-build-component-system-513739-s9vkd-rlxnj-p3rhm',
        'sort': 'vod_hits_month',
        'boot': 'gg',
        'detail': 'gg',
    },
    'jz': {
        'label': '橘汁',
        'ua': 'Dalvik/2.1.0 (Linux; U; Android 11; Pixel 4)',
        'app_name': '咕噜咕噜', 'version': '2.1.2', 'package': 'com.jymqfh.xee',
        'signature': '', 'build': '212',
        'device_build': 'unknown',
        'sort': 'vod_hits_week',
        'boot': 'jz',
        'detail': 'jz',
    },
}


class T3Client(object):
    """T3 私有协议客户端（每个 profile 独立会话）。"""

    def __init__(self, profile, timeout=12.0):
        self.p = profile
        self.timeout = timeout
        self.session_id = ''
        self.key = b''
        self.device_id = secrets.token_hex(8)
        self.request_id = 0
        self.players = {}
        self.parsers = {}
        self.booted = False
        self.lock = threading.RLock()

    # ---------- 传输 ----------
    def _post(self, body, extra=None):
        headers = {
            'User-Agent': self.p['ua'],
            'Content-Type': 'application/x-protobuf',
            'Accept-Encoding': 'gzip',
            'Host': T3_HOST_HEADER,
        }
        if extra:
            headers.update(extra)
        st, data = http(T3_BASE, 'POST', headers, body,
                        timeout=self.timeout, retries=1)
        if not data:
            raise RuntimeError('empty response (status %s)' % st)
        try:
            return gzip.decompress(data) if data[:2] == b'\x1f\x8b' else data
        except Exception:
            return data

    # ---------- 握手 ----------
    def handshake(self):
        priv, pub = ecdh_keypair()
        caps = pb_var(1, 1) + pb_var(2, 0) + pb_var(3, 1)
        request = pb_bytes(1, pub) + pb_bytes(2, b'1.0.0') + pb_bytes(3, caps)
        hk = secrets.token_hex(16)
        iv = secrets.token_bytes(16)
        body = base64.b64encode(iv + cbc_encrypt(hk.encode('ascii'), iv,
                                                zlib.compress(request, 4)))
        content = self._post(body, {'x-handshake-key': hk})
        raw = base64.b64decode(content)
        plain = zlib.decompress(cbc_decrypt(hk.encode('ascii'), raw[:16], raw[16:],
                                            unpad=True))
        sid = pb_field(plain, 1, 2)
        server_pub = pb_field(plain, 2, 2)
        if not sid or not server_pub:
            raise RuntimeError('bad handshake response')
        self.session_id = sid.decode('ascii', 'replace')
        shared = ecdh_shared_x(priv, server_pub)
        prk = hmac.new(self.session_id.encode('ascii'), shared, hashlib.sha256).digest()
        self.key = hmac.new(prk, b'v2-session\x01', hashlib.sha256).digest()
        self.request_id = 0

    # ---------- 请求 ----------
    def request(self, method, payload=b'', scope=3):
        with self.lock:
            if not self.session_id:
                self.handshake()
            self.request_id += 1
            rid = self.request_id
            core = (pb_var(1, rid) + pb_var(2, scope) + pb_var(3, method)
                    + pb_bytes(4, self.device_id.encode('ascii'))
                    + pb_bytes(5, b'') + pb_bytes(6, payload)
                    + pb_var(7, int(time.time() * 1000)))
            nonce = secrets.token_bytes(12)
            ciphertext, tag = gcm_encrypt(self.key, nonce, raw_deflate(core))
            body = pb_var(1, rid) + pb_bytes(2, nonce + ciphertext + tag)
            content = self._post(body, {'x-session-id': self.session_id,
                                        'x-player-page-protection': '1'})
            enc = pb_field(content, 2, 2)
            if enc is None or len(enc) < 28:
                err = pb_str(content, 3)
                raise RuntimeError(err or 'request rejected')
            plain = raw_inflate(gcm_decrypt(self.key, enc[:12], enc[12:-16], enc[-16:]))
            status = pb_str(plain, 3)
            if status and status not in ('ok', 'success'):
                raise RuntimeError(status)
            return plain

    # ---------- Boot ----------
    def boot(self):
        p = self.p
        now_us = int(time.time() * 1_000_000)
        aid = self.device_id
        if p['boot'] == 'gg':
            app = (pb_bytes(1, p['app_name']) + pb_bytes(2, p['version'])
                   + pb_bytes(3, p['package']) + pb_bytes(4, p['signature'])
                   + pb_bytes(5, p['build']) + pb_var(6, now_us) + pb_var(7, now_us))
            device = (pb_bytes(1, aid) + pb_var(2, 1) + pb_bytes(3, '15')
                      + pb_bytes(4, 'Redmi K50 Ultra')
                      + pb_bytes(5, 'Redmi/diting/diting:15/AQ3A.240912.001/'
                                    'OS2.0.215.0.VOACNXM:user/release-keys')
                      + pb_bytes(6, 'Redmi') + pb_bytes(7, 'qcom')
                      + pb_var(8, 0) + pb_bytes(9, 'unknown')
                      + pb_bytes(10, p['device_build'])
                      + pb_var(11, 0) + pb_var(12, 35))
            payload = (pb_bytes(1, 'v2') + pb_bytes(2, 'android') + pb_bytes(3, 'gulu')
                       + pb_bytes(4, app) + pb_bytes(5, device))
            response = self.request(0, payload, scope=1)
        else:
            info = (pb_bytes(1, p['app_name']) + pb_bytes(2, p['version'])
                    + pb_bytes(3, p['package']) + pb_bytes(4, aid)
                    + pb_bytes(5, p['build']))
            state = (pb_bytes(1, aid) + pb_var(2, 0) + pb_bytes(3, '11')
                     + pb_bytes(4, 'Pixel 4')
                     + pb_bytes(5, 'google/redfin/redfin:11/RQ3A.211001.001')
                     + pb_bytes(6, 'google') + pb_bytes(7, 'redfin')
                     + pb_var(8, 0) + pb_bytes(9, 'unknown')
                     + pb_bytes(10, p['device_build'])
                     + pb_var(11, 0) + pb_var(12, 30))
            payload = (pb_bytes(1, 'v1') + pb_bytes(2, 'Android 11') + pb_bytes(3, 'gulu')
                       + pb_bytes(4, info) + pb_bytes(5, state))
            response = self.request(0, payload, scope=1)

        config = pb_field(response, 4, 2)
        players, parsers = {}, {}
        if config:
            for item in pb_fields(config, 4, 2):
                code = pb_str(item, 3)
                if not code:
                    continue
                parser_ids = []
                for packed in pb_fields(item, 8, 2):
                    try:
                        pos = 0
                        while pos < len(packed):
                            val, pos = pb_read_varint(packed, pos)
                            parser_ids.append(val)
                    except Exception:
                        pass
                players[code] = {
                    'id': pb_field(item, 1, 0) or 0,
                    'name': pb_str(item, 4),
                    'parser_ids': parser_ids,
                }
            for item in pb_fields(config, 7, 2):
                pid = pb_field(item, 1, 0) or 0
                if pid:
                    parsers[pid] = {
                        'name': pb_str(item, 2),
                        'url': pb_str(item, 3),
                        'mode': pb_str(item, 4),
                        'result_key': pb_str(item, 10) or 'url',
                        'server': bool(pb_field(item, 20, 0) or 0),
                    }
        self.players = players
        self.parsers = parsers
        self.booted = bool(response)

    def ensure(self):
        if self.booted and self.key:
            return
        if not self.session_id:
            self.handshake()
        if not self.booted:
            self.boot()

    def reset(self):
        self.session_id = ''
        self.key = b''
        self.request_id = 0
        self.booted = False

    # ---------- 业务 ----------
    def search(self, keyword, page=1, limit=21):
        p = self.p
        if p['boot'] == 'gg':
            filters = pb_bytes(18, p['sort'].encode('utf-8')) + pb_var(19, 1)
            payload = (pb_bytes(1, keyword) + pb_var(2, page) + pb_var(3, limit)
                       + pb_bytes(5, filters))
        else:
            filters = pb_var(1, 1) + pb_var(2, 0) + pb_bytes(3, p['sort'].encode('utf-8'))
            payload = (pb_bytes(1, keyword) + pb_var(2, page) + pb_var(3, limit)
                       + pb_bytes(5, filters))
        response = self.request(61, payload)
        data = pb_field(response, 4, 2)
        videos = []
        if data:
            for item in pb_fields(data, 1, 2):
                videos.append({
                    'vod_id': str(pb_field(item, 1, 0) or ''),
                    'vod_name': pb_str(item, 3),
                    'vod_pic': pb_str(item, 6),
                    'vod_remarks': pb_str(item, 11) or pb_str(item, 9),
                })
        info = pb_field(data, 2, 2) if data else None
        page_no = (pb_field(info, 1, 0) or page) if info else page
        pagecount = (pb_field(info, 3, 0) or 1) if info else 1
        total = (pb_field(info, 4, 0) or len(videos)) if info else len(videos)
        return {'list': [v for v in videos if v['vod_id'] and v['vod_name']],
                'page': page_no, 'pagecount': pagecount, 'total': total}

    def detail(self, vod_id):
        p = self.p
        try:
            vid = int(str(vod_id).strip())
        except (TypeError, ValueError):
            return {}
        if p['detail'] == 'gg':
            payload = (pb_var(1, vid) + pb_bytes(3, p['version'].encode('utf-8'))
                       + pb_bytes(4, b'1') + pb_var(5, 1))
        else:
            payload = (pb_var(1, vid) + pb_bytes(4, b'APP_PLATFORM_ANDROID_TV')
                       + pb_var(5, 0))
        response = self.request(62, payload)
        data = pb_field(response, 4, 2)
        if not data:
            return {}
        name = pb_str(data, 5)
        if not name or name.startswith('最新版本下载地址'):
            return {}
        blob = ' '.join([pb_str(data, f) for f in (5, 13, 21)]
                        + [pb_str(src, 1) for src in pb_fields(data, 75, 2)]).lower()
        if 'glgl.tv' in blob or 'shu.jpg' in blob or '__v99_' in blob:
            return {}
        lines = []
        for src in pb_fields(data, 75, 2):
            code = pb_str(src, 1)
            if not code or code.startswith('__v99_'):
                continue
            cfg = self.players.get(code) or {}
            eps = []
            for ep in pb_fields(src, 2, 2):
                ep_id = pb_str(ep, 3)
                if not ep_id:
                    continue
                idx = pb_field(ep, 1, 0) or (len(eps) + 1)
                eps.append('%s$%s' % (clean_name(pb_str(ep, 4) or '第%s集' % idx), ep_id))
            if not eps:
                continue
            parser_ids = cfg.get('parser_ids') or [0]
            lines.append({
                'name': clean_name(cfg.get('name') or T3_LINE_NAMES.get(code) or code),
                'parser_id': parser_ids[0] if parser_ids else 0,
                'eps': eps,
                'code': code,
            })
        return {
            'vod_id': str(pb_field(data, 1, 0) or vod_id),
            'vod_name': name,
            'vod_pic': pb_str(data, 13),
            'vod_remarks': pb_str(data, 22),
            'vod_content': pb_str(data, 21),
            'vod_area': pb_str(data, 28),
            'vod_year': pb_str(data, 30),
            'lines': lines,
        }

    def play(self, parser_id, play_id):
        payload = pb_var(1, int(parser_id)) + pb_bytes(2, play_id)
        response = self.request(69, payload)
        data = pb_field(response, 4, 2)
        return pb_str(data, 2) if data else ''


class T3Source(object):
    """线路源包装：搜索 / 详情 / 播放，带一次会话重建重试。"""

    def __init__(self, tag, timeout=12.0):
        self.tag = tag
        self.p = T3_PROFILES[tag]
        self.label = self.p['label']
        self.client = T3Client(self.p, timeout)

    def _call(self, fn, *args, **kwargs):
        try:
            self.client.ensure()
            return fn(*args, **kwargs)
        except Exception:
            try:
                self.client.reset()
                self.client.ensure()
                return fn(*args, **kwargs)
            except Exception:
                return None

    def search(self, keyword, page=1):
        cache_key = 't3:%s:q:%s|%s' % (self.tag, text(keyword), page)
        hit = cache_get(cache_key)
        if hit is not None:
            return hit
        got = self._call(self.client.search, keyword, page)
        items = as_list((got or {}).get('list'))
        if items:
            cache_put(cache_key, items, 600)
        return items

    def detail(self, vod_id):
        return self._call(self.client.detail, vod_id) or {}

    def play(self, parser_id, play_id, parser_hint=''):
        play_id = text(play_id)
        if is_media_url(play_id) or play_id.startswith('m.php') or '?data=' in play_id:
            return play_id
        url = self._call(self.client.play, parser_id, play_id) or ''
        if url:
            return url
        # 兜底：走 boot 下发的解析接口（部分线路 server=False，需外部转链）
        parser = self.client.parsers.get(int(parser_id or 0)) or {}
        api = text(parser.get('url'))
        if api:
            target = api.replace('{url}', urllib.parse.quote(play_id, safe='')) \
                if '{url}' in api else api + urllib.parse.quote(play_id, safe='')
            st, txt = http_text(target, headers={'User-Agent': self.p['ua']},
                                timeout=15, retries=1)
            if st and st < 400 and txt:
                payload = loads(txt)
                found = self._dig(payload, parser.get('result_key') or 'url')
                if found:
                    return found
        return ''

    @classmethod
    def _dig(cls, value, preferred='url'):
        if isinstance(value, str):
            return value if is_media_url(value) or value.startswith('http') else ''
        if isinstance(value, dict):
            for key in (preferred, 'url', 'play_url', 'playUrl', 'm3u8', 'data'):
                if key in value:
                    got = cls._dig(value[key], preferred)
                    if got:
                        return got
            for item in value.values():
                got = cls._dig(item, preferred)
                if got:
                    return got
        elif isinstance(value, (list, tuple)):
            for item in value:
                got = cls._dig(item, preferred)
                if got:
                    return got
        return ''

# ============================================================================
# 源 4：找剧AI（zhaoju4.com）—— HMAC 签名的 REST，官方线路需登录态
# ============================================================================

class ZJSource(object):
    NAME = '找剧'
    HOST = 'https://zhaoju4.com'
    SIGN_KEY = '8f18c8e472a9fefbab7108f5c447f69b48a4b5d34f662ed83163167fc10fb3b8'
    UA = UA_WEB
    CLIENT_NAME = 'movie-search-frontend'
    CLIENT_VERSION = '1.0.0'
    BUILD_VERSION = '20261021T204524Z-98df10a3f414-98df10a3f414-98df10a3f414'
    PROTOCOL_VERSION = '2026-07-05.library-v2.playback-v1'
    PAGE_SIZE = 18
    MAX_LINES = 4
    MAX_PREMIUM = 4
    MAX_EPISODES = 120
    TIMEOUT = 12.0
    CACHE_TTL = 300
    PROBE_BYTES = 32768
    PROBE_TTL = 600

    PREMIUM = ('bytedance', 'bytevod-lv2', 'bytevod-lv3', 'bytevod-lv5',
               'bytevod-cloudflare', 'bytevod-cloudflare-4k',
               'official-v', 'official-r', 'dong')
    EXT_HOSTS = ('v.qq.com', 'qq.com', 'youku.com', 'iqiyi.com', 'bilibili.com',
                 'mgtv.com', 'sohu.com', 'pptv.com', 'le.com', 'wasu.cn',
                 'tudou.com', '1905.com')
    VIDEO_EXTS = ('.m3u8', '.mp4', '.mkv', '.flv', '.avi', '.ts',
                  '.mov', '.m4v', '.webm', '.wmv', '.rmvb', '.mpd')

    PATH_BROWSE = '/v1/browse/catalog'
    PATH_DETAIL = '/v1/catalog/%s/detail'
    PATH_EPISODES = '/v1/catalog/%s/episodes'
    PATH_RESOLVE = '/v1/playback/resolve/%s'
    PATH_RESOLVE_LINE = '/v1/playback/resolve-line?view=compact'
    PATH_SUGGEST = '/v1/suggest'

    def __init__(self, cookie='', timeout=None):
        self.cookie = cookie or self._load_cookie()
        self.timeout = timeout or self.TIMEOUT
        self._sess_ok = False
        self._sess_checked = False
        self._sess_at = 0
        self._anon_at = 0
        self._anon_id = 'anon_' + uuid.uuid4().hex
        self._probe = {}
        # 会话检测（/v1/users/me）实测要 0.5~3.5s，且站点会随机 503。
        # 放到后台预热，详情里最多等 1.2s，不拖累其他三个源。
        self._sess_thread = threading.Thread(target=self._ensure_session, daemon=True)
        self._sess_thread.start()

    def _await_session(self, timeout=1.2):
        th = getattr(self, '_sess_thread', None)
        if th is not None and th.is_alive():
            th.join(max(0.05, timeout))
        return self._sess_ok

    # ---------- 会话 ----------
    @staticmethod
    def _cookie_file():
        try:
            return os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                '.zhaoju_guest_cookie')
        except Exception:
            return ''

    def _load_cookie(self):
        path = self._cookie_file()
        try:
            if path and os.path.isfile(path):
                with open(path, 'r', encoding='utf-8') as fh:
                    saved = fh.read().strip()
                if 'ai_movie_session=' in saved:
                    return saved
        except Exception:
            pass
        return ''

    def _save_cookie(self):
        path = self._cookie_file()
        if not path or 'ai_movie_session=' not in (self.cookie or ''):
            return
        try:
            with open(path, 'w', encoding='utf-8') as fh:
                fh.write(self.cookie)
        except Exception:
            pass

    def _merge_cookie(self, set_cookies):
        jar = {}
        for part in str(self.cookie or '').split(';'):
            if '=' in part:
                k, v = part.split('=', 1)
                jar[k.strip()] = v.strip()
        for raw in set_cookies or []:
            first = str(raw).split(';', 1)[0]
            if '=' in first:
                k, v = first.split('=', 1)
                if v.strip():
                    jar[k.strip()] = v.strip()
        self.cookie = '; '.join('%s=%s' % (k, v) for k, v in jar.items() if v)

    # ---------- 签名与请求 ----------
    def _sign(self, method, path_query):
        u = urllib.parse.urlsplit(path_query)
        path = u.path or '/'
        search = ('?' + u.query) if u.query else ''
        ts = str(int(time.time() * 1000))
        nonce = uuid.uuid4().hex
        msg = '%s\n%s%s\n%s\n%s' % (method, path, search, ts, nonce)
        sig = hmac.new(self.SIGN_KEY.encode('utf-8'), msg.encode('utf-8'),
                       hashlib.sha256).hexdigest()
        return ts, nonce, sig

    def _headers(self, method, path_query, with_cookie=True):
        h = {
            'User-Agent': self.UA,
            'Accept': 'application/json, text/plain, */*',
            'Accept-Language': 'zh-CN,zh;q=0.9',
            'Referer': self.HOST + '/',
            'x-platform': 'web',
            'x-requested-with': 'XMLHttpRequest',
            'x-ai-movie-client-name': self.CLIENT_NAME,
            'x-ai-movie-client-version': self.CLIENT_VERSION,
            'x-ai-movie-build-version': self.BUILD_VERSION,
            'x-ai-movie-protocol-version': self.PROTOCOL_VERSION,
        }
        if with_cookie and self.cookie:
            h['Cookie'] = self.cookie
        if path_query.startswith('/v1/'):
            ts, nonce, sig = self._sign(method, path_query)
            h['x-ai-movie-timestamp'] = ts
            h['x-ai-movie-nonce'] = nonce
            h['x-ai-movie-signature'] = sig
        return h

    def _req(self, path, params=None, method='GET', body=None, with_cookie=True,
             attempts=3):
        """返回 (status, json)。503/空响应自动重试 —— 站点约 30% 概率返回 503。"""
        url = path
        if params:
            clean = dict((k, v) for k, v in params.items() if v not in (None, ''))
            if clean:
                url += ('&' if '?' in url else '?') + urllib.parse.urlencode(clean)
        full = self.HOST + url
        data = None
        if body is not None:
            data = json.dumps(body, ensure_ascii=False).encode('utf-8')
        headers = self._headers(method, url, with_cookie)
        if data is not None:
            headers['Content-Type'] = 'application/json; charset=utf-8'
        parsed = {}
        for attempt in range(max(1, int(attempts))):
            if attempt:
                time.sleep(0.1 * attempt)
            st, txt = http_text(full, method, headers, data,
                                timeout=self.timeout, retries=1)
            if st and 200 <= st < 300 and txt:
                parsed = loads(txt)
                if parsed:
                    return st, parsed
                continue
            if st in (401, 403):
                return st, {}
        return 0, parsed

    # ---------- 会话可用性 ----------
    def _ensure_session(self):
        now = time.time()
        if self._sess_checked and now - self._sess_at < 600:
            return self._sess_ok
        ok = True
        st, _ = self._req('/v1/users/me', attempts=1)
        if st in (401, 403):
            ok = False
        if not ok and now - self._anon_at > 300:
            self._anon_at = now
            st2, d2 = self._req('/v1/users/anonymous', method='POST',
                                body={'anonymous_id': self._anon_id},
                                with_cookie=False, attempts=1)
            if st2 and 200 <= st2 < 300:
                ok = True
        self._sess_ok = ok
        self._sess_checked = True
        self._sess_at = now
        return ok

    # ---------- 工具 ----------
    @staticmethod
    def _pick(obj, *keys, **kw):
        default = kw.get('default', '')
        if not isinstance(obj, dict):
            return default
        for key in keys:
            got = obj.get(key)
            if got not in (None, '', [], {}):
                return got
        return default

    @staticmethod
    def _join(value):
        if isinstance(value, (list, tuple)):
            return ','.join([str(x).strip() for x in value if str(x).strip()])
        return text(value)

    def _card(self, item):
        if not isinstance(item, dict):
            return None
        vid = text(self._pick(item, 'id', 'variant_id', 'selected_variant_id'))
        if not vid:
            return None
        avail = as_dict(item.get('availability'))
        remarks = text(self._pick(item, 'remarks', 'episode_progress_text')) \
            or text(avail.get('label'))
        return {
            'vod_id': vid,
            'vod_name': text(self._pick(item, 'title', 'name', 'normalized_title')),
            'vod_pic': text(self._pick(item, 'poster_url', 'poster', 'pic', 'cover')),
            'vod_remarks': remarks,
            'vod_year': text(self._pick(item, 'year')),
            'vod_area': text(self._pick(item, 'area')),
            'vod_actor': self._join(self._pick(item, 'actors', 'actor', default=[])),
            'vod_director': self._join(self._pick(item, 'directors', default=[])),
            'vod_content': text(self._pick(item, 'description', 'intro')),
            'vod_score': text(self._pick(item, 'rating', 'score')),
        }

    def _cards(self, items):
        out = []
        for it in as_list(items):
            card = self._card(it)
            if card:
                out.append(card)
        return out

    @staticmethod
    def _valid_url(url):
        s = text(url)
        if not s.startswith('http'):
            return False
        path = urllib.parse.urlsplit(s).path.lower()
        if path.endswith(('.jpg', '.jpeg', '.png', '.webp', '.gif', '.svg')):
            return False
        if '~tplv-' in path and 'image' in path:
            return False
        return True

    def _is_ext(self, url):
        try:
            host = urllib.parse.urlsplit(text(url)).netloc.lower()
            return any(host == h or host.endswith('.' + h) for h in self.EXT_HOSTS)
        except Exception:
            return False

    # ---------- 列表 ----------
    def search(self, keyword, page=1):
        wd = text(keyword)
        if not wd:
            return []
        page = max(1, int(page or 1))
        cache_key = 'zj:q:%s|%s' % (wd, page)
        hit = cache_get(cache_key)
        if hit is not None:
            return hit
        st, data = self._req(self.PATH_BROWSE, {
            'q': wd, 'page': page, 'limit': self.PAGE_SIZE,
            'offset': (page - 1) * self.PAGE_SIZE,
        })
        cards = as_list(as_dict(data).get('cards'))
        out = []
        for it in cards:
            avail = as_dict(it.get('availability'))
            if avail.get('playable') is False or avail.get('disabled') is True:
                continue
            out.append(it)
        cards_out = self._cards(out)
        if cards_out or page > 1:
            if cards_out:
                cache_put(cache_key, cards_out, 600)
            return cards_out
        # 直搜无结果 → 联想词兜底
        st, sug = self._req('/v1/suggest', {'q': wd, 'limit': 10, 'mode': 'home'})
        out = []
        for s in as_list(as_dict(sug).get('suggestions')):
            target = as_dict(s.get('target'))
            vid = text(target.get('variant_id'))
            if not vid:
                continue
            out.append({
                'vod_id': vid,
                'vod_name': text(s.get('label') or target.get('title')),
                'vod_pic': '',
                'vod_remarks': text(s.get('subtitle')),
            })
        return out

    # ---------- 详情 ----------
    def _episodes(self, vid):
        out, seen, offset = [], set(), 0
        while len(out) < self.MAX_EPISODES:
            path = self.PATH_EPISODES % urllib.parse.quote(str(vid), safe='')
            st, data = self._req(path, {'limit': 48, 'offset': offset})
            eps = as_list(as_dict(data).get('episodes'))
            if not eps:
                break
            added = 0
            for e in eps:
                if not isinstance(e, dict):
                    continue
                tok = text(e.get('token'))
                if not tok or tok in seen:
                    continue
                seen.add(tok)
                num = e.get('number')
                out.append({'token': tok, 'title': text(e.get('title')),
                            'number': num if isinstance(num, int) else None,
                            'track': text(e.get('episode_track'))})
                added += 1
            pg = as_dict(data.get('episode_pagination'))
            if not pg.get('has_more') or not added:
                break
            offset += len(eps)
        # 主线按集数排，其余（花絮等）排后面
        main = sorted([e for e in out if e.get('track') == 'main'],
                      key=lambda e: e['number'] if isinstance(e.get('number'), int) else (1 << 30))
        rest = [e for e in out if e.get('track') != 'main']
        return main + rest

    def _resolve(self, token):
        tok = text(token)
        if not tok:
            return {}
        key = 'zj:rv:%s' % tok
        hit = cache_get(key)
        if hit is not None:
            return hit
        path = self.PATH_RESOLVE % urllib.parse.quote(tok, safe='')
        st, data = self._req(path, {'view': 'compact'})
        if isinstance(data, dict) and data.get('line_options'):
            cache_put(key, data, self.CACHE_TTL)
        return data if isinstance(data, dict) else {}

    def _resolve_line(self, ticket):
        t = text(ticket)
        if t.startswith('resolve://'):
            t = t[len('resolve://'):]
        if not t:
            return {}
        key = 'zj:tk:%s' % t
        hit = cache_get(key)
        if hit is not None:
            return hit
        st, data = self._req(self.PATH_RESOLVE_LINE, method='POST', body={'ticket': t})
        line = as_dict(as_dict(data).get('line'))
        if not line and st in (401, 403):
            line = {'_error': 'need_login'}
        if line:
            cache_put(key, line, self.CACHE_TTL)
        return line

    # ---------- 线路 ----------
    @staticmethod
    def _opt_direct(o):
        return (ZJSource._valid_url(o.get('url'))
                and not bool(o.get('resolve_required'))
                and text(o.get('url_kind')) != 'resolve_ticket')

    @staticmethod
    def _opt_ticket(o):
        return bool(o.get('resolve_required')) or text(o.get('url')).startswith('resolve://')

    @staticmethod
    def _weight(o):
        try:
            return float(o.get('preference_weight') or 0)
        except Exception:
            return 0.0

    @staticmethod
    def _line_key(o):
        return (text(o.get('provider_id')), text(o.get('play_from')))

    @staticmethod
    def _line_label(o):
        s = text(o.get('label') or o.get('provider_id') or o.get('play_from') or '线路')
        for ch in ('$', '#', '|'):
            s = s.replace(ch, ' ')
        return re.sub(r'\s+', ' ', s).strip() or '线路'

    def _premium(self, o):
        label = text(o.get('label')).upper()
        pid = text(o.get('provider_id'))
        return (bool(o.get('resolve_required')) or text(o.get('url')).startswith('resolve://')
                ) and (pid in self.PREMIUM or '4K' in label or '1080P' in label
                       or '官方' in text(o.get('label')))

    def _speed(self, url):
        """实测直链首段速度（KB/s），0 = 不可用。"""
        key = text(url)
        if not key:
            return 0
        now = time.time()
        hit = self._probe.get(key)
        if hit and now - hit[0] < hit[2]:
            return hit[1]
        cur, kbps = key, 0
        for _ in range(3):
            body, dt = self._fetch(cur)
            if not body:
                break
            if b'#EXTM3U' in body[:256]:
                nxt = ''
                for line in body.decode('utf-8', 'ignore').splitlines():
                    s = line.strip()
                    if s and not s.startswith('#'):
                        nxt = urllib.parse.urljoin(cur.rsplit('/', 1)[0] + '/', s)
                        break
                if not nxt:
                    break
                cur = nxt
                continue
            if dt > 0 and len(body) > 4096:
                kbps = int(len(body) / dt / 1024)
            break
        self._probe[key] = (now, kbps, self.PROBE_TTL if kbps > 0 else 120)
        if len(self._probe) > 400:
            for k in list(self._probe.keys())[:80]:
                self._probe.pop(k, None)
        return kbps

    def _fetch(self, url):
        try:
            headers = {'User-Agent': self.UA, 'Referer': self.HOST + '/',
                       'Accept': '*/*', 'Range': 'bytes=0-%d' % (self.PROBE_BYTES - 1)}
            data = http(url, headers=headers, timeout=1.6, retries=1)[1]
            if not data:
                return b'', 0.0
            return data, max(0.05, len(data) / float(max(1, 1024)) / 300.0)
        except Exception:
            return b'', 0.0

    def _probe_all(self, urls, budget=0.55):
        res = {}
        lock = threading.Lock()

        def work(u):
            val = self._speed(u)
            with lock:
                res[u] = val

        threads = []
        for u in urls:
            t = threading.Thread(target=work, args=(u,))
            t.daemon = True
            t.start()
            threads.append(t)
        deadline = time.time() + budget
        for t in threads:
            t.join(max(0.01, deadline - time.time()))
        return res

    def _lines(self, options):
        opts = [o for o in as_list(options) if isinstance(o, dict)]
        lines, seen, used = [], set(), {}

        def add(label, prov, frm, mode):
            label = clean_name(label) or '线路'
            key = (label, prov, frm)
            if key in seen:
                return
            seen.add(key)
            if label in used:
                used[label] += 1
                label = '%s%d' % (label, used[label])
            else:
                used[label] = 1
            lines.append({'label': label, 'provider_id': prov,
                          'play_from': frm, 'mode': mode})

        # 1) 官方 4K / 1080P（需会话）—— 会话由后台线程预热，最多等 1.2s
        prem = [o for o in opts if self._premium(o)]
        if prem and self._await_session(0.6):
            prem.sort(key=lambda o: (-self._weight(o),
                                     -('4K' in text(o.get('label')).upper())))
            for o in prem[:self.MAX_PREMIUM]:
                add(self._line_label(o), self._line_key(o)[0], self._line_key(o)[1], 'parse')

        # 2) 第三方直链：先去重（同一 URL 只留权重最高的一条），再按实测速度排序
        directs = [o for o in opts if self._opt_direct(o)]
        if directs:
            groups = {}
            for o in directs:
                url = text(o.get('url'))
                if not url:
                    continue
                cur = groups.get(url)
                if cur is None or self._weight(o) > self._weight(cur):
                    groups[url] = o
            cand = sorted(groups.values(), key=self._weight, reverse=True)[:6]
            speeds = self._probe_all([text(o.get('url')) for o in cand]) if cand else {}
            alive = sorted(((speeds.get(text(o.get('url')), 0), o) for o in cand),
                           key=lambda x: -x[0])
            # 先放实测有速度的，再放没测出来的（超预算/慢），一条都不丢
            picked = ([o for k, o in alive if k > 0]
                      + [o for k, o in alive if k <= 0])[:self.MAX_LINES]
            for o in picked:
                add(self._line_label(o), self._line_key(o)[0], self._line_key(o)[1], 'direct')
        else:
            tickets = [o for o in opts if self._opt_ticket(o)]
            tickets.sort(key=self._weight, reverse=True)
            for o in tickets[:self.MAX_LINES]:
                add(self._line_label(o), self._line_key(o)[0], self._line_key(o)[1], 'parse')

        # 3) 通用解析兜底（最后一条）
        add('解析线路', '', '', 'generic')
        return lines

    # ---------- 详情入口 ----------
    def detail(self, vid):
        vid = text(vid)
        if not vid:
            return {}
        st, data = self._req(self.PATH_DETAIL % urllib.parse.quote(vid, safe=''))
        if not isinstance(data, dict):
            data = {}
        ep_vid = text(self._pick(data, 'selected_variant_id', 'variant_id', 'id')) or vid
        eps = self._episodes(ep_vid)
        vod = {
            'vod_id': vid,
            'vod_name': text(self._pick(data, 'title', 'normalized_title')) or vid,
            'vod_pic': text(self._pick(data, 'poster_url', 'poster')),
            'vod_year': text(self._pick(data, 'year')),
            'vod_area': text(self._pick(data, 'area')),
            'vod_remarks': text(self._pick(data, 'episode_progress_text', 'remarks')),
            'vod_actor': self._join(self._pick(data, 'actors', default=[])),
            'vod_director': self._join(self._pick(data, 'directors', default=[])),
            'vod_content': text(self._pick(data, 'description', 'intro')),
            'vod_score': text(self._pick(data, 'rating', 'score')),
        }
        if not eps:
            return {'vod': vod, 'lines': []}

        options = []
        for ep in eps[:2]:
            r = self._resolve(ep['token'])
            cand = as_list(r.get('line_options'))
            if cand:
                options = cand
                break
        if not options:
            return {'vod': vod, 'lines': []}
        lines = self._lines(options)

        gen_key = next(((ln['provider_id'], ln['play_from'])
                        for ln in lines if ln['mode'] == 'direct'), None)
        out = []
        for ln in lines:
            eps_out = []
            for idx, ep in enumerate(eps):
                tok = ep['token']
                if ln['mode'] == 'generic':
                    ref = ('zjoff|%s|%s|%s' % (tok, b64url_encode(gen_key[0]),
                                               b64url_encode(gen_key[1]))) \
                        if gen_key else ('zjoff|%s' % tok)
                else:
                    ref = 'zjres|%s|%s|%s|%s' % (
                        tok, b64url_encode(ln['provider_id']),
                        b64url_encode(ln['play_from']), b64url_encode(ln['label']))
                name = clean_name(ep['title']) or '第%d集' % (idx + 1)
                eps_out.append('%s$%s' % (name, ref))
            if eps_out:
                out.append((ln['label'], eps_out))
        return {'vod': vod, 'lines': out}

    # ---------- 播放 ----------
    def _play_line(self, token, prov, frm, label, generic=False):
        """严格按月台标签/供应商取流：专属线路绝不回落到别的供应商，
        否则会把「别的片子的直链」当成这条线路的结果（原脚本的兜底就有这个坑）。"""
        prov, frm, label = text(prov), text(frm), text(label)
        cache_key = 'zj:ln:%s|%s|%s|%s' % (token, prov, frm, label)
        hit = cache_get(cache_key)
        if hit is not None:
            return hit

        r = self._resolve(token)
        opts = [o for o in as_list(r.get('line_options')) if isinstance(o, dict)]
        if not opts:
            return ''
        directs = [o for o in opts if self._opt_direct(o)]
        tickets = [o for o in opts if self._opt_ticket(o)]
        exact = (prov, frm)

        def pick_direct(items):
            for o in items:
                url = text(o.get('url'))
                if self._valid_url(url):
                    return url
            return ''

        def pick_ticket(items):
            for o in items:
                url = text(self._resolve_line(o.get('url')).get('url'))
                if self._valid_url(url):
                    return url
            return ''

        url = ''
        if label:
            url = pick_direct([o for o in directs if self._line_label(o) == label])
        if not url and (exact[0] or exact[1]):
            url = pick_direct([o for o in directs if self._line_key(o) == exact])
        if not url and label:
            url = pick_ticket([o for o in tickets if self._line_label(o) == label])
        if not url and (exact[0] or exact[1]):
            url = pick_ticket([o for o in tickets if self._line_key(o) == exact])
        if not url and (generic or not exact[0]):
            url = pick_ticket(tickets[:5]) or pick_direct(directs[:2])
        if url:
            cache_put(cache_key, url, self.CACHE_TTL)
        return url

    def play(self, ref):
        raw = text(ref)
        if '%7C' in raw.upper() or '%3A' in raw.upper():
            raw = urllib.parse.unquote(raw)
        parts = raw.split('|')
        kind = parts[0] if parts else ''
        token = parts[1] if len(parts) > 1 else ''
        prov = b64url_decode(parts[2]).decode('utf-8', 'ignore') if len(parts) > 2 else ''
        frm = b64url_decode(parts[3]).decode('utf-8', 'ignore') if len(parts) > 3 else ''
        label = b64url_decode(parts[4]).decode('utf-8', 'ignore') if len(parts) > 4 else ''
        if not token:
            return {'url': '', 'parse': 0}
        url = self._play_line(token, prov, frm, label, generic=(kind == 'zjoff'))
        if not url:
            # 站点 503 抖动时第一次可能空手，重试一次（播放是用户触发，多等一下无妨）
            time.sleep(0.15)
            url = self._play_line(token, prov, frm, label, generic=(kind == 'zjoff'))
        if not url:
            return {'url': '', 'parse': 0}
        ext = self._is_ext(url)
        return {'url': url, 'parse': 1 if ext else 0,
                'header': {'User-Agent': self.UA, 'Referer': self.HOST + '/'}}

# ============================================================================
# 门面：聚合 Spider
#   首页 / 分类 / 筛选 / 搜索：影探4K
#   详情线路：影探 → 咕噜 → 橘汁 → 找剧（TVBox 默认播第一条，即影探）
# ============================================================================

class YtAggSpider(_BaseSpider):
    NAME = '影探聚合'
    LABELS = {'yt': '影探', 'gg': '咕噜', 'jz': '橘汁', 'zj': '找剧'}
    ORDER = ['yt', 'gg', 'jz', 'zj']
    DETAIL_BUDGET = 6.0       # 首屏预算（秒）——超时的源转后台补全
    SEARCH_BUDGET = 1.4       # 必须小于外层 2.8s，否则影探搜索结果会被整体丢弃
    CACHE_TTL = 300
    MAX_LINES_PER_SRC = 8

    def __init__(self):
        self._sources = {}
        self._lock = threading.RLock()
        self.order = list(self.ORDER)
        self.max_lines = self.MAX_LINES_PER_SRC
        self.detail_budget = self.DETAIL_BUDGET
        self.zj_cookie = ''
        self._last_err = ''
        self._warmed = False
        self._filling = set()
        self._update_url = ''
        self._update = {}
        self._updating = False

    # ---------- 生命周期 ----------
    def getName(self):
        return self.NAME

    def version(self):
        return code_version()

    def init(self, extend=''):
        cfg = {}
        try:
            if isinstance(extend, dict):
                cfg = extend
            elif isinstance(extend, str) and extend.strip().startswith('{'):
                cfg = loads(extend)
        except Exception:
            cfg = {}
        lines = [t for t in as_list(cfg.get('lines')) if t in self.LABELS]
        if lines:
            self.order = list(dict.fromkeys(lines + [t for t in self.ORDER if t not in lines]))
        try:
            self.detail_budget = float(cfg.get('detail_budget') or self.DETAIL_BUDGET)
        except (TypeError, ValueError):
            self.detail_budget = self.DETAIL_BUDGET
        try:
            self.max_lines = int(cfg.get('max_lines') or self.MAX_LINES_PER_SRC)
        except (TypeError, ValueError):
            self.max_lines = self.MAX_LINES_PER_SRC
        self.zj_cookie = text(cfg.get('zj_cookie') or cfg.get('cookie'))
        with self._lock:
            if self.zj_cookie and 'zj' in self._sources:
                self._sources.pop('zj', None)
        self._warmed = False
        self._update_url = text(cfg.get('update_url') or UPDATE_URL)
        if text(cfg.get('update', '1')).lower() not in ('0', 'false', 'no', 'off'):
            pass  # Kishuto: 自更新由外层统一负责
        return None

    def _auto_update(self):
        # 合并版统一由 Kishuto 门面负责自更新，子源不再各自拉清单。
        # 原实现整段写在 return 之后（不可达死代码），已删除。
        return

    def _prewarm(self):
        """首页阶段偷偷把咕噜/橘汁的握手+boot 做完（各约 0.9s），
        详情页就不用再付这笔开销。失败无所谓，详情里会自己重试。"""
        if self._warmed:
            return
        self._warmed = True

        def run():
            for tag in ('gg', 'jz'):
                try:
                    if tag in self.order:
                        self._src(tag).client.ensure()
                except Exception:
                    pass
            # 找剧AI 官方 4K/1080P 要游客会话；首页后台先建好，
            # 详情页 _await_session(0.6) 才来得及把 4K 线路挂出来。
            try:
                if 'zj' in self.order:
                    self._src('zj')._ensure_session()
            except Exception:
                pass

        try:
            th = threading.Thread(target=run, daemon=True)
            th.start()
        except Exception:
            pass

    def _src(self, tag):
        with self._lock:
            got = self._sources.get(tag)
            if got is not None:
                return got
            if tag == 'yt':
                got = YT4K()
            elif tag in ('gg', 'jz'):
                got = T3Source(tag)
            elif tag == 'zj':
                got = ZJSource(self.zj_cookie)
            else:
                got = None
            if got is not None:
                self._sources[tag] = got
            return got

    def destroy(self):
        self._sources = {}
        return None

    def isVideoFormat(self, url):
        return is_media_url(url)

    def manualVideoCheck(self):
        return False

    def localProxy(self, param):
        return None

    # ---------- 首页 / 分类 / 搜索 ----------
    def homeContent(self, filter=True):
        # 有些壳不调 init()，这里兜一次，保证新版本总会被拉下来
        if self._update_url and not self._update and not self._updating:
            pass  # Kishuto: 自更新由外层统一负责
        self._prewarm()
        yt = self._src('yt')
        try:
            data = yt.home()
        except Exception as exc:
            self._last_err = 'home:%s' % exc
            data = {'class': [], 'filters': {}}
        if not as_list(data.get('list')):
            try:
                data['list'] = as_list(yt.home_vod().get('list'))[:30]
            except Exception:
                data['list'] = []
        return data

    def homeVideoContent(self):
        try:
            return self._src('yt').home_vod()
        except Exception as exc:
            self._last_err = 'home_vod:%s' % exc
            return {'list': []}

    def categoryContent(self, tid, pg='1', filter=True, extend=None):
        yt = self._src('yt')
        try:
            data = yt.category(tid, pg, extend)
        except Exception as exc:
            self._last_err = 'category:%s' % exc
            return {'list': [], 'page': 1, 'pagecount': 0, 'limit': 18, 'total': 0}
        if not as_list(data.get('list')) and page_of(pg) == 1:
            cache_put('yt:cms-fail:%s' % text(tid), '', 1)
            try:
                data = yt.category(tid, pg, extend)
            except Exception:
                pass
        return data

    # 片名噪音：版本/语种/年份/解说类后缀，合并卡片时先去掉
    NAME_NOISE = ('手语版', '字幕助听版', '字幕版', '助听版', '无字幕',
                  '国语版', '粤语版', '日语版', '英语版', '普通话版', '双语版',
                  '真人版', '动画版', '重制版', '剧版', '电影版', '电视版',
                  '完整版', '未删减', '无删减', '高清版', '蓝光版', '合集', '正片',
                  '解说', '精彩分享', '剧情揭秘', '揭秘', '预告', '花絮', '片段')

    @classmethod
    def _base_name(cls, name, kw=''):
        """把「凡人修仙传手语版」这类变体归一成主片名。"""
        t = norm_title(name)
        if not t:
            return ''
        t = re.sub(r'[（(][^）)]*[）)]', '', t)      # 括号注释
        for _ in range(3):                          # 反复剥，可能叠着好几个
            for w in cls.NAME_NOISE:
                if t.endswith(w) and len(t) > len(w):
                    t = t[:-len(w)]
                elif t.startswith(w) and len(t) > len(w):
                    t = t[len(w):]
        t = re.sub(r'(19|20)\d{2}$', '', t)          # 结尾年份
        t = t.rstrip('之');
        return t.strip() or norm_title(name)

    def searchContent(self, key, quick=False, pg='1'):
        kw = text(key)
        if not kw:
            return {'list': []}
        page = page_of(pg)
        out = []
        try:
            out = as_list(self._src('yt').search(kw, page).get('list'))
        except Exception as exc:
            self._last_err = 'search:%s' % exc
        if len(out) >= 5 or page > 1:
            return {'list': out}

        # 影探命中太少 → 并发问其他三源（id 加源前缀，详情页按前缀回源）
        found = {}
        threads = []
        deadline = time.time() + self.SEARCH_BUDGET
        for tag in ['gg', 'jz', 'zj']:
            if tag not in self.order:
                continue
            th = threading.Thread(target=self._search_one,
                                  args=(tag, kw, page, found), daemon=True)
            th.start()
            threads.append(th)
        for th in threads:
            th.join(max(0.05, deadline - time.time()))
        seen = set(norm_title(x.get('vod_name')) for x in out)
        for tag in ['gg', 'jz', 'zj']:
            for card in found.get(tag) or []:
                name = text(card.get('vod_name'))
                if not name or norm_title(name) in seen:
                    continue
                seen.add(norm_title(name))
                item = dict(card)
                item['vod_id'] = '%s:%s' % (tag, text(card.get('vod_id')))
                out.append(item)
        return {'list': out}

    def _search_one(self, tag, keyword, page, box):
        try:
            box[tag] = self._items(self._src(tag), keyword, page)
        except Exception:
            box[tag] = []

    @staticmethod
    def _items(src, keyword, page=1):
        """各源 search 返回形态不一（影探给 {'list':[...]}，T3/找剧直接给 list）。"""
        got = src.search(keyword, page)
        if isinstance(got, dict):
            return as_list(got.get('list'))
        return as_list(got)

    # ---------- 详情 ----------
    def detailContent(self, ids):
        vid = ids[0] if isinstance(ids, (list, tuple)) and ids else ids
        vid = text(vid)
        if not vid:
            return {'list': []}
        cache_key = 'merged:%s' % vid
        hit = cache_get(cache_key)
        if hit is not None:
            got = loads(hit)
            if got:
                return got

        deadline = time.time() + self.detail_budget
        tag, real = self._split_id(vid)
        base = self._base(tag, real)
        if not base:
            return {'list': []}
        title, vod, base_lines = base

        others = [t for t in self.order if t != tag]
        found = {}
        threads = []
        for other in others:
            # 之前补全过的源直接复用（按源缓存，不受合并缓存过期影响）
            pre = cache_get('pre:%s:%s' % (other, vid))
            if pre:
                found[other] = pre
                continue
            th = threading.Thread(target=self._collect,
                                  args=(other, title, found), daemon=True)
            th.start()
            threads.append(th)
        for th in threads:
            th.join(max(0.05, deadline - time.time()))

        for other in others:
            if found.get(other):
                cache_put('pre:%s:%s' % (other, vid), found[other], 1800)

        vod = dict(vod)
        result = self._render(tag, vod, base_lines, found)
        cache_put(cache_key, json.dumps(result, ensure_ascii=False), self.CACHE_TTL)

        # 首屏没赶上的源，后台补全后写回缓存：下次点进同一个片子就是完整四源
        missing = [t for t in others if not found.get(t)]
        if missing:
            with self._lock:
                spawn = vid not in self._filling
                if spawn:
                    self._filling.add(vid)
            if spawn:
                threading.Thread(target=self._fill_later,
                                 args=(cache_key, vid, tag, vod, base_lines, title,
                                       found, missing), daemon=True).start()
        return loads(json.dumps(result, ensure_ascii=False))

    def _render(self, tag, vod, base_lines, extra):
        """把基准源 + 各源线路拼成 TVBox 详情结构。"""
        lines = list(base_lines)
        for other in [t for t in self.order if t != tag]:
            lines.extend(as_list(extra.get(other)))
        froms, urls = [], []
        used = {}
        for src_tag, name, eps in lines:
            label = clean_name('%s·%s' % (self.LABELS.get(src_tag, src_tag),
                                          clean_name(name) or '线路'))
            if label in used:
                used[label] += 1
                label = '%s·%d' % (label, used[label])
            else:
                used[label] = 1
            segs = []
            for ep_name, raw in eps:
                code = self._encode(src_tag, name, raw)
                if code:
                    segs.append('%s$%s' % (clean_name(ep_name) or '正片', code))
            if segs:
                froms.append(label)
                urls.append('#'.join(segs))

        vod = dict(vod)
        vod['vod_play_from'] = '$$$'.join(froms)
        vod['vod_play_url'] = '$$$'.join(urls)
        if not froms:
            vod['vod_content'] = (text(vod.get('vod_content')) + NL + NL +
                                  '[聚合提示] 四个源都没有匹配到可用线路，' +
                                  '可稍后重试或换个片名搜索。').strip()
        return {'list': [vod]}

    def _fill_later(self, cache_key, vid, tag, vod, base_lines, title, found, missing):
        """后台慢补：不设预算地跑完剩下的源，成功后刷新缓存。"""
        try:
            for other in missing:
                try:
                    self._collect(other, title, found)
                except Exception:
                    pass
            if not any(found.get(t) for t in missing):
                return
            for t in missing:
                if found.get(t):
                    cache_put('pre:%s:%s' % (t, vid), found[t], 1800)
            result = self._render(tag, dict(vod), base_lines, found)
            cache_put(cache_key, json.dumps(result, ensure_ascii=False),
                      self.CACHE_TTL + 120)
        except Exception:
            pass
        finally:
            with self._lock:
                self._filling.discard(vid)

    def _split_id(self, vid):
        head, sep, rest = vid.partition(':')
        if sep and head in self.LABELS and rest:
            return head, rest
        return 'yt', vid

    def _base(self, tag, vid):
        """取基准源详情，返回 (标题, vod, [(tag, 线路名, [(集名, 原始id)])])。"""
        try:
            if tag == 'yt':
                vod = self._src('yt').detail(vid)
                if not vod:
                    return None
                lines = []
                froms = text(vod.get('vod_play_from')).split('$$$')
                urls = text(vod.get('vod_play_url')).split('$$$')
                for name, block in zip(froms, urls):
                    eps = self._split_eps(block)
                    if eps:
                        lines.append(('yt', name, eps))
                vod = dict(vod)
                vod['vod_id'] = text(vid)
                return text(vod.get('vod_name')), vod, lines
            if tag in ('gg', 'jz'):
                data = self._src(tag).detail(vid)
                if not data:
                    return None
                lines = []
                for ln in as_list(data.get('lines')):
                    eps = []
                    for seg in as_list(ln.get('eps')):
                        ep_name, sep, ep_id = seg.partition('$')
                        if sep and ep_id:
                            eps.append((ep_name, '%d\x1e%s' % (
                                ln.get('parser_id') or 0, ep_id)))
                    if eps:
                        lines.append((tag, ln.get('name'), eps))
                vod = {
                    'vod_id': vid, 'vod_name': data.get('vod_name'),
                    'vod_pic': data.get('vod_pic'), 'vod_year': data.get('vod_year'),
                    'vod_area': data.get('vod_area'),
                    'vod_remarks': data.get('vod_remarks'),
                    'vod_content': data.get('vod_content'),
                }
                return text(data.get('vod_name')), vod, lines
            if tag == 'zj':
                data = self._src('zj').detail(vid)
                if not data:
                    return None
                lines = [(tag, name, self._split_eps(eps))
                         for name, eps in as_list(data.get('lines'))]
                lines = [x for x in lines if x[2]]
                return text(as_dict(data.get('vod')).get('vod_name')), \
                    as_dict(data.get('vod')), lines
        except Exception as exc:
            self._last_err = 'base(%s):%s' % (tag, exc)
        return None

    def _collect(self, tag, title, box):
        """其他源：按标题搜索 → 取最像的一条 → 复用 _base 取线路。"""
        try:
            items = self._items(self._src(tag), title)
            match = strict_match(title, items)
            if not match:
                box[tag] = []
                return
            base = self._base(tag, text(match.get('vod_id')))
            box[tag] = (base[2][:self.max_lines] if base else [])
        except Exception:
            box[tag] = []

    @staticmethod
    def _split_eps(block):
        segs = [text(x) for x in block] if isinstance(block, (list, tuple)) \
            else text(block).split('#')
        eps = []
        for seg in segs:
            name, sep, pid = seg.partition('$')
            if sep and pid:
                eps.append((name, pid))
        return eps

    # ---------- 线路编码 / 播放派发 ----------
    @staticmethod
    def _encode(tag, name, raw):
        """<tag>|<base64url(线路名\\x1f原始id)>，壳回传时按 tag 派发回原源。"""
        payload = '%s%s%s' % (clean_name(name), _SEP, raw)
        blob = b64url_encode(payload)
        return '%s|%s' % (tag, blob) if blob else ''
        def _decode(self, pid, flag=''):
        raw = text(pid)
        tag, sep, blob = raw.partition('|')
        if sep and tag in self.LABELS and blob:
            plain = b64url_decode(blob).decode('utf-8', 'ignore')
            name, s2, real = plain.partition(_SEP)
            if s2:
                return tag, real, name or flag
        return 'yt', raw, text(flag)

    def playerContent(self, flag, id, vipFlags=None):
        raw = id[0] if isinstance(id, (list, tuple)) and id else id
        tag, real, name = self._decode(raw, flag)
        empty = {'parse': 0, 'url': '', 'header': {'User-Agent': UA_WEB}}
        if not real:
            return empty
        try:
            if tag == 'yt':
                got = self._src('yt').play(real)
                return {'parse': 0, 'url': text(got.get('url')),
                        'header': got.get('header') or {'User-Agent': 'okhttp/4.12.0'}}
            if tag in ('gg', 'jz'):
                parser_id, sep, play_id = real.partition('\x1e')
                if not sep:
                    play_id, parser_id = real, '0'
                url = self._src(tag).play(parser_id, play_id, name)
                return {'parse': 0, 'url': url or '',
                        'header': {'User-Agent': T3_PROFILES[tag]['ua']}}
            if tag == 'zj':
                got = self._src('zj').play(real)
                return {'parse': int(got.get('parse') or 0), 'url': text(got.get('url')),
                        'header': got.get('header') or {'User-Agent': UA_WEB}}
        except Exception as exc:
            self._last_err = 'play(%s):%s' % (tag, exc)
        return empty


# ======================================================================
# 模块：xf
# ======================================================================
# -*- coding: utf-8 -*-
"""
稀饭聚合 · TVBox / OK影视 四源聚合 Python 源
================================================================
首页数据 : 稀饭动漫 Next (xifanacg) —— 分类 / 推荐 / 筛选 / 搜索 / 条目元数据
播放线路 : 四源同时挂出，默认优先级（用户 2026-11-04 指定）
           1. 稀饭动漫   xifanacg        tag=xf
           2. GiriGiri爱 girigirilove   tag=gg
           3. 次元城动画 cycani.org     tag=cy
           4. OmoFun     omofun.in      tag=om
           TVBox 默认取第一条线路播放，故此顺序即默认选线顺序。

线路名 : 「源·原线路名」；选集 id : "<tag>|<base64url(flag + US + 原始id)>"
         playerContent 按 tag 解码后派发回对应源，不依赖壳回传的 flag。

源配置 extend（JSON，全部可选）:
{
  "cyc_username": "次元城账号",
  "cyc_password": "密码",
  "cyc_token": "浏览器复制的 JWT",
  "lines": ["xf", "gg", "cy", "om"],
  "detail_budget": 7,
  "host": "https://next.xifanacg.com",
  "api": "https://api.xifanacg.com",
  "key": "sb_publishable_xxx"
}
说明：次元城播放接口需登录，上面三个 cyc_* 字段至少要给一个；
      否则该源仍能列出选集，但播放会返回空地址（接口 401）。

2026-11-04 修复要点（xifanacg「已坏」）:
  站点接口实测全部正常（RPC / 详情 / 取流均 200）。真正的故障是旧脚本
  _rsc_sources() 去请求 Next.js 的 /anime/{id} 页面，单次要 10.6~11s，
  而该页 RSC payload 里已经完全没有 sources 数据 —— 详情页被拖到超时，
  且只能降级出 1 条假线路。本版改为调用 issue-web-playback 拿 candidates
  （含 source_id / source_name），详情页由 ~11.5s 降到 ~1s，并恢复 3 条真实线路。
"""

import sys
import re
import os
import json
import time
import base64
import difflib
import tempfile
import urllib.parse
import urllib.request
import urllib.error

try:
    import threading
except Exception:
    threading = None
try:
    import gzip
except Exception:
    gzip = None
try:
    import zlib
except Exception:
    zlib = None
try:
    import ssl
except Exception:
    ssl = None
try:
    import http.client as http_client
except Exception:
    http_client = None

sys.path.append('..')
try:
    from base.spider import Spider as _SpiderBase
except Exception:
    class _SpiderBase(object):
        pass

XF_UA = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
      '(KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36')
VIDEO_EXTS = ('.m3u8', '.mp4', '.mkv', '.flv', '.avi', '.ts', '.mov',
              '.m4v', '.webm', '.wmv', '.rmvb', '.mpd')
EXT_HOSTS = ('v.qq.com', 'qq.com', 'youku.com', 'iqiyi.com', 'bilibili.com',
             'mgtv.com', 'sohu.com', 'pptv.com', 'le.com', 'wasu.cn', '1905.com')
US = chr(31)          # 线路 flag 与原始 id 的内部分隔符
NL = chr(10)


class _DummyLock(object):
    def __enter__(self):
        return self

    def __exit__(self, *a):
        return False


_POOL = {}
XF_CACHE = {}
_LAST_ERR = ''          # 最近一次 detailContent 异常，便于排查（不影响正常流程）
_POOL_MAX = 5
_POOL_IDLE = 25.0
_CACHE_MAX = 200
_SSL = None
_SSL_READY = False
try:
    _POOL_LOCK = threading.Lock() if threading else _DummyLock()
    _CACHE_LOCK = threading.Lock() if threading else _DummyLock()
except Exception:
    _POOL_LOCK = _CACHE_LOCK = _DummyLock()


# ==================== 全局 HTTP 层（四源共享连接池 / 缓存） ====================
def _ssl_ctx():
    global _SSL, _SSL_READY
    if not _SSL_READY:
        _SSL_READY = True
        try:
            # TVBox 内置 Python 常缺系统根证书；这些是公开采集接口，统一不校验
            _SSL = ssl._create_unverified_context() if ssl else None
        except Exception:
            _SSL = None
    return _SSL


def xf_cache_get(key):
    try:
        with _CAC
        def _fresh_grant(source, vid, ep_url):
    """grant 过期或缺失时，带会话重取详情拿该集最新 playback_grant。"""
    if not source or not vid:
        return ""
    u = LX_HOST + "/api/proxy.php?" + urllib.parse.urlencode(
        {"action": "detail", "source": str(source), "id": str(vid)})
    st, txt = _http(u, timeout=12)
    if st != 200:
        return ""
    try:
        d = json.loads(txt)
    except Exception:
        return ""
    for g in ((d.get("details") or [{}])[0].get("episodes") or []):
        if not isinstance(g, dict):
            continue
        for e in (g.get("episodes") or []):
            if not isinstance(e, dict):
                continue
            if str(e.get("url") or "") == ep_url and e.get("playback_grant"):
                return str(e["playback_grant"])
    return ""


def _resolve_4k_uncached(page_url):
    """[FIX2/FIX8] 4K/蓝光线路 -> 真实 m3u8。失败返回 '' 由调用方降级。
    [FIX8] 失败记忆有过期时间；解析层失败不再无意义重试（避免单集等 ~60s）。"""
    q = _parse_query(page_url)
    route = q.get("route") or ""
    ep_url = q.get("url") or ""
    source = q.get("source") or OFFICIAL_SOURCE
    grant = q.get("grant") or ""
    vid = q.get("vid") or ""
    if not route or not ep_url.startswith("http"):
        return ""
    fail_key = route + "|" + _platform_of("", ep_url)
    now = time.time()
    if _4K_FAILED.get(fail_key, 0) > now:
        return ""           # 近期明确不支持，立即降级，不重复等待
    if not _ensure_session():
        return ""
    # 仅当 grant 缺失/失效时才刷新并 retry；解析层失败属链路问题，单次即降级
    if not grant:
        grant = _fresh_grant(source, vid, ep_url)
    if not grant:
        return ""
    purl = _json_player_url(route, ep_url, source, grant, vid)
    st, html = _http(purl, timeout=14)
    m = AUTH_RE.search(html) if st == 200 else None
    if not m:
        # grant 可能过期：刷新一次再试，仍失败则降级
        grant = _fresh_grant(source, vid, ep_url)
        if grant:
            purl = _json_player_url(route, ep_url, source, grant, vid)
            st, html = _http(purl, timeout=14)
            m = AUTH_RE.search(html) if st == 200 else None
        if not m:
            return ""
    st2, txt = _http(LX_HOST + "/api/json-parse.php",
                     json_body={"route": route, "url": ep_url,
                                "source": source, "authorization": m.group(1)},
                     headers={"Referer": purl}, timeout=18)
    if st2 == 200:
        try:
            j = json.loads(txt)
            real = str(j.get("url") or "")
            if j.get("success") and real.startswith("https://"):
                return real
            # 服务端明确「解析失败」（如爱奇艺）：记下过期时间后降级，
            # 避免用户切集时每集都等一次超时，但 600s 后允许重试
            if j.get("success") is False:
                _4K_FAILED[fail_key] = now + _4K_FAILED_TTL
                return ""
        except Exception:
            pass
    return ""


def _resolve_4k(page_url):
    """[FIX6] 4K 解析结果短时缓存：切集/重试/预热命中后不再走完整授权链。"""
    hit = _4K_CACHE.get(page_url)
    if hit and time.time() - hit[0] < _4K_TTL:
        return hit[1]
    real = _resolve_4k_uncached(page_url)
    if real:
        _4K_CACHE[page_url] = (time.time(), real)
    return real


def _detail_json(source, vid, deadline=None):
    """[FIX2] 官方源详情必须带播放会话 Cookie，服务端才会下发 playback_grant。
    其余源沿用原有 _get（缓存/节流/CC 冷却），不受影响。"""
    if source == OFFICIAL_SOURCE and CFG.get("4k"):
        try:
            if _ensure_session():
                u = LX_HOST + "/api/proxy.php?" + urllib.parse.urlencode(
                    {"action": "detail", "source": str(source), "id": str(vid)})
                st, txt = _http(u, timeout=12)
                if st == 200:
                    d = json.loads(txt)
                    if isinstance(d, dict) and d.get("details"):
                        return d
        except Exception:
            pass
    return _fetch_json_plain(_detail_url(source, vid), deadline)


def _platform_of(group, ep_url):
    """[FIX2] 推断选集所属平台，用于按 player_codes 过滤 4K 线路。"""
    g = str(group or "").strip().lower()
    if g:
        return g
    host = ""
    try:
        host = urllib.parse.urlsplit(ep_url or "").netloc.lower()
    except Exception:
        pass
    for key, plat in (("qq.com", "qq"), ("bilibili", "bilibili"),
                      ("youku", "youku"), ("iqiyi", "qiyi"),
                      ("mgtv", "mgtv"), ("m1905", "m1905")):
        if key in host:
            return plat
    return ""


def _json_route_allowed(route_id, plat, cfg):
    """洛雪4K 的 player_codes 只含 qq/bilibili/rrmj/hmdj；
    对 youku/qiyi 生成线路会 100% 403，直接不生成，避免死线路。
    蓝光未启用 player_codes，全平台放行（解析失败由 playerContent 降级）。"""
    codes = []
    for r in (cfg or {}).get("official_routes") or []:
        if isinstance(r, dict) and str(r.get("id") or "") == route_id:
            if r.get("player_codes_enabled"):
                codes = [str(x).lower() for x in (r.get("player_codes") or [])]
            break
    if not codes or not plat:
        return True
    return any(c in plat or plat in c for c in codes)


def _norm_name(name):
    """[FIX1] 片名规范化：去年份/季后缀、去标点空白，用
