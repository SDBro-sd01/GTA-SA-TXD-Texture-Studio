# -*- coding: utf-8 -*-
"""GTA SA – TXD Texture Studio V16 Performance Edition.
In-place edit with automatic date-time backups and configurable exports."""

from __future__ import annotations
import math, os, re, shutil, struct, sys, tempfile, traceback, random, atexit
import configparser, threading, queue, subprocess, time
from collections import OrderedDict
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Optional

try:
    from PIL import Image, ImageTk, ImageOps, ImageDraw
except ImportError:
    Image = ImageTk = ImageOps = ImageDraw = None

import tkinter as tk
from tkinter import ttk, filedialog, messagebox
import tkinter.font as tkfont


# ============================================================
#  TXD CORE
# ============================================================
CHUNK_STRUCT = 0x01
CHUNK_TEXTURE_NATIVE = 0x15
CHUNK_TEXTURE_DICTIONARY = 0x16
CHUNK_EXTENSION = 0x03

RASTER_FORMAT_MASK = 0x0F00
RASTER_1555 = 0x0100; RASTER_565 = 0x0200; RASTER_4444 = 0x0300
RASTER_LUM8 = 0x0400; RASTER_8888 = 0x0500; RASTER_888 = 0x0600
RASTER_16 = 0x0700; RASTER_24 = 0x0800; RASTER_32 = 0x0900
RASTER_555 = 0x0A00; RASTER_PAL8 = 0x2000; RASTER_PAL4 = 0x4000

D3DFMT_R8G8B8 = 20; D3DFMT_A8R8G8B8 = 21; D3DFMT_X8R8G8B8 = 22
D3DFMT_R5G6B5 = 23; D3DFMT_X1R5G5B5 = 24; D3DFMT_A1R5G5B5 = 25
D3DFMT_A4R4G4B4 = 26; D3DFMT_R3G3B2 = 27; D3DFMT_A8 = 28
D3DFMT_A8R3G3B2 = 29; D3DFMT_X4R4G4B4 = 30
D3DFMT_A8B8G8R8 = 32; D3DFMT_X8B8G8R8 = 33
D3DFMT_L8 = 50; D3DFMT_A8L8 = 51; D3DFMT_A4L4 = 52

FOURCC_DXT1 = int.from_bytes(b"DXT1", "little")
FOURCC_DXT3 = int.from_bytes(b"DXT3", "little")
FOURCC_DXT5 = int.from_bytes(b"DXT5", "little")


class TXDError(Exception): pass


@dataclass
class RWChunk:
    type_id: int
    data: bytes
    version: int


def parse_one_chunk(blob, offset=0):
    if offset < 0 or offset + 12 > len(blob):
        raise TXDError("RenderWare chunk header කෙටියි.")
    tid, ln, ver = struct.unpack_from("<III", blob, offset)
    start = offset + 12; end = start + ln
    if end > len(blob):
        raise TXDError(f"Chunk 0x{tid:04X} length වැරදියි.")
    return RWChunk(tid, blob[start:end], ver), end


def parse_chunks(blob):
    chunks, offset = [], 0
    view = memoryview(blob)
    blob_len = len(view)
    while offset < blob_len:
        # Padding is normally absent. Only scan the tail when the next byte is zero.
        if view[offset] == 0 and not any(view[offset:]):
            break
        ch, new_off = parse_one_chunk(blob, offset)
        if new_off <= offset:
            raise TXDError("Invalid chunk size.")
        chunks.append(ch)
        offset = new_off
    return chunks


def pack_chunk(chunk):
    return struct.pack("<III", chunk.type_id, len(chunk.data), chunk.version) + chunk.data


def decode_c_string(raw):
    raw = raw.split(b"\x00", 1)[0]
    return raw.decode("latin-1", errors="replace") or "(unnamed)"


def safe_filename(name):
    name = re.sub(r"[^A-Za-z0-9_.-]+", "_", name.strip()).strip("._")
    return name or "texture"


# ---------------- DXT codecs ----------------
def _rgb565_unpack(v):
    return ((v >> 11) & 31) * 255 // 31, ((v >> 5) & 63) * 255 // 63, (v & 31) * 255 // 31


def _rgb565_pack(r, g, b):
    return ((r * 31 + 127) // 255 << 11) | ((g * 63 + 127) // 255 << 5) | ((b * 31 + 127) // 255)


def _color_palette(c0, c1, allow_transparency):
    r0, g0, b0 = _rgb565_unpack(c0); r1, g1, b1 = _rgb565_unpack(c1)
    if c0 > c1 or not allow_transparency:
        return [(r0, g0, b0, 255), (r1, g1, b1, 255),
                ((2*r0+r1)//3, (2*g0+g1)//3, (2*b0+b1)//3, 255),
                ((r0+2*r1)//3, (g0+2*g1)//3, (b0+2*b1)//3, 255)]
    return [(r0, g0, b0, 255), (r1, g1, b1, 255),
            ((r0+r1)//2, (g0+g1)//2, (b0+b1)//2, 255), (0, 0, 0, 0)]


def _decode_color_block(block, allow_transparency):
    c0, c1, indices = struct.unpack("<HHI", block)
    pal = _color_palette(c0, c1, allow_transparency)
    return [pal[(indices >> (2*i)) & 3] for i in range(16)]


def _decode_dxt1(data, w, h, alpha=True):
    out = bytearray(w*h*4)
    bx_n, by_n = max(1, (w+3)//4), max(1, (h+3)//4)
    if len(data) < bx_n * by_n * 8: raise TXDError("DXT1 data කෙටියි.")
    pos = 0
    for by in range(by_n):
        for bx in range(bx_n):
            px = _decode_color_block(data[pos:pos+8], alpha); pos += 8
            for py in range(4):
                y = by*4 + py
                if y >= h: continue
                for pxx in range(4):
                    x = bx*4 + pxx
                    if x < w:
                        off = (y*w + x)*4
                        out[off:off+4] = bytes(px[py*4 + pxx])
    return bytes(out)


def _decode_dxt3(data, w, h):
    out = bytearray(w*h*4)
    bx_n, by_n = max(1, (w+3)//4), max(1, (h+3)//4)
    if len(data) < bx_n * by_n * 16: raise TXDError("DXT3 data කෙටියි.")
    pos = 0
    for by in range(by_n):
        for bx in range(bx_n):
            abits = int.from_bytes(data[pos:pos+8], "little")
            colors = _decode_color_block(data[pos+8:pos+16], False); pos += 16
            for i in range(16):
                x = bx*4 + (i % 4); y = by*4 + (i // 4)
                if x < w and y < h:
                    a = ((abits >> (i*4)) & 0xF) * 17
                    r, g, b, _ = colors[i]
                    off = (y*w + x)*4
                    out[off:off+4] = bytes((r, g, b, a))
    return bytes(out)


def _dxt5_alpha_palette(a0, a1):
    if a0 > a1: return [a0, a1] + [((7-i)*a0 + i*a1)//7 for i in range(1, 7)]
    return [a0, a1] + [((5-i)*a0 + i*a1)//5 for i in range(1, 5)] + [0, 255]


def _decode_dxt5(data, w, h):
    out = bytearray(w*h*4)
    bx_n, by_n = max(1, (w+3)//4), max(1, (h+3)//4)
    if len(data) < bx_n * by_n * 16: raise TXDError("DXT5 data කෙටියි.")
    pos = 0
    for by in range(by_n):
        for bx in range(bx_n):
            a0, a1 = data[pos], data[pos+1]
            aidx = int.from_bytes(data[pos+2:pos+8], "little")
            apal = _dxt5_alpha_palette(a0, a1)
            colors = _decode_color_block(data[pos+8:pos+16], False); pos += 16
            for i in range(16):
                x = bx*4 + (i % 4); y = by*4 + (i // 4)
                if x < w and y < h:
                    a = apal[(aidx >> (i*3)) & 7]
                    r, g, b, _ = colors[i]
                    off = (y*w + x)*4
                    out[off:off+4] = bytes((r, g, b, a))
    return bytes(out)


def _pad_block(image, bx, by):
    w, h = image.size; px = image.load(); result = []
    for y in range(4):
        sy = min(h-1, by*4 + y)
        for x in range(4):
            sx = min(w-1, bx*4 + x)
            c = px[sx, sy]
            result.append((int(c[0]), int(c[1]), int(c[2]), int(c[3])))
    return result


def _nearest_color(rgb, palette, count):
    r, g, b = rgb; best_i, best_d = 0, float("inf")
    for i in range(count):
        pr, pg, pb, _ = palette[i]
        d = 3*(r-pr)**2 + 6*(g-pg)**2 + 2*(b-pb)**2
        if d < best_d: best_d, best_i = d, i
    return best_i


def _encode_color_block(pixels, transparent):
    opaque = [p for p in pixels if not (transparent and p[3] < 128)]
    if not opaque: return struct.pack("<HHI", 0, 0, 0xFFFFFFFF)
    def lum(p): return 3*p[0] + 6*p[1] + 2*p[2]
    pmax, pmin = max(opaque, key=lum), min(opaque, key=lum)
    cmax, cmin = _rgb565_pack(*pmax[:3]), _rgb565_pack(*pmin[:3])
    if transparent: c0, c1 = min(cmax, cmin), max(cmax, cmin)
    else:
        c0, c1 = max(cmax, cmin), min(cmax, cmin)
        if c0 == c1:
            c0 = c0+1 if c0 < 0xFFFF else c0
            c1 = c1-1 if c0 >= 0xFFFF else c1
    pal = _color_palette(c0, c1, transparent)
    indices = 0
    for i, p in enumerate(pixels):
        if transparent and p[3] < 128: idx = 3
        else: idx = _nearest_color(p[:3], pal, 3 if transparent else 4)
        indices |= idx << (2*i)
    return struct.pack("<HHI", c0, c1, indices)


def _encode_dxt1(image, alpha):
    image = image.convert("RGBA")
    bx_n, by_n = max(1, (image.width+3)//4), max(1, (image.height+3)//4)
    out = bytearray()
    for by in range(by_n):
        for bx in range(bx_n):
            out += _encode_color_block(_pad_block(image, bx, by), alpha)
    return bytes(out)


def _encode_dxt3(image):
    image = image.convert("RGBA")
    bx_n, by_n = max(1, (image.width+3)//4), max(1, (image.height+3)//4)
    out = bytearray()
    for by in range(by_n):
        for bx in range(bx_n):
            px = _pad_block(image, bx, by); abits = 0
            for i, p in enumerate(px):
                nib = max(0, min(15, (p[3] + 8)//17))
                abits |= nib << (4*i)
            out += abits.to_bytes(8, "little") + _encode_color_block(px, False)
    return bytes(out)


def _encode_dxt5_alpha(pixels):
    alphas = [p[3] for p in pixels]
    a0, a1 = max(alphas), min(alphas)
    if a0 == a1:
        a0 = a0+1 if a0 < 255 else a0
        a1 = a1-1 if a0 >= 255 else a1
    pal = _dxt5_alpha_palette(a0, a1); idx = 0
    for i, a in enumerate(alphas):
        j = min(range(8), key=lambda k: (pal[k] - a)**2)
        idx |= j << (3*i)
    return bytes((a0, a1)) + idx.to_bytes(6, "little")


def _encode_dxt5(image):
    image = image.convert("RGBA")
    bx_n, by_n = max(1, (image.width+3)//4), max(1, (image.height+3)//4)
    out = bytearray()
    for by in range(by_n):
        for bx in range(bx_n):
            px = _pad_block(image, bx, by)
            out += _encode_dxt5_alpha(px) + _encode_color_block(px, False)
    return bytes(out)


# ---------------- TextureInfo ----------------
@dataclass
class TextureInfo:
    index: int
    native_chunk: RWChunk
    struct_chunk_index: int
    struct_chunk: RWChunk
    platform: int
    name: str
    mask_name: str = ""
    filter_flags: int = 0
    raster_format: int = 0
    width: int = 0
    height: int = 0
    depth: int = 0
    mipmap_count: int = 0
    raster_type: int = 0
    compression: int = 0
    d3d_format: int = 0
    needs_flag_repair: bool = False
    has_alpha: bool = False
    fourcc: bytes = b"\x00\x00\x00\x00"
    prefix: bytes = b""
    mipmaps: list = field(default_factory=list)
    tail: bytes = b""
    palette_size: int = 0
    original_mipmap_sizes: list = field(default_factory=list)
    replacement_struct: Optional[RWChunk] = None
    parse_error: Optional[str] = None
    preview_image: Optional["Image.Image"] = None
    is_new: bool = False

    def _raw16_kind(self):
        if self.platform == 9:
            return {D3DFMT_R5G6B5: "565", D3DFMT_X1R5G5B5: "x1555",
                    D3DFMT_A1R5G5B5: "1555", D3DFMT_A4R4G4B4: "4444",
                    D3DFMT_X4R4G4B4: "x4444", D3DFMT_A8L8: "a8l8",
                    D3DFMT_A8R3G3B2: "a8r3g3b2"}.get(self.d3d_format)
        fmt = self.raster_format & RASTER_FORMAT_MASK
        return {RASTER_565: "565", RASTER_1555: "1555",
                RASTER_555: "x1555", RASTER_4444: "4444"}.get(fmt)

    def _raw32_kind(self):
        if self.platform == 9 and self.d3d_format in (D3DFMT_A8B8G8R8, D3DFMT_X8B8G8R8):
            return "rgba"
        return "bgra"

    @property
    def format_name(self):
        if self.compression == 1: return "DXT1"
        if self.compression == 3: return "DXT3"
        if self.compression == 5: return "DXT5"
        if self.compression in (2, 4): return f"DXT{self.compression} (unsupported)"
        if self.raster_format & RASTER_PAL8: return "PAL8"
        if self.raster_format & RASTER_PAL4: return "PAL4"
        if self.depth == 16:
            k = self._raw16_kind()
            return f"RAW16 {k.upper()}" if k else "RAW 16-bit"
        if self.depth == 32: return "RAW 32-bit"
        if self.depth == 24: return "RAW 24-bit"
        if self.depth == 8:
            return "A8" if (self.platform == 9 and self.d3d_format == D3DFMT_A8) else "L8"
        return f"RAW {self.depth}-bit"

    @property
    def can_decode(self):
        if self.platform not in (8, 9) or not self.mipmaps or self.width < 1 or self.height < 1:
            return False
        if self.raster_format & (RASTER_PAL4 | RASTER_PAL8): return False
        if self.compression in (1, 3, 5): return True
        if self.compression != 0: return False
        if self.depth == 16: return self._raw16_kind() is not None
        if self.depth == 32:
            if self.platform == 9:
                return self.d3d_format in (D3DFMT_A8R8G8B8, D3DFMT_X8R8G8B8,
                                           D3DFMT_A8B8G8R8, D3DFMT_X8B8G8R8)
            return True
        if self.depth == 24:
            return self.platform == 8 or self.d3d_format == D3DFMT_R8G8B8
        if self.depth == 8:
            return self.platform == 8 or self.d3d_format in (D3DFMT_L8, D3DFMT_A8)
        return False

    @property
    def can_replace(self):
        if not self.can_decode or self.mipmap_count < 1: return False
        if self.compression in (1, 3, 5): return True
        if self.compression != 0: return False
        if self.depth == 16: return self._raw16_kind() is not None
        return self.depth in (8, 24, 32)

    def _level_size(self, level):
        return max(1, self.width >> level), max(1, self.height >> level)

    def decode_base(self):
        if self.preview_image is not None: return self.preview_image
        if not self.can_decode: raise TXDError("මෙම format එක decode කරන්න support නෑ.")
        w, h = self.width, self.height; data = self.mipmaps[0]
        if self.compression == 1: rgba = _decode_dxt1(data, w, h, self.has_alpha)
        elif self.compression == 3: rgba = _decode_dxt3(data, w, h)
        elif self.compression == 5: rgba = _decode_dxt5(data, w, h)
        elif self.compression == 0: rgba = self._decode_raw(data, w, h)
        else: raise TXDError(f"compression {self.compression} support නෑ.")
        return Image.frombytes("RGBA", (w, h), rgba)

    def _decode_raw(self, data, w, h):
        px_n = w * h; out = bytearray(px_n * 4)
        fmt = self.raster_format & RASTER_FORMAT_MASK
        if self.depth == 32:
            if len(data) < px_n * 4: raise TXDError("32-bit data කෙටියි.")
            if self._raw32_kind() == "rgba":
                for i in range(px_n):
                    r, g, b, a = data[i*4:i*4+4]
                    if self.platform == 9 and self.d3d_format == D3DFMT_X8B8G8R8: a = 255
                    out[i*4:i*4+4] = bytes((r, g, b, a))
            else:
                for i in range(px_n):
                    b, g, r, a = data[i*4:i*4+4]
                    if self.platform == 9 and self.d3d_format == D3DFMT_X8R8G8B8: a = 255
                    out[i*4:i*4+4] = bytes((r, g, b, a))
        elif self.depth == 24:
            if len(data) < px_n * 3: raise TXDError("24-bit data කෙටියි.")
            for i in range(px_n):
                b, g, r = data[i*3:i*3+3]
                out[i*4:i*4+4] = bytes((r, g, b, 255))
        elif self.depth == 16:
            if len(data) < px_n * 2: raise TXDError("16-bit data කෙටියි.")
            kind = self._raw16_kind()
            if not kind: raise TXDError("RAW 16-bit packing හඳුනාගත නොහැක.")
            for i in range(px_n):
                v = struct.unpack_from("<H", data, i*2)[0]
                if kind == "565": r, g, b = _rgb565_unpack(v); a = 255
                elif kind in ("1555", "x1555"):
                    a = 255 if kind == "x1555" or (v & 0x8000) else 0
                    r = ((v >> 10) & 31) * 255 // 31
                    g = ((v >> 5) & 31) * 255 // 31
                    b = (v & 31) * 255 // 31
                elif kind in ("4444", "x4444"):
                    a = 255 if kind == "x4444" else ((v >> 12) & 15) * 17
                    r = ((v >> 8) & 15) * 17; g = ((v >> 4) & 15) * 17; b = (v & 15) * 17
                elif kind == "a8l8":
                    lum = v & 0xFF; a = (v >> 8) & 0xFF; r = g = b = lum
                elif kind == "a8r3g3b2":
                    a = (v >> 8) & 0xFF
                    r = ((v >> 5) & 0x07) * 255 // 7
                    g = ((v >> 2) & 0x07) * 255 // 7
                    b = (v & 0x03) * 255 // 3
                else: raise TXDError(f"Unsupported 16-bit: {kind}")
                out[i*4:i*4+4] = bytes((r, g, b, a))
        elif self.depth == 8:
            if len(data) < px_n: raise TXDError("8-bit data කෙටියි.")
            for i, v in enumerate(data[:px_n]):
                if self.platform == 9 and self.d3d_format == D3DFMT_A8:
                    out[i*4:i*4+4] = bytes((255, 255, 255, v))
                else: out[i*4:i*4+4] = bytes((v, v, v, 255))
        else: raise TXDError("bit depth support නෑ.")
        return bytes(out)

    def _encode_raw(self, image):
        rgba = image.convert("RGBA"); px = list(rgba.getdata()); out = bytearray()
        if self.depth == 32:
            if self._raw32_kind() == "rgba":
                for r, g, b, a in px:
                    if self.platform == 9 and self.d3d_format == D3DFMT_X8B8G8R8: a = 255
                    out.extend((r, g, b, a))
            else:
                for r, g, b, a in px:
                    if self.platform == 9 and self.d3d_format == D3DFMT_X8R8G8B8: a = 255
                    out.extend((b, g, r, a))
        elif self.depth == 24:
            for r, g, b, _a in px: out.extend((b, g, r))
        elif self.depth == 16:
            kind = self._raw16_kind()
            if not kind: raise TXDError("RAW 16-bit replace නොහැක.")
            for r, g, b, a in px:
                if kind == "565": v = _rgb565_pack(r, g, b)
                elif kind == "1555":
                    v = ((1 if a >= 128 else 0) << 15) | (((r*31+127)//255) << 10) | (((g*31+127)//255) << 5) | ((b*31+127)//255)
                elif kind == "x1555":
                    v = 0x8000 | (((r*31+127)//255) << 10) | (((g*31+127)//255) << 5) | ((b*31+127)//255)
                elif kind == "4444":
                    v = (((a*15+127)//255) << 12) | (((r*15+127)//255) << 8) | (((g*15+127)//255) << 4) | ((b*15+127)//255)
                elif kind == "x4444":
                    v = (0xF << 12) | (((r*15+127)//255) << 8) | (((g*15+127)//255) << 4) | ((b*15+127)//255)
                elif kind == "a8l8":
                    lum = (299*r + 587*g + 114*b)//1000; v = (a << 8) | lum
                elif kind == "a8r3g3b2":
                    v = (a << 8) | (((r*7+127)//255) << 5) | (((g*7+127)//255) << 2) | ((b*3+127)//255)
                else: raise TXDError(f"Unsupported: {kind}")
                out += struct.pack("<H", v)
        elif self.depth == 8:
            for r, g, b, a in px:
                if self.platform == 9 and self.d3d_format == D3DFMT_A8: out.append(a)
                else: out.append((299*r + 587*g + 114*b)//1000)
        else: raise TXDError("bit depth replace නොහැක.")
        return bytes(out)

    def make_flag_repair_struct(self):
        if self.platform != 9 or not self.needs_flag_repair: return self.struct_chunk
        data = bytearray(self.struct_chunk.data)
        if len(data) < 88: raise TXDError(f"{self.name}: D3D9 STRUCT කෙටියි.")
        flags = data[87] | 0x08
        if self.compression in (3, 5): flags |= 0x01
        data[87] = flags
        return RWChunk(CHUNK_STRUCT, bytes(data), self.struct_chunk.version)

    def _expected_mip_size(self, w, h):
        if self.compression == 1: return max(1, (w+3)//4) * max(1, (h+3)//4) * 8
        if self.compression in (3, 5): return max(1, (w+3)//4) * max(1, (h+3)//4) * 16
        return w * h * (self.depth // 8)

    def make_replacement(self, source_image):
        if not self.can_replace: raise TXDError(f"{self.name}: format safe replace support නෑ.")
        if self.width <= 0 or self.height <= 0 or self.mipmap_count <= 0:
            raise TXDError("Texture dimensions/mip වැරදියි.")
        base = ImageOps.exif_transpose(source_image).convert("RGBA")
        if base.size != (self.width, self.height):
            base = base.resize((self.width, self.height), Image.Resampling.LANCZOS)
        encoded = []; current = base
        for level in range(self.mipmap_count):
            tw, th = self._level_size(level)
            if current.size != (tw, th):
                current = current.resize((tw, th), Image.Resampling.LANCZOS)
            if self.compression == 1: data = _encode_dxt1(current, self.has_alpha)
            elif self.compression == 3: data = _encode_dxt3(current)
            elif self.compression == 5: data = _encode_dxt5(current)
            else: data = self._encode_raw(current)
            exp = self._expected_mip_size(tw, th)
            if len(data) != exp:
                raise TXDError(f"{self.name}: mip {level} byte mismatch ({len(data)} != {exp}).")
            encoded.append(data)
            if level + 1 < self.mipmap_count:
                current = current.resize(self._level_size(level+1), Image.Resampling.LANCZOS)
        struct_prefix = bytearray(self.prefix)
        if self.needs_flag_repair:
            fixed = self.make_flag_repair_struct().data
            struct_prefix[:len(fixed[:len(struct_prefix)])] = fixed[:len(struct_prefix)]
        sd = bytes(struct_prefix)
        for m in encoded:
            sd += struct.pack("<I", len(m)) + m
        sd += self.tail
        self.mipmaps = encoded
        self.original_mipmap_sizes = [len(m) for m in encoded]
        self.preview_image = base.copy()
        return RWChunk(CHUNK_STRUCT, sd, self.struct_chunk.version)


def parse_texture(index, native_chunk):
    sub = parse_chunks(native_chunk.data)
    si = next((i for i, c in enumerate(sub) if c.type_id == CHUNK_STRUCT), -1)
    if si < 0: raise TXDError("STRUCT subchunk නෑ.")
    sc = sub[si]; p = sc.data
    if len(p) < 88: raise TXDError("D3D struct කෙටියි.")
    platform = struct.unpack_from("<I", p, 0)[0]
    if platform not in (8, 9):
        return TextureInfo(index=index, native_chunk=native_chunk, struct_chunk_index=si,
                           struct_chunk=sc, platform=platform,
                           name=f"Native {index+1} (platform {platform})",
                           parse_error=f"Non-PC platform {platform}.")
    filter_flags = struct.unpack_from("<I", p, 4)[0]
    name = decode_c_string(p[8:40]); mask_name = decode_c_string(p[40:72])
    raster_format = struct.unpack_from("<I", p, 72)[0]
    needs_repair = False
    if platform == 8:
        has_alpha = bool(struct.unpack_from("<I", p, 76)[0])
        d3d_format = 0; fourcc = b"\x00\x00\x00\x00"; compression = p[87]
    else:
        d3d_format = struct.unpack_from("<I", p, 76)[0]; fourcc = p[76:80]
        flags = p[87]; has_alpha = bool(flags & 0x01); compression = 0
        if d3d_format == FOURCC_DXT1: compression = 1; needs_repair = not bool(flags & 0x08)
        elif d3d_format == FOURCC_DXT3: compression = 3; needs_repair = not bool(flags & 0x08); has_alpha = True
        elif d3d_format == FOURCC_DXT5: compression = 5; needs_repair = not bool(flags & 0x08); has_alpha = True
        elif flags & 0x08: compression = -1
    if platform == 8 and compression not in (0, 1, 2, 3, 4, 5): compression = -1
    if platform == 9 and compression not in (0, 1, 3, 5): compression = -1
    width, height = struct.unpack_from("<HH", p, 80)
    depth = p[84]; mipcount = p[85]; raster_type = p[86]
    off = 88; pal = 0
    if raster_format & RASTER_PAL4: pal = 16*4
    elif raster_format & RASTER_PAL8: pal = 256*4
    if off + pal > len(p): raise TXDError(f"{name}: palette කෙටියි.")
    off += pal; mip_start = off
    mips = []; sizes = []
    for _ in range(mipcount):
        if off + 4 > len(p): raise TXDError(f"{name}: mip size field නෑ.")
        sz = struct.unpack_from("<I", p, off)[0]; off += 4
        end = off + sz
        if end > len(p): raise TXDError(f"{name}: mip payload සීමා ඉක්මවයි.")
        mips.append(p[off:end]); sizes.append(sz); off = end
    return TextureInfo(index=index, native_chunk=native_chunk, struct_chunk_index=si,
                       struct_chunk=sc, platform=platform, name=name, mask_name=mask_name,
                       filter_flags=filter_flags, raster_format=raster_format,
                       width=width, height=height, depth=depth, mipmap_count=mipcount,
                       raster_type=raster_type, compression=compression,
                       d3d_format=d3d_format, needs_flag_repair=needs_repair,
                       has_alpha=has_alpha, fourcc=fourcc, prefix=p[:mip_start],
                       mipmaps=mips, tail=p[off:], palette_size=pal,
                       original_mipmap_sizes=sizes)


class TXDDocument:
    def __init__(self, data, source_path=None):
        self.original_data = data
        self.source_path = source_path
        self.root, root_end = parse_one_chunk(data, 0)
        self.trailing = data[root_end:]
        if self.root.type_id != CHUNK_TEXTURE_DICTIONARY:
            raise TXDError(f"TXD root නෑ (got 0x{self.root.type_id:04X}).")
        self.children = parse_chunks(self.root.data)
        self.textures = []
        idx = 0
        for child in self.children:
            if child.type_id == CHUNK_TEXTURE_NATIVE:
                try:
                    self.textures.append(parse_texture(idx, child))
                except Exception as exc:
                    self.textures.append(TextureInfo(
                        index=idx, native_chunk=child, struct_chunk_index=-1,
                        struct_chunk=RWChunk(CHUNK_STRUCT, b"", 0), platform=-1,
                        name=f"Texture {idx+1} (parse error)", parse_error=str(exc)))
                idx += 1
        if not self.textures: raise TXDError("Texture Native entries නෑ.")

    @classmethod
    def from_file(cls, path):
        with open(path, "rb") as f: return cls(f.read(), path)

    def to_bytes(self):
        new_children = []; ni = 0
        for child in self.children:
            if child.type_id == CHUNK_TEXTURE_NATIVE:
                tex = self.textures[ni]; ni += 1
                target = tex.replacement_struct
                if target is None and tex.needs_flag_repair:
                    target = tex.make_flag_repair_struct()
                if target is None:
                    new_children.append(pack_chunk(child)); continue
                subs = parse_chunks(child.data); rebuilt = []
                for i, s in enumerate(subs):
                    if i == tex.struct_chunk_index: rebuilt.append(pack_chunk(target))
                    else: rebuilt.append(pack_chunk(s))
                new_children.append(pack_chunk(RWChunk(child.type_id, b"".join(rebuilt), child.version)))
            else:
                new_children.append(pack_chunk(child))
        root = RWChunk(self.root.type_id, b"".join(new_children), self.root.version)
        return pack_chunk(root) + self.trailing

    def replace(self, tex, image):
        tex.replacement_struct = tex.make_replacement(image)

    def add_texture(self, tex_info):
        tex_info.index = len(self.textures)
        self.textures.append(tex_info)
        self.children.append(tex_info.native_chunk)
        self._sync_info_count()

    def remove_texture(self, tex):
        n = 0
        for i, child in enumerate(self.children):
            if child.type_id == CHUNK_TEXTURE_NATIVE:
                if n == tex.index: del self.children[i]; break
                n += 1
        self.textures.pop(tex.index)
        for i, t in enumerate(self.textures): t.index = i
        self._sync_info_count()

    def rename_texture(self, tex, new_name):
        data = bytearray(tex.struct_chunk.data)
        nb = new_name.encode("latin-1", errors="replace")[:31].ljust(32, b"\x00")
        data[8:40] = nb
        prefix = bytearray(tex.prefix); prefix[8:40] = nb
        tex.prefix = bytes(prefix)
        tex.struct_chunk = RWChunk(CHUNK_STRUCT, bytes(data), tex.struct_chunk.version)
        if tex.replacement_struct is not None:
            rs = bytearray(tex.replacement_struct.data); rs[8:40] = nb
            tex.replacement_struct = RWChunk(CHUNK_STRUCT, bytes(rs), tex.replacement_struct.version)
        else:
            tex.replacement_struct = tex.struct_chunk
        tex.name = new_name

    def _sync_info_count(self):
        for i, child in enumerate(self.children):
            if child.type_id == CHUNK_STRUCT:
                d = bytearray(child.data)
                if len(d) >= 2:
                    struct.pack_into("<H", d, 0, len(self.textures))
                    self.children[i] = RWChunk(CHUNK_STRUCT, bytes(d), child.version)
                return


def _pot_floor(n):
    p = 1
    while p * 2 <= n: p *= 2
    return p


def make_new_texture_info(name, image, format_choice="DXT5", mip_count=0):
    if Image is None: raise TXDError("Pillow අවශ්‍යයි.")
    image = image.convert("RGBA"); width, height = image.size
    if mip_count != 1:
        width, height = _pot_floor(width), _pot_floor(height)
        if image.size != (width, height):
            image = image.resize((width, height), Image.Resampling.LANCZOS)
    has_alpha = False
    try: has_alpha = image.getchannel("A").getextrema()[0] < 255
    except Exception: pass
    if format_choice == "DXT1":
        d3d_format, compression, depth, rf = FOURCC_DXT1, 1, 16, RASTER_565
        flags_byte = 0x08 | (0x01 if has_alpha else 0)
    elif format_choice == "DXT3":
        d3d_format, compression, depth, rf = FOURCC_DXT3, 3, 16, RASTER_4444
        has_alpha = True; flags_byte = 0x08 | 0x01
    elif format_choice == "DXT5":
        d3d_format, compression, depth, rf = FOURCC_DXT5, 5, 16, RASTER_8888
        has_alpha = True; flags_byte = 0x08 | 0x01
    elif format_choice == "A8R8G8B8":
        d3d_format, compression, depth, rf = D3DFMT_A8R8G8B8, 0, 32, RASTER_8888
        has_alpha = True; flags_byte = 0x01
    elif format_choice == "X8R8G8B8":
        d3d_format, compression, depth, rf = D3DFMT_X8R8G8B8, 0, 32, RASTER_888
        flags_byte = 0x00
    else: raise TXDError(f"Format support නෑ: {format_choice}")
    if mip_count <= 0: mip_count = int(math.log2(max(width, height))) + 1
    encoded = []; cur = image
    for level in range(mip_count):
        tw, th = max(1, width >> level), max(1, height >> level)
        if cur.size != (tw, th): cur = cur.resize((tw, th), Image.Resampling.LANCZOS)
        if compression == 1: data = _encode_dxt1(cur, has_alpha)
        elif compression == 3: data = _encode_dxt3(cur)
        elif compression == 5: data = _encode_dxt5(cur)
        elif compression == 0 and depth == 32:
            buf = bytearray()
            for r, g, b, a in cur.getdata():
                if d3d_format == D3DFMT_X8R8G8B8: a = 255
                buf.extend((b, g, r, a))
            data = bytes(buf)
        else: raise TXDError("Format encode support නෑ.")
        encoded.append(data)
    prefix = struct.pack("<I", 9) + struct.pack("<I", 0)
    prefix += name.encode("latin-1", errors="replace")[:31].ljust(32, b"\x00") + b"\x00"*32
    prefix += struct.pack("<I", rf) + struct.pack("<I", d3d_format)
    prefix += struct.pack("<HH", width, height)
    prefix += bytes([depth, mip_count, 1, flags_byte])
    sd = prefix
    for m in encoded: sd += struct.pack("<I", len(m)) + m
    struct_chunk = RWChunk(CHUNK_STRUCT, sd, 0x1803FFFF)
    ext_chunk = RWChunk(CHUNK_EXTENSION, b"", 0x1803FFFF)
    native_chunk = RWChunk(CHUNK_TEXTURE_NATIVE, pack_chunk(struct_chunk) + pack_chunk(ext_chunk), 0x1803FFFF)
    return TextureInfo(index=-1, native_chunk=native_chunk, struct_chunk_index=0,
                       struct_chunk=struct_chunk, platform=9, name=name,
                       filter_flags=0, raster_format=rf, width=width, height=height,
                       depth=depth, mipmap_count=mip_count, raster_type=1,
                       compression=compression, d3d_format=d3d_format,
                       needs_flag_repair=False, has_alpha=has_alpha,
                       fourcc=struct.pack("<I", d3d_format) if compression else b"\x00\x00\x00\x00",
                       prefix=prefix, mipmaps=encoded, tail=b"", palette_size=0,
                       original_mipmap_sizes=[len(m) for m in encoded],
                       replacement_struct=None, parse_error=None,
                       preview_image=image.copy(), is_new=True)


def texture_to_dds_bytes(tex):
    if not tex.mipmaps: raise TXDError("Mip data නෑ.")
    header = bytearray(128); header[0:4] = b"DDS "
    struct.pack_into("<I", header, 4, 124)
    flags = 0x1 | 0x2 | 0x4
    if tex.mipmap_count > 1: flags |= 0x20000
    struct.pack_into("<I", header, 8, flags)
    struct.pack_into("<I", header, 12, tex.height); struct.pack_into("<I", header, 16, tex.width)
    if tex.compression in (1, 3, 5): struct.pack_into("<I", header, 20, len(tex.mipmaps[0]))
    else: struct.pack_into("<I", header, 20, tex.width * (tex.depth // 8))
    struct.pack_into("<I", header, 24, 0); struct.pack_into("<I", header, 28, tex.mipmap_count)
    struct.pack_into("<I", header, 76, 32)
    if tex.compression in (1, 3, 5):
        struct.pack_into("<I", header, 80, 0x4); header[84:88] = struct.pack("<I", tex.d3d_format)
    elif tex.depth == 32:
        struct.pack_into("<I", header, 80, 0x41); struct.pack_into("<I", header, 88, 32)
        struct.pack_into("<I", header, 92, 0x00FF0000); struct.pack_into("<I", header, 96, 0x0000FF00)
        struct.pack_into("<I", header, 100, 0x000000FF); struct.pack_into("<I", header, 104, 0xFF000000)
    else: raise TXDError(f"DDS export {tex.format_name} support නෑ.")
    struct.pack_into("<I", header, 108, 0x1000)
    data = bytes(header)
    for m in tex.mipmaps: data += m
    return data


# ============================================================
#  UI TOOLKIT
# ============================================================
class Theme:
    BG = "#0f0f17"; SURFACE = "#141420"; SECTION = "#171724"
    CARD = "#1a1a28"; CARD_ALT = "#212133"; CARD_HI = "#222238"
    CARD_DARK = "#12121b"; INPUT = "#0f0f18"
    BORDER = "#2a2a3f"; BORDER_HI = "#3d3d5c"
    ACCENT = "#89b4fa"; ACCENT_HOVER = "#a9c8ff"; ACCENT_PRESS = "#6f9ceb"
    VIOLET = "#b69cff"; PINK = "#f5a9d0"; PEACH = "#fab387"
    GREEN = "#a6e3a1"; RED = "#f38ba8"
    TEXT = "#e6e9f7"; SUBTEXT = "#a0a6c4"; MUTED = "#6e7494"
    ON_ACCENT = "#10121f"


def _rgb(c):
    c = c.lstrip("#"); return tuple(int(c[i:i+2], 16) for i in (0, 2, 4))


def _hex(rgb):
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(round(v)))) for v in rgb)


def mix(c1, c2, t):
    a, b = _rgb(c1), _rgb(c2)
    return _hex(tuple(a[i] + (b[i]-a[i])*t for i in range(3)))


def lighten(c, t): return mix(c, "#ffffff", t)
def darken(c, t): return mix(c, "#000000", t)


_FONT_CACHE = {}; _PHOTO_CACHE = {}; _CHECKER_CACHE = {}
_SS = 4


def _font(spec):
    f = _FONT_CACHE.get(spec)
    if f is None: f = _FONT_CACHE[spec] = tkfont.Font(font=spec)
    return f


def widget_bg(widget, default=Theme.BG):
    try:
        color = widget.cget("bg")
        if color:
            r, g, b = widget.winfo_rgb(color)
            return "#%02x%02x%02x" % (r >> 8, g >> 8, b >> 8)
    except Exception: pass
    return default


def _pil_round_mask(size, box, radius):
    m = Image.new("L", size, 0); d = ImageDraw.Draw(m)
    try: d.rounded_rectangle(box, radius=radius, fill=255)
    except AttributeError:
        x0, y0, x1, y1 = box; r = radius
        d.rectangle((x0+r, y0, x1-r, y1), fill=255); d.rectangle((x0, y0+r, x1, y1-r), fill=255)
        for cx, cy in ((x0, y0), (x1-2*r, y0), (x0, y1-2*r), (x1-2*r, y1-2*r)):
            d.ellipse((cx, cy, cx+2*r, cy+2*r), fill=255)
    return m


def _grad_mask(size, horizontal):
    g = Image.frombytes("L", (256, 1) if horizontal else (1, 256), bytes(range(256)))
    return g.resize(size, Image.Resampling.BILINEAR)


def _fill_layer(size, fill):
    if isinstance(fill, str): return Image.new("RGB", size, _rgb(fill))
    mode, c1, c2 = fill
    a = Image.new("RGB", size, _rgb(c1)); b = Image.new("RGB", size, _rgb(c2))
    return Image.composite(b, a, _grad_mask(size, mode == "h"))


def render_round_rect(w, h, radius, fill, outer, border=None, bw=1):
    w, h = max(2*bw+2, int(w)), max(2*bw+2, int(h))
    radius = max(0, min(int(radius), w//2, h//2))
    size = (w*_SS, h*_SS); img = Image.new("RGB", size, _rgb(outer))
    box = (0, 0, size[0]-1, size[1]-1)
    if border:
        img.paste(Image.new("RGB", size, _rgb(border)), (0, 0), _pil_round_mask(size, box, radius*_SS))
        inner = (bw*_SS, bw*_SS, (w-bw)*_SS-1, (h-bw)*_SS-1)
        img.paste(_fill_layer(size, fill), (0, 0), _pil_round_mask(size, inner, max(0, radius-bw)*_SS))
    else:
        img.paste(_fill_layer(size, fill), (0, 0), _pil_round_mask(size, box, radius*_SS))
    return img.resize((w, h), Image.Resampling.LANCZOS)


def rr_photo(w, h, radius, fill, outer, border=None, bw=1):
    key = ("rr", int(w), int(h), int(radius), fill, outer, border, bw)
    if key not in _PHOTO_CACHE:
        if len(_PHOTO_CACHE) > 900: _PHOTO_CACHE.clear()
        _PHOTO_CACHE[key] = ImageTk.PhotoImage(render_round_rect(w, h, radius, fill, outer, border, bw))
    return _PHOTO_CACHE[key]


def rr_corner_photos(radius, fill, outer, border, bw):
    key = ("corners", radius, fill, outer, border, bw)
    if key not in _PHOTO_CACHE:
        big = render_round_rect(radius*2, radius*2, radius, fill, outer, border, bw)
        boxes = ((0, 0, radius, radius), (radius, 0, 2*radius, radius),
                 (0, radius, radius, 2*radius), (radius, radius, 2*radius, 2*radius))
        _PHOTO_CACHE[key] = [ImageTk.PhotoImage(big.crop(b)) for b in boxes]
    return _PHOTO_CACHE[key]


def _checker(w, h, cell=8, c1="#15151f", c2="#1d1d2b"):
    key = (w, h, cell, c1, c2)
    if key not in _CHECKER_CACHE:
        if len(_CHECKER_CACHE) > 64: _CHECKER_CACHE.clear()
        tile = Image.new("RGB", (cell*2, cell*2), _rgb(c1)); d = ImageDraw.Draw(tile)
        d.rectangle((cell, 0, cell*2-1, cell-1), fill=_rgb(c2))
        d.rectangle((0, cell, cell-1, cell*2-1), fill=_rgb(c2))
        img = Image.new("RGB", (w, h))
        for y in range(0, h, cell*2):
            for x in range(0, w, cell*2): img.paste(tile, (x, y))
        _CHECKER_CACHE[key] = img
    return _CHECKER_CACHE[key]


_ROUND_MASK_CACHE = OrderedDict()
_ROUND_MASK_CACHE_MAX = 48


def render_preview(pil_img, max_size, outer, radius=10, cell=8,
                   c1="#15151f", c2="#1d1d2b"):
    """Render only display-sized pixels; never make a full-resolution RGBA copy."""
    src_w, src_h = pil_img.size
    max_w, max_h = max(1, int(max_size[0])), max(1, int(max_size[1]))
    scale = min(1.0, max_w / max(1, src_w), max_h / max(1, src_h))
    target = (max(1, int(round(src_w * scale))),
              max(1, int(round(src_h * scale))))
    resampling = getattr(Image, "Resampling", Image).LANCZOS
    if target != pil_img.size:
        # Pillow resizes before allocating RGBA, avoiding a second full-size buffer.
        img = pil_img.resize(target, resampling)
    else:
        img = pil_img.copy()
    if img.mode != "RGBA":
        img = img.convert("RGBA")

    w, h = img.size
    base = _checker(w, h, cell, c1, c2).convert("RGBA")
    base.alpha_composite(img)
    radius = max(1, min(int(radius), w // 2, h // 2))
    mask_key = (w, h, radius)
    mask = _ROUND_MASK_CACHE.get(mask_key)
    if mask is None:
        scale_factor = 3
        mask = _pil_round_mask(
            (w * scale_factor, h * scale_factor),
            (0, 0, w * scale_factor - 1, h * scale_factor - 1),
            radius * scale_factor).resize((w, h), resampling)
        _ROUND_MASK_CACHE[mask_key] = mask
        if len(_ROUND_MASK_CACHE) > _ROUND_MASK_CACHE_MAX:
            _ROUND_MASK_CACHE.popitem(last=False)
    else:
        _ROUND_MASK_CACHE.move_to_end(mask_key)

    out = Image.new("RGB", (w, h), _rgb(outer))
    out.paste(base.convert("RGB"), (0, 0), mask)
    return out


# Bounded preview cache. Only small rendered previews are retained; full-resolution
# TXD images remain owned by the document and are not duplicated by this cache.
_PREVIEW_CACHE = OrderedDict()
_PREVIEW_CACHE_BYTES = 0
_PREVIEW_CACHE_MAX_BYTES = 48 * 1024 * 1024
_PREVIEW_CACHE_LOCK = threading.RLock()
_TXD_DATA_LOCK = threading.RLock()


def _preview_cache_key(tex, max_size, outer, radius):
    # A unique token avoids Python object-id reuse after a TXD is unloaded.
    token = getattr(tex, "_preview_cache_token", None)
    if token is None:
        token = object()
        setattr(tex, "_preview_cache_token", token)
    return (token, id(tex.replacement_struct), id(tex.preview_image),
            tex.width, tex.height, tex.mipmap_count, tuple(max_size), outer, int(radius))


def get_cached_texture_preview(tex, max_size, outer, radius=10):
    global _PREVIEW_CACHE_BYTES
    key = _preview_cache_key(tex, max_size, outer, radius)
    with _PREVIEW_CACHE_LOCK:
        cached = _PREVIEW_CACHE.get(key)
        if cached is not None:
            _PREVIEW_CACHE.move_to_end(key)
            return cached
    # Decoding and Pillow work are performed by the caller; gallery calls this
    # from its preview worker, never from Tk's event thread.
    source = tex.decode_base()
    preview = render_preview(source, max_size, outer=outer, radius=radius)
    size_bytes = preview.width * preview.height * (3 if preview.mode == "RGB" else 4)
    with _PREVIEW_CACHE_LOCK:
        existing = _PREVIEW_CACHE.get(key)
        if existing is not None:
            _PREVIEW_CACHE.move_to_end(key)
            return existing
        _PREVIEW_CACHE[key] = preview
        _PREVIEW_CACHE_BYTES += size_bytes
        while _PREVIEW_CACHE and _PREVIEW_CACHE_BYTES > _PREVIEW_CACHE_MAX_BYTES:
            _old_key, old_image = _PREVIEW_CACHE.popitem(last=False)
            _PREVIEW_CACHE_BYTES -= old_image.width * old_image.height * (3 if old_image.mode == "RGB" else 4)
    return preview


def invalidate_texture_preview(tex):
    global _PREVIEW_CACHE_BYTES
    target_token = getattr(tex, "_preview_cache_token", None)
    if target_token is None:
        return
    with _PREVIEW_CACHE_LOCK:
        for key in list(_PREVIEW_CACHE.keys()):
            if key[0] is target_token:
                image = _PREVIEW_CACHE.pop(key)
                _PREVIEW_CACHE_BYTES -= image.width * image.height * (3 if image.mode == "RGB" else 4)
        _PREVIEW_CACHE_BYTES = max(0, _PREVIEW_CACHE_BYTES)


def clear_preview_cache():
    global _PREVIEW_CACHE_BYTES
    with _PREVIEW_CACHE_LOCK:
        _PREVIEW_CACHE.clear()
        _PREVIEW_CACHE_BYTES = 0


class RoundedFrame(tk.Frame):
    def __init__(self, parent, fill=Theme.CARD, outer=None, border=Theme.BORDER,
                 radius=12, bw=1, pad=None):
        outer = outer or widget_bg(parent)
        super().__init__(parent, bg=outer, bd=0, highlightthickness=0)
        self._fill, self._outer, self._border = fill, outer, border
        self._r, self._bw = int(radius), bw
        self._pad = pad if pad is not None else int(self._r*0.32) + bw + 1
        self._pxw = self._pxh = 0; self._corner_refs = []
        self._bg = tk.Canvas(self, bg=outer, highlightthickness=0, bd=0, width=1, height=1)
        self._bg.place(x=0, y=0, relwidth=1, relheight=1)
        self._fill_ids = [self._bg.create_rectangle(0, 0, 0, 0, outline="", fill=fill) for _ in range(2)]
        self._edge_ids = [self._bg.create_rectangle(0, 0, 0, 0, outline="", fill=border) for _ in range(4)]
        self._corner_ids = [self._bg.create_image(0, 0, anchor="nw") for _ in range(4)]
        self.body = tk.Frame(self, bg=fill, bd=0, highlightthickness=0)
        self.body.pack(fill="both", expand=True, padx=self._pad, pady=self._pad)
        self._draw_corners()
        self._bg.bind("<Configure>", self._on_resize)

    def _draw_corners(self):
        self._corner_refs = rr_corner_photos(self._r, self._fill, self._outer, self._border, self._bw)
        for item, ph in zip(self._corner_ids, self._corner_refs):
            self._bg.itemconfigure(item, image=ph)

    def _on_resize(self, e):
        if (e.width, e.height) == (self._pxw, self._pxh): return
        self._pxw, self._pxh = e.width, e.height
        w, h, r, bw = self._pxw, self._pxh, self._r, self._bw
        c = self._bg.coords; f1, f2 = self._fill_ids
        c(f1, r, 0, w-r, h); c(f2, 0, r, w, h-r)
        t, b, l, rt = self._edge_ids
        c(t, r, 0, w-r, bw); c(b, r, h-bw, w-r, h)
        c(l, 0, r, bw, h-r); c(rt, w-bw, r, w, h-r)
        tl, tr, bl, br = self._corner_ids
        c(tl, 0, 0); c(tr, w-r, 0); c(bl, 0, h-r); c(br, w-r, h-r)

    def set_border(self, color):
        if color == self._border: return
        self._border = color
        for item in self._edge_ids: self._bg.itemconfigure(item, fill=color)
        self._draw_corners()

    def parts(self): return (self, self._bg, self.body)

    def bind_surface(self, seq, func):
        for p in self.parts(): p.bind(seq, func, add="+")

    def hover_border(self, normal, hover):
        def enter(_e=None): self.set_border(hover)
        def leave(_e=None):
            try: w = self.winfo_containing(*self.winfo_pointerxy())
            except Exception: w = None
            while w is not None:
                if w is self: return
                w = getattr(w, "master", None)
            self.set_border(normal)
        self.bind_surface("<Enter>", enter)
        self.bind_surface("<Leave>", leave)


_BTN_KINDS = {
    "accent": dict(fill=Theme.ACCENT, hover=Theme.ACCENT_HOVER, press=Theme.ACCENT_PRESS, fg=Theme.ON_ACCENT),
    "replace": dict(fill=Theme.PEACH, hover=lighten(Theme.PEACH, 0.18), press=darken(Theme.PEACH, 0.12), fg=Theme.ON_ACCENT),
    "ghost": dict(fill="#242438", hover="#2e2e47", press="#383856", fg=Theme.TEXT,
                  border=Theme.BORDER, border_hover=Theme.BORDER_HI),
    "danger": dict(fill=mix(Theme.SURFACE, Theme.RED, 0.12), hover=mix(Theme.SURFACE, Theme.RED, 0.26),
                   press=mix(Theme.SURFACE, Theme.RED, 0.38), fg=Theme.RED,
                   border=mix(Theme.SURFACE, Theme.RED, 0.35), border_hover=Theme.RED),
}


class RoundedButton(tk.Canvas):
    def __init__(self, parent, text, command=None, kind="accent",
                 font=("Segoe UI Semibold", 9), padx=14, pady=6, radius=9,
                 width=None, height=None, bg=None):
        f = _font(font)
        try: mw = int(f.measure(text))
        except Exception: mw = len(text) * 8
        try: mh = int(f.metrics("linespace"))
        except Exception: mh = 18
        self._px_w = int(width) if width else mw + 2 * int(padx)
        self._px_h = int(height) if height else mh + 2 * int(pady)
        self._outer = bg or widget_bg(parent)
        super().__init__(parent, width=self._px_w, height=self._px_h,
                         bg=self._outer, highlightthickness=0, bd=0, cursor="hand2")
        self._cmd, self._kind, self._rad = command, kind, int(radius)
        self._mode = "normal"; self._photo = None
        self._img = self.create_image(0, 0, anchor="nw")
        self._txt = self.create_text(self._px_w / 2, self._px_h / 2, text=text, font=font)
        self._render()
        self.bind("<Configure>", self._on_conf)
        self.bind("<Enter>", lambda e: self._set_mode("hover"))
        self.bind("<Leave>", lambda e: self._set_mode("normal"))
        self.bind("<ButtonPress-1>", lambda e: self._set_mode("press"))
        self.bind("<ButtonRelease-1>", self._on_rel)

    def _on_conf(self, e):
        w = int(e.width) if e.width else 0; h = int(e.height) if e.height else 0
        if w > 4 and h > 4 and (w, h) != (self._px_w, self._px_h):
            self._px_w, self._px_h = w, h; self._render()

    def _render(self):
        k = _BTN_KINDS[self._kind]
        fill = {"normal": k["fill"], "hover": k["hover"], "press": k["press"]}[self._mode]
        border = k.get("border_hover") if self._mode != "normal" else k.get("border")
        use = fill if border else ("v", lighten(fill, 0.09), fill)
        self._photo = rr_photo(self._px_w, self._px_h, min(self._rad, self._px_h // 2),
                               use, self._outer, border, 1)
        self.itemconfigure(self._img, image=self._photo)
        self.coords(self._txt, self._px_w / 2, self._px_h / 2 + (1 if self._mode == "press" else 0))
        self.itemconfigure(self._txt, fill=k["fg"])

    def _set_mode(self, mode):
        if mode != self._mode: self._mode = mode; self._render()

    def _on_rel(self, e):
        inside = 0 <= e.x < self._px_w and 0 <= e.y < self._px_h
        self._set_mode("hover" if inside else "normal")
        if inside and self._cmd: self._cmd()


class PillLabel(tk.Canvas):
    def __init__(self, parent, text, fg, fill=None, outer=None, border=None,
                 font=("Segoe UI Semibold", 8), padx=9, pady=2):
        outer = outer or widget_bg(parent)
        fill = fill or mix(outer, fg, 0.16)
        f = _font(font)
        w = f.measure(text) + 2*padx; h = f.metrics("linespace") + 2*pady
        super().__init__(parent, width=w, height=h, bg=outer, highlightthickness=0, bd=0)
        self._photo = rr_photo(w, h, h//2, fill, outer, border, 1)
        self.create_image(0, 0, anchor="nw", image=self._photo)
        self.create_text(w/2, h/2, text=text, fill=fg, font=font)


class SegmentedControl(tk.Canvas):
    def __init__(self, parent, options, value, command=None, bg=None,
                 font=("Segoe UI Semibold", 9), padx=16, height=34, inset=3):
        f = _font(font)
        self._opts = list(options); self._cmd, self._inset = command, inset
        self._segw = [f.measure(lbl) + 2*padx for lbl, _ in self._opts]
        W, H = sum(self._segw) + 2*inset, height
        outer = bg or widget_bg(parent)
        super().__init__(parent, width=W, height=H, bg=outer, highlightthickness=0, bd=0, cursor="hand2")
        self._outer, self._W, self._H = outer, W, H
        self._value = value
        idx = self._index(value)
        self._cx, self._cw = float(self._seg_x(idx)), float(self._segw[idx])
        self._hover = None; self._photo = None
        self._img = self.create_image(0, 0, anchor="nw")
        self._labels = []; x = inset
        for (lbl, _), sw in zip(self._opts, self._segw):
            self._labels.append(self.create_text(x + sw/2, H/2, text=lbl, font=font))
            x += sw
        self._render()
        self.bind("<Button-1>", self._on_click)
        self.bind("<Motion>", self._on_motion)
        self.bind("<Leave>", lambda e: self._set_hover(None))

    def _index(self, value):
        for i, (_, v) in enumerate(self._opts):
            if v == value: return i
        return 0

    def _seg_x(self, idx): return self._inset + sum(self._segw[:idx])

    def _hit(self, x):
        pos = self._inset
        for i, sw in enumerate(self._segw):
            if pos <= x < pos + sw: return i
            pos += sw
        return None

    def _render(self):
        S = _SS; size = (self._W*S, self._H*S)
        img = Image.new("RGB", size, _rgb(self._outer))
        img.paste(Image.new("RGB", size, _rgb(Theme.BORDER)), (0, 0),
                  _pil_round_mask(size, (0, 0, self._W*S-1, self._H*S-1), (self._H//2)*S))
        img.paste(Image.new("RGB", size, _rgb(Theme.CARD)), (0, 0),
                  _pil_round_mask(size, (S, S, (self._W-1)*S-1, (self._H-1)*S-1), (self._H//2-1)*S))
        sh = self._H - 2*self._inset
        hl_size = (max(2, int(self._cw*S)), sh*S)
        hl = _fill_layer(hl_size, ("v", lighten(Theme.ACCENT, 0.10), Theme.ACCENT))
        m = _pil_round_mask(hl_size, (0, 0, hl_size[0]-1, hl_size[1]-1), (sh//2)*S)
        img.paste(hl, (int(self._cx*S), self._inset*S), m)
        self._photo = ImageTk.PhotoImage(img.resize((self._W, self._H), Image.Resampling.LANCZOS))
        self.itemconfigure(self._img, image=self._photo)
        for i, item in enumerate(self._labels):
            if self._opts[i][1] == self._value: col = Theme.ON_ACCENT
            elif i == self._hover: col = Theme.TEXT
            else: col = Theme.SUBTEXT
            self.itemconfigure(item, fill=col)

    def _set_hover(self, idx):
        if idx != self._hover: self._hover = idx; self._render()

    def _on_motion(self, e): self._set_hover(self._hit(e.x))

    def _on_click(self, e):
        i = self._hit(e.x)
        if i is not None and self._cmd:
            self._cmd(self._opts[i][1])

    def set(self, value):
        if value == self._value: return
        self._value = value
        idx = self._index(value)
        tx, tw = float(self._seg_x(idx)), float(self._segw[idx])
        sx, sw, steps = self._cx, self._cw, 8
        def step(i=1):
            if not self.winfo_exists(): return
            t = i / steps; e = 1 - (1-t)**3
            self._cx, self._cw = sx + (tx-sx)*e, sw + (tw-sw)*e
            self._render()
            if i < steps: self.after(14, step, i+1)
        step()


class ProgressDialog(tk.Toplevel):
    def __init__(self, parent, title="Working...", message="Please wait..."):
        super().__init__(parent)
        self.title(title); self.configure(bg=Theme.BG)
        self.transient(parent); self.grab_set(); self.resizable(False, False)
        self.protocol("WM_DELETE_WINDOW", lambda: None); self._running = True
        outer = tk.Frame(self, bg=Theme.BG); outer.pack(fill="both", expand=True, padx=22, pady=20)
        row = tk.Frame(outer, bg=Theme.BG); row.pack(fill="x")
        self._dot = tk.Canvas(row, width=14, height=14, bg=Theme.BG, highlightthickness=0, bd=0)
        self._dot.pack(side="left", padx=(0, 10))
        self._dot_id = self._dot.create_oval(2, 2, 12, 12, fill=Theme.ACCENT, outline="")
        self._var = tk.StringVar(value=message)
        tk.Label(row, textvariable=self._var, bg=Theme.BG, fg=Theme.TEXT,
                 font=("Segoe UI Semibold", 10), anchor="w").pack(side="left", fill="x", expand=True)
        bw = tk.Frame(outer, bg=Theme.CARD); bw.pack(fill="x", pady=(14, 0))
        self._bar = tk.Canvas(bw, height=10, bg=Theme.CARD, highlightthickness=0, bd=0)
        self._bar.pack(fill="x", padx=3, pady=3)
        self._progress = 0.0
        self._bar.bind("<Configure>", lambda e: self._draw())
        self._lbl = tk.Label(outer, text="0%", bg=Theme.BG, fg=Theme.SUBTEXT, font=("Segoe UI", 9))
        self._lbl.pack(anchor="e", pady=(6, 0))
        self.update_idletasks()
        sw, sh = self.winfo_screenwidth(), self.winfo_screenheight()
        self.geometry(f"440x160+{(sw-440)//2}+{(sh-160)//2}"); self.update()

    def _draw(self):
        w = self._bar.winfo_width()
        if w < 4: return
        pct = max(0.0, min(100.0, self._progress)) / 100
        self._bar.delete("all")
        self._bar.create_rectangle(0, 0, w, 10, fill="#2a2a3f", outline="")
        fw = int(w*pct)
        if fw > 0:
            self._bar.create_rectangle(0, 0, fw, 10, fill=Theme.ACCENT, outline="")
            self._bar.create_rectangle(0, 0, fw, 5, fill=lighten(Theme.ACCENT, 0.15), outline="")

    def update_status(self, msg, progress=None):
        if not self._running: return
        try:
            self._var.set(msg)
            if progress is not None:
                self._progress = progress; self._lbl.config(text=f"{int(progress)}%"); self._draw()
            self.update_idletasks()
        except tk.TclError: pass

    def close(self):
        self._running = False
        try: self.grab_release(); self.destroy()
        except tk.TclError: pass


class TextInputDialog(tk.Toplevel):
    def __init__(self, parent, title, prompt, initial=""):
        super().__init__(parent)
        self.title(title); self.configure(bg=Theme.BG)
        self.transient(parent); self.grab_set(); self.resizable(False, False)
        self.result = None
        body = tk.Frame(self, bg=Theme.BG); body.pack(fill="both", expand=True, padx=24, pady=20)
        tk.Label(body, text=prompt, bg=Theme.BG, fg=Theme.TEXT, font=("Segoe UI", 10),
                 anchor="w", justify="left", wraplength=380).pack(fill="x", pady=(0, 10))
        self.var = tk.StringVar(value=initial)
        e = ttk.Entry(body, textvariable=self.var, width=36)
        e.pack(fill="x"); e.focus_set(); e.select_range(0, "end")
        row = tk.Frame(body, bg=Theme.BG); row.pack(fill="x", pady=(16, 0))
        RoundedButton(row, "Cancel", self._cancel, kind="ghost", bg=Theme.BG).pack(side="right", padx=(8, 0))
        RoundedButton(row, "OK", self._ok, kind="accent", bg=Theme.BG).pack(side="right")
        e.bind("<Return>", lambda _e: self._ok())
        e.bind("<Escape>", lambda _e: self._cancel())
        self.update_idletasks()
        sw, sh = self.winfo_screenwidth(), self.winfo_screenheight()
        w = max(420, self.winfo_reqwidth()); h = self.winfo_reqheight()
        self.geometry(f"{w}x{h}+{(sw-w)//2}+{(sh-h)//2}")
        self.protocol("WM_DELETE_WINDOW", self._cancel)

    def _ok(self): self.result = self.var.get(); self.destroy()
    def _cancel(self): self.result = None; self.destroy()


def ask_text(parent, title, prompt, initial=""):
    dlg = TextInputDialog(parent, title, prompt, initial)
    parent.wait_window(dlg); return dlg.result


# ============================================================
#  MAIN APP
# ============================================================
APP_TITLE = "GTA SA · TXD Texture Studio  ·  V16 Performance Edition"
APP_VERSION = "16"
APP_DIR = (Path(sys.executable).resolve().parent if getattr(sys, "frozen", False)
           else Path(__file__).resolve().parent)
BACKUP_DIR = APP_DIR / "backups"
EXPORT_DIR = APP_DIR / "TXD_Exports"
INI_FILENAME = "txd_texture_studio_v16.ini"
INI_PATH = APP_DIR / INI_FILENAME
APP_LOG_PATH = APP_DIR / "applog.log"
REPLACE_LOG_PATH = APP_DIR / "replace_file.log"
OPERATIONS_LOG_PATH = APP_DIR / "operations.log"
EXPORT_LOG_PATH = APP_DIR / "exported_files.log"


def log_app(level, message):
    try:
        now = datetime.now()
        hour12 = now.hour % 12 or 12
        ampm = "a.m." if now.hour < 12 else "p.m."
        ts = f"{now.strftime('%Y-%m-%d')} {hour12:02d}:{now.minute:02d}:{now.second:02d} {ampm}"
        with open(APP_LOG_PATH, "a", encoding="utf-8") as f:
            f.write(f"[{ts}] [{level}] {message}\n")
    except Exception: pass


def log_exception(ctx): log_app("ERROR", f"{ctx}\n{traceback.format_exc()}")


class TXDStudioApp:
    PREVIEW_SIZE = (160, 160)
    COMPACT_PREVIEW_SIZE = (110, 110)

    def __init__(self, root):
        if Image is None:
            messagebox.showerror("Pillow අවශ්‍යයි",
                "මෙම app එකට Pillow package එක අවශ්‍යයි.\n\nRun: python -m pip install Pillow")
            raise SystemExit(1)
        self.root = root
        self.root.title(APP_TITLE)
        self.root.geometry("1300x900"); self.root.minsize(1050, 720)
        self.root.configure(bg=Theme.BG)
        self.entries = []; self.current_index = None
        self._photo_refs = []; self.view_mode = "split"
        self.edit_mode = False; self._open_viewers = {}
        self._closing = False
        self._background_job_active = False
        self._background_job_thread = None
        self._background_job_poll_id = None
        self._gallery_generation = 0
        self._gallery_queue = queue.Queue(maxsize=16)
        self._gallery_poll_id = None
        self._config = self._load_config()
        self._sweep_orphans(); self._setup_style(); self._ensure_dirs(); self._build_ui()
        self._attach_settings_traces()
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)
        log_app("INFO", f"App started (v{APP_VERSION})")
        self.root.bind_all("<MouseWheel>", self._on_mousewheel)

    def _sweep_orphans(self):
        try:
            if not APP_DIR.exists(): return
            for c in APP_DIR.iterdir():
                if c.is_dir() and (c.name.startswith("txd_") or c.name.startswith("edit_")):
                    shutil.rmtree(c, ignore_errors=True)
        except Exception: pass

    def _on_close(self):
        if self._background_job_active:
            messagebox.showwarning(
                "Operation in progress",
                "Please let the current file/texture operation finish before closing the application.",
                parent=self.root)
            return
        unsaved = [e["name"] for e in self.entries if e.get("is_modified")]
        if unsaved:
            if not messagebox.askyesno(
                    "Unsaved changes",
                    f"{len(unsaved)} TXD file(s) have unsaved changes:\n\n" +
                    "\n".join(f"  • {n}" for n in unsaved[:10]) +
                    ("\n  …" if len(unsaved) > 10 else "") +
                    "\n\nClose anyway?", parent=self.root):
                return
        for w in list(self._open_viewers.values()):
            try: w.destroy()
            except Exception: pass
        self._open_viewers.clear()
        self._cancel_gallery_render()
        self._save_config()
        self._closing = True
        try: self.root.destroy()
        except Exception: pass

    def _ensure_dirs(self):
        for d in (BACKUP_DIR, EXPORT_DIR):
            try: d.mkdir(parents=True, exist_ok=True)
            except Exception as exc: log_app("ERROR", f"{d}: {exc}")
        for p in (APP_LOG_PATH, REPLACE_LOG_PATH, OPERATIONS_LOG_PATH, EXPORT_LOG_PATH):
            try: p.touch(exist_ok=True)
            except Exception: pass

    def _setup_style(self):
        style = ttk.Style(self.root)
        try: style.theme_use("clam")
        except tk.TclError: pass
        T = Theme
        edge = dict(bordercolor=T.BORDER, lightcolor=T.BORDER, darkcolor=T.BORDER)
        edge_f = dict(bordercolor=[("focus", T.ACCENT)], lightcolor=[("focus", T.ACCENT)],
                      darkcolor=[("focus", T.ACCENT)])
        style.configure(".", background=T.BG, foreground=T.TEXT, fieldbackground=T.INPUT,
                        font=("Segoe UI", 10), borderwidth=0, focuscolor=T.ACCENT)
        style.configure("TFrame", background=T.BG)
        style.configure("TLabel", background=T.BG, foreground=T.TEXT)
        style.configure("Heading.TLabel", background=T.BG, foreground=T.TEXT, font=("Segoe UI Semibold", 10))
        style.configure("TEntry", fieldbackground=T.INPUT, foreground=T.TEXT, insertcolor=T.TEXT,
                        padding=(8, 6), borderwidth=1, **edge)
        style.map("TEntry", **edge_f)
        try:
            style.layout("Vertical.TScrollbar", [("Vertical.Scrollbar.trough", {"sticky": "ns", "children": [
                ("Vertical.Scrollbar.thumb", {"expand": "1", "sticky": "nswe"})]})])
        except tk.TclError: pass
        for name in ("Vertical.TScrollbar",):
            style.configure(name, troughcolor=T.BG, background="#2c2c44", bordercolor=T.BG,
                            lightcolor="#2c2c44", darkcolor="#2c2c44", arrowsize=10,
                            gripcount=0, borderwidth=0)
            style.map(name, background=[("pressed", T.ACCENT), ("active", T.BORDER_HI)],
                      lightcolor=[("pressed", T.ACCENT), ("active", T.BORDER_HI)],
                      darkcolor=[("pressed", T.ACCENT), ("active", T.BORDER_HI)])
        style.configure("Sash", sashthickness=10, gripcount=0, background=T.BG,
                        bordercolor=T.BG, lightcolor=T.BG, darkcolor=T.BG)

    def _build_ui(self):
        self._build_header()
        self._build_settings()
        self._build_statusbar()
        self._build_content()

    # ---------- Export settings / INI ----------
    def _load_config(self):
        defaults = {
            "format": "png",
            "folder": str(EXPORT_DIR),
            "random_rename": "true",
            "mode": "auto",
            "enable_log": "true",
        }
        cfg = configparser.ConfigParser(interpolation=None)
        if INI_PATH.exists():
            try:
                cfg.read(INI_PATH, encoding="utf-8")
            except Exception:
                log_exception(f"Failed to read settings: {INI_PATH}")
                cfg = configparser.ConfigParser(interpolation=None)
        if "export" not in cfg:
            cfg["export"] = defaults.copy()
        else:
            for key, value in defaults.items():
                if key not in cfg["export"]:
                    cfg["export"][key] = value
        section = cfg["export"]
        if section.get("format", "png").lower() not in ("png", "dds"):
            section["format"] = "png"
        if section.get("mode", "auto").lower() not in ("auto", "manual"):
            section["mode"] = "auto"
        if not section.get("folder", "").strip():
            section["folder"] = str(EXPORT_DIR)
        else:
            try:
                saved_folder = Path(section.get("folder", "")).expanduser()
                if not saved_folder.is_absolute():
                    section["folder"] = str((APP_DIR / saved_folder).resolve())
            except (OSError, TypeError, ValueError):
                section["folder"] = str(EXPORT_DIR)
        try:
            tmp = INI_PATH.with_suffix(INI_PATH.suffix + ".tmp")
            with open(tmp, "w", encoding="utf-8") as f:
                cfg.write(f)
            os.replace(tmp, INI_PATH)
        except Exception:
            log_exception(f"Failed to create/update settings: {INI_PATH}")
        return cfg

    def _save_config(self, *_):
        if not hasattr(self, "format_var"):
            return
        section = self._config["export"]
        section["format"] = self.format_var.get().lower()
        section["folder"] = self.folder_var.get().strip()
        section["random_rename"] = "true" if self.random_rename_var.get() else "false"
        section["mode"] = self.mode_var.get().lower()
        section["enable_log"] = "true" if self.enable_log_var.get() else "false"
        try:
            tmp = INI_PATH.with_suffix(INI_PATH.suffix + ".tmp")
            with open(tmp, "w", encoding="utf-8") as f:
                self._config.write(f)
            os.replace(tmp, INI_PATH)
        except Exception:
            log_exception("Failed to save TXD Studio settings")

    def _attach_settings_traces(self):
        self.format_var.trace_add("write", self._save_config)
        self.folder_var.trace_add("write", self._save_config)
        self.mode_var.trace_add("write", self._save_config)

    def _build_settings(self):
        section = self._config["export"]
        self.format_var = tk.StringVar(value=section.get("format", "png").lower())
        self.folder_var = tk.StringVar(value=section.get("folder", str(EXPORT_DIR)))
        self.random_rename_var = tk.BooleanVar(
            value=section.get("random_rename", "true").lower() in ("1", "true", "yes", "on"))
        self.mode_var = tk.StringVar(
            value="Manual" if section.get("mode", "auto").lower() == "manual" else "Auto")
        self.enable_log_var = tk.BooleanVar(
            value=section.get("enable_log", "true").lower() in ("1", "true", "yes", "on"))

        panel = RoundedFrame(self.root, fill=Theme.SECTION, outer=Theme.BG,
                             border=Theme.BORDER, radius=13, pad=10)
        panel.pack(fill="x", padx=20, pady=(8, 2))
        body = panel.body
        top = tk.Frame(body, bg=Theme.SECTION); top.pack(fill="x")
        tk.Label(top, text="⚙  Export Settings", bg=Theme.SECTION, fg=Theme.ACCENT,
                 font=("Segoe UI Semibold", 9)).pack(side="left", padx=(2, 12))
        ttk.Label(top, text="Format", style="TLabel").pack(side="left", padx=(0, 5))
        ttk.Combobox(top, textvariable=self.format_var, values=("png", "dds"),
                     width=6, state="readonly").pack(side="left", padx=(0, 12))
        ttk.Label(top, text="Mode", style="TLabel").pack(side="left", padx=(0, 5))
        ttk.Combobox(top, textvariable=self.mode_var, values=("Auto", "Manual"),
                     width=8, state="readonly").pack(side="left", padx=(0, 12))
        ttk.Checkbutton(top, text="Random rename", variable=self.random_rename_var,
                        command=self._save_config).pack(side="left", padx=(0, 10))
        ttk.Checkbutton(top, text="Export log", variable=self.enable_log_var,
                        command=self._save_config).pack(side="left")

        second = tk.Frame(body, bg=Theme.SECTION); second.pack(fill="x", pady=(8, 0))
        tk.Label(second, text="Folder", bg=Theme.SECTION, fg=Theme.SUBTEXT,
                 font=("Segoe UI", 9)).pack(side="left", padx=(2, 6))
        ttk.Entry(second, textvariable=self.folder_var).pack(side="left", fill="x", expand=True, padx=(0, 7))
        RoundedButton(second, "Browse…", self._browse_export_folder, kind="ghost",
                      bg=Theme.SECTION, padx=11, pady=5).pack(side="left", padx=(0, 6))
        RoundedButton(second, "📁 Open", self._open_export_folder, kind="ghost",
                      bg=Theme.SECTION, padx=11, pady=5).pack(side="left", padx=(0, 10))
        for label, command in (("Export Log", self._open_export_log),
                               ("Replace Log", self._open_replace_log),
                               ("Backup Folder", self._open_backup_folder),
                               ("App Log", self._open_app_log)):
            RoundedButton(second, label, command, kind="ghost", bg=Theme.SECTION,
                          padx=9, pady=5).pack(side="left", padx=(0, 5))

    def _browse_export_folder(self):
        current = self.folder_var.get().strip() or str(EXPORT_DIR)
        folder = filedialog.askdirectory(title="Choose TXD export folder", initialdir=current)
        if folder:
            self.folder_var.set(folder)
            self._save_config()

    def _open_path(self, path):
        target = Path(path)
        try:
            if target.is_dir():
                target.mkdir(parents=True, exist_ok=True)
            elif not target.exists():
                target.parent.mkdir(parents=True, exist_ok=True)
                target.touch()
            if hasattr(os, "startfile"):
                os.startfile(str(target))
            elif sys.platform == "darwin":
                subprocess.Popen(["open", str(target)])
            else:
                subprocess.Popen(["xdg-open", str(target)])
        except Exception as exc:
            messagebox.showerror("Open failed", f"Cannot open:\n{target}\n\n{exc}", parent=self.root)

    def _open_export_folder(self):
        self._open_path(Path(self.folder_var.get().strip() or str(EXPORT_DIR)))

    def _open_backup_folder(self):
        self._open_path(BACKUP_DIR)

    def _open_export_log(self):
        self._open_path(EXPORT_LOG_PATH)

    def _open_replace_log(self):
        self._open_path(REPLACE_LOG_PATH)

    def _open_app_log(self):
        self._open_path(APP_LOG_PATH)

    def _build_header(self):
        header = tk.Frame(self.root, bg=Theme.SURFACE); header.pack(fill="x")
        inner = tk.Frame(header, bg=Theme.SURFACE); inner.pack(fill="x", padx=20, pady=14)
        title = tk.Frame(inner, bg=Theme.SURFACE); title.pack(side="left")
        PillLabel(title, "TXD", fg=Theme.ON_ACCENT,
                  fill=("h", Theme.ACCENT, Theme.VIOLET), outer=Theme.SURFACE,
                  font=("Segoe UI Semibold", 10), padx=13, pady=7).pack(side="left", padx=(0, 12))
        col = tk.Frame(title, bg=Theme.SURFACE); col.pack(side="left")
        tk.Label(col, text="GTA SA · TXD Texture Studio", bg=Theme.SURFACE, fg=Theme.TEXT,
                 font=("Segoe UI Semibold", 16)).pack(anchor="w")
        tk.Label(col, text=f"In-place edit  ·  auto-backup  ·  v{APP_VERSION}",
                 bg=Theme.SURFACE, fg=Theme.SUBTEXT, font=("Segoe UI", 9)).pack(anchor="w")

        bf = tk.Frame(inner, bg=Theme.SURFACE); bf.pack(side="right")
        RoundedButton(bf, "📂  Choose TXD Files", self.choose_files, kind="accent",
                      font=("Segoe UI Semibold", 10), padx=18, pady=9, radius=11,
                      bg=Theme.SURFACE).pack(side="left", padx=4)
        RoundedButton(bf, "🧹  Clear All", self.clear_all, kind="danger",
                      font=("Segoe UI Semibold", 10), padx=18, pady=9, radius=11,
                      bg=Theme.SURFACE).pack(side="left", padx=4)

        self.view_switch = SegmentedControl(inner,
            [("📋  Split", "split"), ("🃏  Cards", "cards")],
            self.view_mode, self._switch_view, bg=Theme.SURFACE)
        self.view_switch.pack(side="right", padx=(0, 14))
        self.mode_toggle = SegmentedControl(inner,
            [("👁  View", "view"), ("✏  Edit", "edit")],
            "view", self._on_mode_switch, bg=Theme.SURFACE)
        self.mode_toggle.pack(side="right", padx=(0, 14))
        tk.Frame(self.root, bg=Theme.BORDER, height=1).pack(fill="x")

    def _build_statusbar(self):
        bar = tk.Frame(self.root, bg=Theme.SURFACE); bar.pack(fill="x", side="bottom")
        tk.Frame(bar, bg=Theme.BORDER, height=1).pack(fill="x")
        inner = tk.Frame(bar, bg=Theme.SURFACE); inner.pack(fill="x", padx=20, pady=7)
        dot = tk.Canvas(inner, width=10, height=10, bg=Theme.SURFACE, highlightthickness=0, bd=0)
        dot.pack(side="left", padx=(0, 10))
        dot.create_oval(1, 1, 9, 9, fill=Theme.ACCENT, outline="")
        self.status = tk.Label(inner, text="Ready · View Mode", bg=Theme.SURFACE,
                                fg=Theme.SUBTEXT, font=("Segoe UI", 9), anchor="w")
        self.status.pack(side="left", fill="x", expand=True)

    def _build_content(self):
        self.content = ttk.Frame(self.root)
        self.content.pack(fill="both", expand=True, padx=20, pady=(12, 12))
        self.split_view = ttk.PanedWindow(self.content, orient="vertical")

        top = ttk.Frame(self.split_view); self.split_view.add(top, weight=1)
        ttk.Label(top, text="Loaded TXD Files", style="Heading.TLabel").pack(anchor="w")
        lc = ttk.Frame(top); lc.pack(fill="both", expand=True, pady=(4, 0))
        self.txd_list_canvas = tk.Canvas(lc, bg=Theme.BG, highlightthickness=0, height=130)
        ls = ttk.Scrollbar(lc, orient="vertical", command=self.txd_list_canvas.yview)
        self.txd_list_canvas.configure(yscrollcommand=ls.set)
        ls.pack(side="right", fill="y", padx=(6, 0))
        self.txd_list_canvas.pack(side="left", fill="both", expand=True)
        self.txd_list_frame = ttk.Frame(self.txd_list_canvas)
        self._txd_list_w = self.txd_list_canvas.create_window((0, 0), window=self.txd_list_frame, anchor="nw")
        self.txd_list_frame.bind("<Configure>",
            lambda e: self.txd_list_canvas.configure(scrollregion=self.txd_list_canvas.bbox("all")))
        self.txd_list_canvas.bind("<Configure>",
            lambda e: self.txd_list_canvas.itemconfig(self._txd_list_w, width=e.width))

        bottom = ttk.Frame(self.split_view); self.split_view.add(bottom, weight=3)
        gh = ttk.Frame(bottom); gh.pack(fill="x", pady=(8, 0))
        self.gallery_label = ttk.Label(gh, text="Select a TXD file to view textures",
                                       style="Heading.TLabel")
        self.gallery_label.pack(side="left", anchor="w")
        self.save_btn = RoundedButton(gh, "💾  Save TXD", self.save_edited,
            kind="accent", font=("Segoe UI Semibold", 9), padx=14, pady=6, radius=9, bg=Theme.BG)
        self.save_btn.pack(side="right", padx=(6, 0))
        self.add_btn = RoundedButton(gh, "➕  Add Texture", self._add_texture_to_current,
            kind="accent", font=("Segoe UI Semibold", 9), padx=14, pady=6, radius=9, bg=Theme.BG)

        gal = ttk.Frame(bottom); gal.pack(fill="both", expand=True)
        self.split_canvas = tk.Canvas(gal, bg=Theme.BG, highlightthickness=0)
        vs = ttk.Scrollbar(gal, orient="vertical", command=self.split_canvas.yview)
        self.split_canvas.configure(yscrollcommand=vs.set)
        vs.pack(side="right", fill="y", padx=(6, 0))
        self.split_canvas.pack(side="left", fill="both", expand=True)
        self.gallery_frame = ttk.Frame(self.split_canvas)
        self._gal_w = self.split_canvas.create_window((0, 0), window=self.gallery_frame, anchor="nw")
        self.gallery_frame.bind("<Configure>",
            lambda e: self.split_canvas.configure(scrollregion=self.split_canvas.bbox("all")))
        self.split_canvas.bind("<Configure>",
            lambda e: self.split_canvas.itemconfig(self._gal_w, width=e.width))

        self.card_view = ttk.Frame(self.content)
        ttk.Label(self.card_view, text="TXD Cards", style="Heading.TLabel").pack(anchor="w")
        cc = ttk.Frame(self.card_view); cc.pack(fill="both", expand=True, pady=(4, 0))
        self.card_canvas = tk.Canvas(cc, bg=Theme.BG, highlightthickness=0)
        cs = ttk.Scrollbar(cc, orient="vertical", command=self.card_canvas.yview)
        self.card_canvas.configure(yscrollcommand=cs.set)
        cs.pack(side="right", fill="y", padx=(6, 0))
        self.card_canvas.pack(side="left", fill="both", expand=True)
        self.cards_frame = ttk.Frame(self.card_canvas)
        self._cards_w = self.card_canvas.create_window((0, 0), window=self.cards_frame, anchor="nw")
        self.cards_frame.bind("<Configure>",
            lambda e: self.card_canvas.configure(scrollregion=self.card_canvas.bbox("all")))
        self.card_canvas.bind("<Configure>",
            lambda e: self.card_canvas.itemconfig(self._cards_w, width=e.width))

        self.split_view.pack(fill="both", expand=True)
        self._render_txd_list()
        self._update_add_btn()

    def _on_mousewheel(self, event):
        w = event.widget
        while w is not None:
            if w is self.split_canvas and self.view_mode == "split":
                self.split_canvas.yview_scroll(int(-event.delta/120), "units"); return "break"
            if w is self.txd_list_canvas and self.view_mode == "split":
                self.txd_list_canvas.yview_scroll(int(-event.delta/120), "units"); return "break"
            if w is self.card_canvas and self.view_mode == "cards":
                self.card_canvas.yview_scroll(int(-event.delta/120), "units"); return "break"
            w = getattr(w, "master", None)
        return None

    # ---------- Background job runner ----------
    def _run_background_job(self, title, message, worker, on_success,
                            error_title="Operation failed"):
        """Run CPU/disk work off the Tk thread; all Tk calls stay on the UI thread."""
        if self._closing:
            return False
        if self._background_job_active:
            messagebox.showwarning(
                "Operation in progress",
                "Another file or texture operation is already running. Please let it finish.",
                parent=self.root)
            return False

        messages = queue.Queue()
        self._background_job_active = True
        self._background_job_progress = ProgressDialog(self.root, title, message)
        self.status.config(text=message)

        def report_status(text, percent=None):
            messages.put(("progress", (text, percent)))

        def run_worker():
            try:
                with _TXD_DATA_LOCK:
                    result = worker(report_status)
                messages.put(("done", result))
            except Exception as exc:
                messages.put(("error", (str(exc), traceback.format_exc())))

        def finish_dialog():
            if self._background_job_progress is not None:
                try:
                    self._background_job_progress.close()
                except Exception:
                    pass
                self._background_job_progress = None
            self._background_job_active = False
            self._background_job_thread = None
            self._background_job_poll_id = None

        def poll():
            if self._closing:
                return
            try:
                while True:
                    kind, payload = messages.get_nowait()
                    if kind == "progress":
                        if self._background_job_progress is not None:
                            self._background_job_progress.update_status(payload[0], payload[1])
                    elif kind == "done":
                        finish_dialog()
                        try:
                            on_success(payload)
                        except Exception as exc:
                            log_exception(f"{title} completion callback")
                            messagebox.showerror(error_title, str(exc), parent=self.root)
                        return
                    elif kind == "error":
                        detail, trace = payload
                        log_app("ERROR", f"{title}: {detail}\n{trace}")
                        finish_dialog()
                        self.status.config(text=f"⚠ {error_title}")
                        messagebox.showerror(error_title, detail, parent=self.root)
                        return
            except queue.Empty:
                pass
            self._background_job_poll_id = self.root.after(35, poll)

        self._background_job_thread = threading.Thread(
            target=run_worker, name="TXD-Background-Worker", daemon=True)
        self._background_job_thread.start()
        self._background_job_poll_id = self.root.after(35, poll)
        return True

    # ---------- Gallery preview worker / incremental UI ----------
    def _cancel_gallery_render(self):
        self._gallery_generation += 1
        if self._gallery_poll_id is not None:
            try: self.root.after_cancel(self._gallery_poll_id)
            except Exception: pass
            self._gallery_poll_id = None
        try:
            while True:
                self._gallery_queue.get_nowait()
        except queue.Empty:
            pass

    def _start_gallery_render(self, tasks):
        self._cancel_gallery_render()
        generation = self._gallery_generation
        if not tasks:
            return

        def put_if_current(item):
            while generation == self._gallery_generation and not self._closing:
                try:
                    self._gallery_queue.put(item, timeout=0.10)
                    return True
                except queue.Full:
                    continue
            return False

        def prepare():
            total = len(tasks)
            for index, task in enumerate(tasks):
                if generation != self._gallery_generation or self._closing:
                    break
                parent, tex, entry, compact, row, col = task
                size = self.COMPACT_PREVIEW_SIZE if compact else self.PREVIEW_SIZE
                fill = Theme.CARD_ALT if compact else Theme.CARD
                radius = 8 if compact else 10
                try:
                    with _TXD_DATA_LOCK:
                        preview = get_cached_texture_preview(tex, size, fill, radius)
                    error = None
                except Exception as exc:
                    preview = Image.new("RGB", size, _rgb(fill))
                    error = str(exc)
                    log_app("WARN", f"Preview failed for {tex.name}: {error}")
                if not put_if_current(("item", (generation, task, preview, error))):
                    return
            put_if_current(("done", (generation, total)))

        threading.Thread(target=prepare, name="TXD-Preview-Worker", daemon=True).start()

        def poll():
            if generation != self._gallery_generation or self._closing:
                return
            processed = 0
            try:
                while processed < 5:
                    kind, payload = self._gallery_queue.get_nowait()
                    if kind == "item":
                        message_generation, task, preview, error = payload
                        if message_generation != generation:
                            processed += 1
                            continue
                        parent, tex, entry, compact, row, col = task
                        if parent.winfo_exists():
                            card = self._make_texture_card(
                                parent, tex, entry, compact=compact, preview_pil=preview)
                            card.grid(row=row, column=col, padx=6 if compact else 8,
                                      pady=6 if compact else 8, sticky="nsew")
                    elif kind == "done":
                        message_generation, total = payload
                        if message_generation != generation:
                            processed += 1
                            continue
                        self._gallery_poll_id = None
                        self.status.config(text=f"Ready · {total} texture preview(s)")
                        return
                    processed += 1
            except queue.Empty:
                pass
            self._gallery_poll_id = self.root.after(25, poll)

        self._gallery_poll_id = self.root.after(20, poll)

    # ---------- View switching (FIXED) ----------
    def _switch_view(self, mode):
        if mode == self.view_mode: return
        self.view_mode = mode
        try: self.view_switch.set(mode)  # <-- THE FIX
        except Exception: pass
        if mode == "split":
            self.card_view.pack_forget()
            self.split_view.pack(fill="both", expand=True)
            if self.current_index is not None:
                self._select_txd(self.current_index)
        else:
            self.split_view.pack_forget()
            self.card_view.pack(fill="both", expand=True)
            self._render_card_view()
        self.status.config(text=f"View: {mode.capitalize()}")

    def _on_mode_switch(self, new_mode):
        prev = self.edit_mode
        if new_mode == "edit" and not prev:
            if not messagebox.askyesno(
                    "Enter Edit Mode",
                    "Edit Mode enables:\n"
                    "• Replace / Add / Rename / Delete textures\n"
                    "• Original pixel format, mipmap count and header preserved\n\n"
                    "Saving overwrites the original TXD. A dated backup is\n"
                    "created automatically in the 'backups' folder.\n\n"
                    "Continue?", parent=self.root):
                try: self.mode_toggle.set("view")
                except Exception: pass
                return
            self.edit_mode = True
        elif new_mode == "view" and prev:
            self.edit_mode = False
        else: return
        try: self.mode_toggle.set(new_mode)
        except Exception: pass
        self._rerender_all()
        self.status.config(text=f"Mode: {'Edit' if self.edit_mode else 'View'}")

    def _rerender_all(self):
        self._render_txd_list()
        if self.view_mode == "cards":
            self._render_card_view()
        elif self.current_index is not None and 0 <= self.current_index < len(self.entries):
            self._render_gallery(self.entries[self.current_index])
        self._update_add_btn()

    def _update_add_btn(self):
        entry = self._current_entry()
        if entry and self.edit_mode: self.add_btn.pack(side="right", padx=(6, 0))
        else: self.add_btn.pack_forget()

    def _current_entry(self):
        if self.current_index is not None and 0 <= self.current_index < len(self.entries):
            return self.entries[self.current_index]
        return None

    # ---------- Load ----------
    def choose_files(self):
        paths = filedialog.askopenfilenames(
            title="Select GTA SA .txd files",
            filetypes=[("TXD Texture Dictionary", "*.txd"), ("All Files", "*.*")])
        if not paths:
            return
        new_paths = []
        existing_paths = {e["path"].resolve() for e in self.entries}
        for raw in paths:
            path = Path(raw).resolve()
            if path not in existing_paths:
                new_paths.append(path)
                existing_paths.add(path)
        self._load_txd_paths(new_paths)

    def _load_txd_paths(self, paths):
        if not paths:
            return
        def work(update):
            loaded, errors = [], []
            total = len(paths)
            for i, path in enumerate(paths, 1):
                update(f"Parsing {path.name} ({i}/{total})...", int((i - 1) / total * 90))
                try:
                    doc = TXDDocument.from_file(str(path))
                    entry = {"name": path.name, "path": path, "doc": doc,
                             "textures": doc.textures, "is_modified": False,
                             "original_bytes": path.stat().st_size,
                             "backed_up_this_session": False}
                    loaded.append(entry)
                except Exception as exc:
                    errors.append((path.name, str(exc)))
                    log_exception(f"Load failed: {path.name}")
            update("Finishing TXD loading...", 95)
            return loaded, errors

        def done(result):
            loaded, errors = result
            self.entries.extend(loaded)
            self._render_txd_list()
            self._auto_select()
            if self.view_mode == "cards":
                self._render_card_view()
            if loaded:
                self.status.config(text=f"Loaded {len(loaded)} TXD file(s)")
            if errors:
                details = "\n\n".join(f"{name}: {err}" for name, err in errors[:8])
                messagebox.showwarning("Some TXD files could not be loaded", details, parent=self.root)

        self._run_background_job(
            "Loading TXD Files", f"Preparing {len(paths)} TXD file(s)...",
            work, done, error_title="Load failed")

    def _load_txd(self, path):
        self._load_txd_paths([Path(path).resolve()])

    def _auto_select(self):
        if self.entries and self.current_index is None: self._select_txd(0)
        elif self.current_index is not None and self.current_index < len(self.entries):
            self._select_txd(self.current_index)

    # ---------- TXD list ----------
    def _render_txd_list(self):
        for w in self.txd_list_frame.winfo_children(): w.destroy()
        if not self.entries:
            zone = RoundedFrame(self.txd_list_frame, fill=Theme.SECTION, outer=Theme.BG,
                                border=Theme.BORDER_HI, radius=14)
            zone.pack(fill="x", pady=4, padx=2)
            tk.Label(zone.body, text="📥", bg=Theme.SECTION, fg=Theme.ACCENT,
                     font=("Segoe UI", 24)).pack(pady=(16, 2))
            tk.Label(zone.body, text="Drop .txd files here or use 'Choose TXD Files'",
                     bg=Theme.SECTION, fg=Theme.SUBTEXT, font=("Segoe UI", 10)).pack(pady=(0, 18))
            return
        for idx, entry in enumerate(self.entries):
            is_sel = (idx == self.current_index)
            row_bg = Theme.CARD_HI if is_sel else Theme.CARD
            wrap = RoundedFrame(self.txd_list_frame, fill=row_bg, outer=Theme.BG,
                                border=Theme.ACCENT if is_sel else Theme.BORDER, radius=11)
            wrap.pack(fill="x", pady=3, padx=2)
            wrap.hover_border(Theme.ACCENT if is_sel else Theme.BORDER,
                              Theme.ACCENT_HOVER if is_sel else Theme.BORDER_HI)
            row = wrap.body
            if entry["is_modified"]:
                PillLabel(row, "✓", fg=Theme.ON_ACCENT, fill=Theme.GREEN, outer=row_bg,
                          font=("Segoe UI", 10, "bold"), padx=9, pady=2
                          ).pack(side="left", padx=(8, 0), pady=6)
            clickables = []
            if entry["is_modified"]:
                p = PillLabel(row, "UNSAVED", fg=Theme.PEACH, outer=row_bg)
                p.pack(side="right", padx=(0, 8)); clickables.append(p)
            p = PillLabel(row, f"{len(entry['textures'])} textures", fg=Theme.SUBTEXT,
                          fill=mix(row_bg, "#ffffff", 0.07), outer=row_bg,
                          font=("Segoe UI", 8), padx=10)
            p.pack(side="right", padx=(0, 10)); clickables.append(p)
            name_lbl = tk.Label(row, text=entry["name"], bg=row_bg, fg=Theme.TEXT,
                                font=("Segoe UI Semibold", 10), anchor="w",
                                cursor="hand2", padx=10, pady=7)
            name_lbl.pack(side="left", fill="x", expand=True)
            cb = lambda e, i=idx: self._select_txd(i)
            name_lbl.bind("<Button-1>", cb)
            wrap.bind_surface("<Button-1>", cb)
            for p in clickables: p.bind("<Button-1>", cb)

    def _select_txd(self, idx):
        if idx < 0 or idx >= len(self.entries): return
        self.current_index = idx
        self._render_txd_list()
        entry = self.entries[idx]
        suffix = "  [UNSAVED]" if entry["is_modified"] else ""
        self.gallery_label.config(
            text=f"Textures in  {entry['name']}  ({len(entry['textures'])}){suffix}")
        if self.view_mode == "split":
            self._render_gallery(entry)
        self._update_add_btn()

    def _render_gallery(self, entry):
        self._cancel_gallery_render()
        for w in self.gallery_frame.winfo_children():
            w.destroy()
        self._photo_refs.clear()
        cols = 4
        tasks = []
        for i, tex in enumerate(entry["textures"]):
            row, col = divmod(i, cols)
            self.gallery_frame.columnconfigure(col, weight=1)
            tasks.append((self.gallery_frame, tex, entry, False, row, col))
        if tasks:
            self.status.config(text=f"Preparing texture previews… 0/{len(tasks)}")
            self._start_gallery_render(tasks)

    def _render_card_view(self):
        self._cancel_gallery_render()
        for w in self.cards_frame.winfo_children():
            w.destroy()
        self._photo_refs.clear()
        if not self.entries:
            e = tk.Frame(self.cards_frame, bg=Theme.BG); e.pack(fill="x", pady=50)
            tk.Label(e, text="🗂", bg=Theme.BG, fg=Theme.BORDER_HI, font=("Segoe UI", 44)).pack()
            tk.Label(e, text="No TXD files loaded", bg=Theme.BG, fg=Theme.TEXT,
                     font=("Segoe UI Semibold", 13)).pack(pady=(8, 2))
            return
        tasks = []
        for entry in self.entries:
            body = self._make_txd_card(entry)
            for i, tex in enumerate(entry["textures"]):
                row, col = divmod(i, 5)
                body.columnconfigure(col, weight=1)
                tasks.append((body, tex, entry, True, row, col))
        if tasks:
            self.status.config(text=f"Preparing card previews… 0/{len(tasks)}")
            self._start_gallery_render(tasks)

    def _make_txd_card(self, entry):
        wrap = RoundedFrame(self.cards_frame, fill=Theme.CARD, outer=Theme.BG,
                            border=Theme.BORDER, radius=16)
        wrap.pack(fill="x", pady=(0, 14), padx=2)
        card = wrap.body
        hdr = tk.Frame(card, bg=Theme.CARD); hdr.pack(fill="x", padx=6, pady=(4, 0))
        if entry["is_modified"]:
            PillLabel(hdr, "✓", fg=Theme.ON_ACCENT, fill=Theme.GREEN, outer=Theme.CARD,
                      font=("Segoe UI", 11, "bold"), padx=10, pady=3
                      ).pack(side="left", padx=(6, 0), pady=6)
        tk.Label(hdr, text=f"📦  {entry['name']}", bg=Theme.CARD, fg=Theme.TEXT,
                 font=("Segoe UI Semibold", 12), anchor="w", padx=12, pady=10).pack(side="left")
        if entry["is_modified"]:
            PillLabel(hdr, "UNSAVED", fg=Theme.PEACH, outer=Theme.CARD
                      ).pack(side="right", padx=(0, 8))
        PillLabel(hdr, f"{len(entry['textures'])} textures", fg=Theme.SUBTEXT,
                  fill=mix(Theme.CARD, "#ffffff", 0.07), outer=Theme.CARD,
                  font=("Segoe UI", 8), padx=10).pack(side="right", padx=(0, 8))
        tk.Frame(card, bg=Theme.BORDER, height=1).pack(fill="x", padx=10)
        body = tk.Frame(card, bg=Theme.CARD, padx=8, pady=10); body.pack(fill="both", expand=True)
        return body

    def _make_texture_card(self, parent, tex, entry, compact=False, preview_pil=None):
        preview_size = self.COMPACT_PREVIEW_SIZE if compact else self.PREVIEW_SIZE
        font_name = ("Segoe UI Semibold", 9) if compact else ("Segoe UI Semibold", 10)
        pad = 8 if compact else 10
        can_edit = self.edit_mode
        fill = Theme.CARD_ALT if compact else Theme.CARD
        outer = widget_bg(parent, Theme.BG)
        border = (mix(Theme.BORDER, Theme.GREEN, 0.45)
                  if tex.replacement_struct is not None or tex.is_new else Theme.BORDER)
        wrap = RoundedFrame(parent, fill=fill, outer=outer, border=border,
                            radius=11 if compact else 14)
        wrap.hover_border(border, Theme.ACCENT)
        card = wrap.body; card.configure(padx=pad, pady=pad)
        try:
            prev = preview_pil or get_cached_texture_preview(
                tex, preview_size, fill, radius=8 if compact else 10)
        except Exception:
            prev = Image.new("RGB", preview_size, _rgb(fill))
        photo = ImageTk.PhotoImage(prev); self._photo_refs.append(photo)
        tk.Label(card, image=photo, bg=fill, bd=0).pack()
        tk.Label(card, text=tex.name, bg=fill, fg=Theme.TEXT, font=font_name,
                 wraplength=preview_size[0], justify="center").pack(pady=(8, 0))
        PillLabel(card, tex.format_name, fg=Theme.ACCENT, outer=fill).pack(pady=(6, 0))
        tk.Label(card, text=f"{tex.width}×{tex.height}  ·  Mip: {tex.mipmap_count}",
                 bg=fill, fg=Theme.SUBTEXT, font=("Segoe UI", 8),
                 wraplength=preview_size[0] + 20, justify="center").pack(pady=(3, 2))
        if tex.is_new:
            PillLabel(card, "● ADDED", fg=Theme.PINK, outer=fill).pack(pady=(2, 2))
        elif tex.replacement_struct is not None:
            PillLabel(card, "● REPLACED", fg=Theme.GREEN, outer=fill).pack(pady=(2, 2))
        bf = tk.Frame(card, bg=fill); bf.pack(pady=(6, 0))

        def icon_btn(p, t, k, c):
            return RoundedButton(p, t, c, kind=k, font=("Segoe UI", 10),
                                 width=30, height=26, radius=8, bg=fill)
        def text_btn(p, t, k, c):
            return RoundedButton(p, t, c, kind=k, padx=10, pady=5, radius=9, bg=fill)

        if compact:
            if can_edit:
                r1 = tk.Frame(bf, bg=fill); r1.pack()
                icon_btn(r1, "⬇", "accent", lambda t=tex: self._export_texture(t, entry)).pack(side="left", padx=2)
                icon_btn(r1, "🔄", "replace", lambda t=tex: self._replace_texture(t, entry)).pack(side="left", padx=2)
                r2 = tk.Frame(bf, bg=fill); r2.pack()
                icon_btn(r2, "👁", "ghost", lambda t=tex: self._view_texture(t, entry)).pack(side="left", padx=2)
                icon_btn(r2, "📝", "ghost", lambda t=tex: self._rename_texture(t, entry)).pack(side="left", padx=2)
                icon_btn(r2, "🗑", "danger", lambda t=tex: self._delete_texture(t, entry)).pack(side="left", padx=2)
            else:
                r = tk.Frame(bf, bg=fill); r.pack()
                icon_btn(r, "⬇", "ghost", lambda t=tex: self._export_texture(t, entry)).pack(side="left", padx=2)
                icon_btn(r, "👁", "ghost", lambda t=tex: self._view_texture(t, entry)).pack(side="left", padx=2)
        else:
            bf.grid_columnconfigure(0, weight=1, uniform="tb")
            bf.grid_columnconfigure(1, weight=1, uniform="tb")
            if can_edit:
                text_btn(bf, "⬇ Export", "accent", lambda t=tex: self._export_texture(t, entry)).grid(row=0, column=0, padx=3, pady=3, sticky="ew")
                text_btn(bf, "🔄 Replace", "replace", lambda t=tex: self._replace_texture(t, entry)).grid(row=0, column=1, padx=3, pady=3, sticky="ew")
                text_btn(bf, "👁 View", "ghost", lambda t=tex: self._view_texture(t, entry)).grid(row=1, column=0, padx=3, pady=3, sticky="ew")
                text_btn(bf, "📝 Rename", "ghost", lambda t=tex: self._rename_texture(t, entry)).grid(row=1, column=1, padx=3, pady=3, sticky="ew")
                text_btn(bf, "🗑 Delete", "danger", lambda t=tex: self._delete_texture(t, entry)).grid(row=2, column=0, columnspan=2, padx=3, pady=3, sticky="ew")
            else:
                text_btn(bf, "⬇ Export", "ghost", lambda t=tex: self._export_texture(t, entry)).grid(row=0, column=0, padx=3, pady=3, sticky="ew")
                text_btn(bf, "👁 View", "ghost", lambda t=tex: self._view_texture(t, entry)).grid(row=0, column=1, padx=3, pady=3, sticky="ew")
        return wrap

    def _view_texture(self, tex, entry):
        def work(update):
            update("Decoding texture preview...", 45)
            preview = get_cached_texture_preview(
                tex, (440, 500), Theme.CARD_DARK, 12)
            update("Opening texture viewer...", 90)
            return preview

        def done(prev):
            win = tk.Toplevel(self.root)
            win.title(f"👁 {tex.name}"); win.configure(bg=Theme.BG)
            win.transient(self.root)
            w, h = 1000, 660; sw, sh = win.winfo_screenwidth(), win.winfo_screenheight()
            win.geometry(f"{w}x{h}+{(sw-w)//2}+{(sh-h)//2}")
            main = tk.Frame(win, bg=Theme.BG); main.pack(fill="both", expand=True, padx=14, pady=14)
            left = RoundedFrame(main, fill=Theme.CARD_DARK, outer=Theme.BG,
                                border=Theme.BORDER, radius=16)
            left.pack(side="left", fill="both", expand=True, padx=(0, 8))
            ph = ImageTk.PhotoImage(prev)
            lbl = tk.Label(left.body, image=ph, bg=Theme.CARD_DARK, bd=0); lbl.image = ph
            lbl.pack(expand=True, pady=(16, 8))
            PillLabel(left.body, f"{tex.width} × {tex.height}", fg=Theme.SUBTEXT,
                      outer=Theme.CARD_DARK, font=("Segoe UI", 9), padx=12, pady=3).pack(pady=(0, 16))
            right = RoundedFrame(main, fill=Theme.CARD, outer=Theme.BG,
                                 border=Theme.BORDER, radius=16)
            right.pack(side="left", fill="both", expand=True, padx=(8, 0))
            rb = right.body
            tk.Label(rb, text=f"📄 {tex.name}", bg=Theme.CARD, fg=Theme.TEXT,
                     font=("Segoe UI Semibold", 14), anchor="w", padx=14, pady=12).pack(fill="x")
            tk.Frame(rb, bg=Theme.BORDER, height=1).pack(fill="x", padx=8)
            bar = tk.Frame(rb, bg=Theme.CARD); bar.pack(fill="x", side="bottom", padx=8, pady=8)
            tk.Frame(rb, bg=Theme.BORDER, height=1).pack(fill="x", side="bottom", padx=8)

            def vbtn(label, kind, command):
                return RoundedButton(bar, label, command, kind=kind,
                                     font=("Segoe UI Semibold", 9),
                                     padx=14, pady=7, radius=10, bg=Theme.CARD)
            vbtn("⬇ Export", "accent", lambda: self._export_texture(tex, entry)).pack(side="left", padx=3)
            if self.edit_mode:
                vbtn("🔄 Replace", "replace", lambda: self._replace_texture(tex, entry)).pack(side="left", padx=3)
                vbtn("📝 Rename", "ghost", lambda: self._rename_texture(tex, entry)).pack(side="left", padx=3)
                vbtn("🗑 Delete", "danger", lambda: self._delete_texture(tex, entry)).pack(side="left", padx=3)
            vbtn("Close", "ghost", win.destroy).pack(side="right", padx=3)
            info = tk.Frame(rb, bg=Theme.CARD, padx=14, pady=12); info.pack(fill="both", expand=True)

            def row(label, value):
                r = tk.Frame(info, bg=Theme.CARD); r.pack(fill="x", pady=4)
                tk.Label(r, text=label, bg=Theme.CARD, fg=Theme.SUBTEXT,
                         font=("Segoe UI", 9, "bold"), width=16, anchor="nw").pack(side="left", anchor="n")
                tk.Label(r, text=str(value), bg=Theme.CARD, fg=Theme.TEXT,
                         font=("Segoe UI", 9), anchor="w", justify="left",
                         wraplength=320).pack(side="left", fill="x", expand=True)
            row("Format:", tex.format_name)
            row("Resolution:", f"{tex.width} × {tex.height}")
            row("Mip Levels:", tex.mipmap_count)
            row("Platform:", f"D3D{tex.platform}")
            row("Filter Flags:", f"0x{tex.filter_flags:08X}")
            row("Raster Format:", f"0x{tex.raster_format:04X}")
            if tex.platform == 9:
                row("D3D Format:", f"0x{tex.d3d_format:08X}")
            row("Source TXD:", entry["name"])

        self._run_background_job(
            "Texture Preview", f"Preparing '{tex.name}' preview...",
            work, done, error_title="Preview failed")

    # ---------- Replace ----------
    def _replace_texture(self, tex, entry):
        if not self.edit_mode:
            messagebox.showwarning("View Mode", "Switch to Edit Mode first."); return
        if not tex.can_replace:
            messagebox.showwarning("Read-only format",
                f"{tex.name}\n\n{tex.format_name} replace කරන්න support නෑ.")
            return
        path = filedialog.askopenfilename(title=f"Replace '{tex.name}'",
            filetypes=[("Images", "*.png *.jpg *.jpeg *.bmp *.tga *.webp *.tif *.tiff"),
                       ("All Files", "*.*")])
        if not path:
            return

        def work(update):
            update("Loading replacement image...", 20)
            with Image.open(path) as img:
                new_image = ImageOps.exif_transpose(img).convert("RGBA")
            update("Compressing to original TXD format...", 55)
            entry["doc"].replace(tex, new_image)
            update("Finalizing replacement...", 90)
            return new_image.size

        def done(size):
            entry["is_modified"] = True
            invalidate_texture_preview(tex)
            self._render_txd_list(); self._rerender_all()
            self._write_replace_log(tex, path, entry["path"])
            self.status.config(
                text=f"✅ Replaced '{tex.name}' — kept {tex.format_name}, "
                     f"{tex.mipmap_count} mip(s), {tex.width}×{tex.height}")

        self._run_background_job(
            "Replacing Texture", f"Encoding '{tex.name}'...", work, done,
            error_title="Replace failed")

    # ---------- Add ----------
    def _add_texture_to_current(self):
        entry = self._current_entry()
        if not entry:
            messagebox.showinfo("No selection", "Select a TXD file first."); return
        self._add_texture(entry)

    def _add_texture(self, entry):
        if not self.edit_mode:
            messagebox.showwarning("View Mode", "Switch to Edit Mode first."); return
        paths = filedialog.askopenfilenames(title=f"Add textures to {entry['name']}",
            filetypes=[("Images", "*.png *.jpg *.jpeg *.bmp *.tga *.webp"),
                       ("All Files", "*.*")])
        if not paths:
            return

        # Collect all user decisions on the Tk thread before starting codec work.
        plan = []
        reserved_names = {t.name for t in entry["textures"]}
        for fp in paths:
            name = ask_text(self.root, "Texture name",
                            f"Name for '{Path(fp).name}':", Path(fp).stem)
            if not name:
                continue
            name = name.strip()
            if not name:
                continue
            existing = next((t for t in entry["textures"] if t.name == name), None)
            pending = next((p for p in plan if p["name"] == name), None)
            if pending:
                messagebox.showerror("Duplicate name", f"'{name}' is already queued.", parent=self.root)
                continue
            if existing:
                if not messagebox.askyesno("Name exists",
                        f"'{name}' already exists. Replace it?", parent=self.root):
                    continue
            elif name in reserved_names:
                messagebox.showerror("Name exists", f"'{name}' already exists.", parent=self.root)
                continue
            plan.append({"path": str(fp), "name": name, "existing": existing})
            reserved_names.add(name)

        if not plan:
            return

        def work(update):
            added, errors = 0, []
            total = len(plan)
            for index, item in enumerate(plan, 1):
                fp, name, existing = item["path"], item["name"], item["existing"]
                update(f"Processing {Path(fp).name} ({index}/{total})...", int((index - 1) / total * 90))
                try:
                    with Image.open(fp) as opened:
                        image = ImageOps.exif_transpose(opened).convert("RGBA")
                    if existing is not None:
                        entry["doc"].replace(existing, image)
                        invalidate_texture_preview(existing)
                    else:
                        has_alpha = image.getchannel("A").getextrema()[0] < 255
                        fmt = "DXT5" if has_alpha else "DXT1"
                        tex_info = make_new_texture_info(name, image, fmt, 0)
                        entry["doc"].add_texture(tex_info)
                    added += 1
                except Exception as exc:
                    errors.append(f"{Path(fp).name}: {exc}")
                    log_exception(f"Add texture failed: {fp}")
            update("Finalizing imported textures...", 95)
            return added, errors

        def done(result):
            added, errors = result
            if added:
                entry["is_modified"] = True
                self._render_txd_list(); self._rerender_all()
                self.status.config(text=f"✅ Added/replaced {added} texture(s) in {entry['name']}")
            if errors:
                messagebox.showwarning("Some textures were skipped", "\n\n".join(errors[:8]), parent=self.root)

        self._run_background_job(
            "Adding Textures", f"Preparing {len(plan)} texture(s)...", work, done,
            error_title="Add textures failed")

    # ---------- Rename ----------
    def _rename_texture(self, tex, entry):
        if not self.edit_mode:
            return
        new_name = ask_text(self.root, "Rename texture", "New name:", tex.name)
        if not new_name or new_name == tex.name:
            return
        new_name = new_name.strip()
        if not new_name:
            return
        if any(t.name == new_name and t is not tex for t in entry["textures"]):
            messagebox.showerror("Exists", f"'{new_name}' already exists."); return
        old_name = tex.name

        def work(update):
            update("Updating TXD texture name...", 50)
            entry["doc"].rename_texture(tex, new_name)
            update("Finalizing rename...", 90)
            return old_name, new_name

        def done(result):
            invalidate_texture_preview(tex)
            entry["is_modified"] = True
            self._render_txd_list(); self._rerender_all()
            self.status.config(text=f"✅ Renamed '{result[0]}' → '{result[1]}'")

        self._run_background_job(
            "Rename Texture", f"Renaming '{old_name}'...", work, done,
            error_title="Rename failed")

    def _delete_texture(self, tex, entry):
        if not self.edit_mode:
            return
        if len(entry["textures"]) <= 1:
            messagebox.showwarning("Cannot delete", "A TXD must have at least one texture."); return
        if not messagebox.askyesno("Delete texture",
                f"Delete '{tex.name}' from {entry['name']}?", parent=self.root):
            return
        texture_name = tex.name

        def work(update):
            update("Removing texture from TXD...", 50)
            entry["doc"].remove_texture(tex)
            update("Finalizing delete...", 90)
            return texture_name

        def done(name):
            invalidate_texture_preview(tex)
            entry["is_modified"] = True
            self._render_txd_list(); self._rerender_all()
            self.status.config(text=f"🗑 Deleted '{name}'")

        self._run_background_job(
            "Delete Texture", f"Deleting '{texture_name}'...", work, done,
            error_title="Delete failed")

    # ---------- Export ----------
    def _resolve_export_dest(self, folder, basename, extension):
        dest = folder / f"{basename}{extension}"
        if not self.random_rename_var.get():
            return dest
        while dest.exists():
            suffix = "".join(random.choices("0123456789abcdef", k=6))
            dest = folder / f"{basename}_{suffix}{extension}"
        return dest

    def _export_texture(self, tex, entry):
        mode = self.mode_var.get().lower()
        fmt = self.format_var.get().lower()
        if fmt not in ("png", "dds"):
            fmt = "png"
        extension = f".{fmt}"

        if mode == "manual":
            filetypes = ([ ("PNG Image", "*.png"), ("DDS Texture", "*.dds") ] if fmt == "png"
                         else [("DDS Texture", "*.dds"), ("PNG Image", "*.png")])
            selected = filedialog.asksaveasfilename(
                title=f"Export {tex.name} ({fmt.upper()})",
                initialfile=f"{safe_filename(tex.name)}{extension}",
                defaultextension=extension,
                initialdir=self.folder_var.get().strip() or None,
                filetypes=filetypes)
            if not selected:
                return
            dest = Path(selected)
            if dest.suffix.lower() in (".png", ".dds"):
                fmt = dest.suffix.lower().lstrip(".")
            else:
                dest = dest.with_suffix(f".{fmt}")
        else:
            folder_text = self.folder_var.get().strip()
            if not folder_text:
                messagebox.showerror("No folder", "Please set an export folder first.", parent=self.root)
                return
            folder = Path(folder_text).expanduser()
            try:
                folder.mkdir(parents=True, exist_ok=True)
            except Exception as exc:
                messagebox.showerror("Invalid folder", f"Cannot create:\n{folder}\n\n{exc}", parent=self.root)
                return
            dest = self._resolve_export_dest(folder, safe_filename(tex.name), f".{fmt}")

        # For manual mode, honor the selected target suffix. Avoid leaving a file
        # with a mismatched extension when the user edits the filename.
        if dest.suffix.lower() in (".png", ".dds"):
            fmt = dest.suffix.lower().lstrip(".")
        dest.parent.mkdir(parents=True, exist_ok=True)
        temp_dest = dest.with_name(dest.name + f".{os.getpid()}.tmp")

        def work(update):
            update(f"Exporting {tex.name} as {fmt.upper()}...", 25)
            try:
                if fmt == "dds":
                    payload = texture_to_dds_bytes(tex)
                    with open(temp_dest, "wb") as f:
                        f.write(payload)
                else:
                    image = tex.decode_base()
                    try:
                        image.save(temp_dest, format="PNG")
                    finally:
                        # preview_image can be owned by TextureInfo; do not close it.
                        if image is not tex.preview_image:
                            try: image.close()
                            except Exception: pass
                update("Finalizing export...", 85)
                os.replace(temp_dest, dest)
                update("Export complete", 100)
                return dest
            except Exception:
                try:
                    if temp_dest.exists(): temp_dest.unlink()
                except Exception: pass
                raise

        def done(exported_path):
            log_app("INFO", f"Exported {tex.name} ({fmt.upper()}) → {exported_path}")
            self.status.config(text=f"✅ Exported → {exported_path}")
            self._write_export_log(tex, entry, exported_path, fmt)

        self._run_background_job(
            "Export Texture", f"Exporting '{tex.name}'...", work, done,
            error_title="Export failed")

    def _write_export_log(self, tex, entry, dest_path, fmt):
        if not self.enable_log_var.get():
            return
        line = (f"[{datetime.now().isoformat(timespec='seconds')}] {dest_path.name}\n"
                f"    Saved to   : {dest_path}\n"
                f"    Source TXD : {entry.get('name', 'N/A')}\n"
                f"    Format     : {fmt.upper()} / {tex.format_name}\n"
                f"    Size       : {tex.width}×{tex.height}\n"
                f"    Mip levels : {tex.mipmap_count}\n{'-' * 72}\n")
        try:
            with open(EXPORT_LOG_PATH, "a", encoding="utf-8") as f:
                f.write(line)
        except Exception as exc:
            log_app("ERROR", f"Cannot write export log: {exc}")

    # ---------- SAVE (IN-PLACE + BACKUP) ----------
    def save_edited(self):
        entry = self._current_entry()
        if not entry:
            messagebox.showinfo("No TXD", "Load a TXD first."); return
        if not entry.get("is_modified"):
            messagebox.showinfo("No changes",
                f"'{entry['name']}' has no unsaved changes."); return
        if self._background_job_active:
            messagebox.showwarning("Operation in progress", "Please wait for the current operation.", parent=self.root)
            return

        target_path = entry["path"]
        timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        stem = safe_filename(target_path.stem)
        ext = target_path.suffix or ".txd"
        backup_name = f"{stem}_{timestamp}{ext}"
        backup_path = BACKUP_DIR / backup_name
        n = 1
        while backup_path.exists():
            backup_name = f"{stem}_{timestamp}_{n}{ext}"
            backup_path = BACKUP_DIR / backup_name
            n += 1

        if not messagebox.askyesno(
                "Are you sure?",
                f"Save changes to:\n{target_path}\n\n"
                f"A backup of the current file will be created at:\n{backup_path}\n\n"
                "The original TXD file will be OVERWRITTEN.\n\nContinue?",
                parent=self.root):
            return

        temp = target_path.with_name(target_path.name + f".{os.getpid()}.tmp")

        def work(update):
            update("Building TXD bytes...", 15)
            data = entry["doc"].to_bytes()
            update("Validating rebuilt TXD...", 38)
            checked = TXDDocument(data)
            if len(checked.textures) != len(entry["doc"].textures):
                raise TXDError("Validation: texture count changed.")
            total = max(1, len(entry["doc"].textures))
            for i, orig in enumerate(entry["doc"].textures, 1):
                ver = checked.textures[orig.index]
                if (ver.width, ver.height, ver.mipmap_count,
                    ver.raster_format, ver.platform, ver.compression) != (
                    orig.width, orig.height, orig.mipmap_count,
                    orig.raster_format, orig.platform, orig.compression):
                    raise TXDError(f"Validation: settings changed for '{orig.name}'.")
                if ver.can_decode:
                    ver.decode_base()
                if i % 8 == 0 or i == total:
                    update(f"Validating textures ({i}/{total})...", 40 + int(35 * i / total))

            update("Creating dated backup...", 80)
            shutil.copy2(target_path, backup_path)
            log_app("INFO", f"Backup created: {backup_path}")
            update("Writing temporary TXD...", 88)
            with open(temp, "wb") as f:
                f.write(data)
                f.flush()
                os.fsync(f.fileno())
            # Parse the exact temporary file before replacing the original.
            TXDDocument.from_file(str(temp))
            update("Replacing original TXD atomically...", 96)
            os.replace(temp, target_path)
            return backup_path

        def done(created_backup):
            entry["is_modified"] = False
            entry["backed_up_this_session"] = True
            self._render_txd_list(); self._rerender_all()
            self.status.config(text=f"✅ Saved → {target_path.name}  (backup: {created_backup.name})")
            messagebox.showinfo(
                "Saved",
                f"TXD saved to:\n{target_path}\n\nBackup created:\n{created_backup}",
                parent=self.root)

        def failed_cleanup():
            try:
                if temp.exists(): temp.unlink()
            except Exception: pass

        started = self._run_background_job(
            "Saving TXD", f"Building and validating {target_path.name}...",
            work, done, error_title="Save failed")
        if started:
            # Cleanup is done on the UI thread once the worker has stopped.
            def cleanup_when_idle():
                if self._closing:
                    return
                if not self._background_job_active:
                    failed_cleanup()
                else:
                    self.root.after(250, cleanup_when_idle)
            self.root.after(250, cleanup_when_idle)

    # ---------- Clear ----------
    def clear_all(self):
        if self._background_job_active:
            messagebox.showwarning("Operation in progress", "Please wait for the current operation to finish.", parent=self.root)
            return
        if not self.entries: return
        unsaved = [e["name"] for e in self.entries if e.get("is_modified")]
        msg = "Remove all loaded TXD files?"
        if unsaved:
            msg += f"\n\n⚠ {len(unsaved)} file(s) have UNSAVED changes:\n" + \
                   "\n".join(f"  • {n}" for n in unsaved[:10])
        if not messagebox.askyesno("Clear All", msg, parent=self.root): return
        self._cancel_gallery_render()
        clear_preview_cache()
        self.entries.clear(); self.current_index = None
        self._render_txd_list()
        for w in self.gallery_frame.winfo_children(): w.destroy()
        self._photo_refs.clear()
        self.gallery_label.config(text="Select a TXD file to view textures")
        self._update_add_btn()
        if self.view_mode == "cards": self._render_card_view()
        self.status.config(text="Cleared")

    def _write_replace_log(self, tex, source, txd_path):
        try:
            with open(REPLACE_LOG_PATH, "a", encoding="utf-8") as f:
                f.write(f"{datetime.now().isoformat()} | {tex.name} | {source} | "
                        f"{txd_path} | format={tex.format_name} | "
                        f"res={tex.width}x{tex.height} | mips={tex.mipmap_count}\n")
        except Exception: pass


def main():
    root = tk.Tk()
    TXDStudioApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()