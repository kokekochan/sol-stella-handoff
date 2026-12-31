#!/usr/bin/env python3
"""x86_emitter.py — Direct-to-bytes x86-64 machine-code emitter (untrusted, outside TCB).

Emits strictly canonical x86-64 machine bytes targeting the permitted ISA subset of
verified_native_ai/runtime/x86_byte_decoder.c (caller-saved registers only, no legacy
prefixes, no syscall/int/indirect CF, exact label backpatching for rel8/rel32 jumps).
"""

from __future__ import annotations
import struct
from typing import Dict, List, Optional, Tuple

# System V AMD64 register IDs (caller-saved subset: rax, rcx, rdx, rsi, rdi, r8..r11)
REG_IDS: Dict[str, int] = {
    "rax": 0, "rcx": 1, "rdx": 2, "rbx": 3, "rsp": 4, "rbp": 5, "rsi": 6, "rdi": 7,
    "r8": 8, "r9": 9, "r10": 10, "r11": 11, "r12": 12, "r13": 13, "r14": 14, "r15": 15,
}
CALLER_SAVED = ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"]
ARG_REGS = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]

CC_CODE: Dict[str, int] = {
    "b": 0x2, "ae": 0x3, "e": 0x4, "eq": 0x4, "ne": 0x5, "be": 0x6, "a": 0x7,
    "s": 0x8, "ns": 0x9, "l": 0xC, "lt": 0xC, "ge": 0xD, "le": 0xE, "g": 0xF, "gt": 0xF,
}


def _rex(w: int = 0, r: int = 0, x: int = 0, b: int = 0, force: bool = False) -> bytes:
    val = 0x40 | ((w & 1) << 3) | ((r & 1) << 2) | ((x & 1) << 1) | (b & 1)
    if val != 0x40 or force:
        return bytes([val])
    return b""


def _modrm_reg(reg: int, rm: int) -> bytes:
    return bytes([0xC0 | ((reg & 7) << 3) | (rm & 7)])


def _encode_mem(reg_field: int, base: int, idx: Optional[int] = None,
                scale: int = 1, disp: int = 0) -> Tuple[int, int, bytes]:
    """Return (rex_x, rex_b, modrm+sib+disp bytes) for [base + idx*scale + disp]."""
    assert scale in (1, 2, 4, 8), f"invalid scale {scale}"
    sc_bits = {1: 0, 2: 1, 4: 2, 8: 3}[scale]
    rex_b = (base >> 3) & 1
    rex_x = ((idx >> 3) & 1) if idx is not None else 0

    need_sib = (idx is not None) or ((base & 7) == 4)
    if idx is not None:
        assert idx != 4, "RSP cannot be SIB index"

    # Choose mod & disp encoding
    if disp == 0 and (base & 7) != 5:
        mod = 0
        disp_bytes = b""
    elif -128 <= disp <= 127:
        mod = 1
        disp_bytes = struct.pack("<b", disp)
    else:
        mod = 2
        disp_bytes = struct.pack("<i", disp)

    out = bytearray()
    if need_sib:
        out.append((mod << 6) | ((reg_field & 7) << 3) | 4)
        ix_enc = (idx & 7) if idx is not None else 4
        out.append((sc_bits << 6) | (ix_enc << 3) | (base & 7))
    else:
        out.append((mod << 6) | ((reg_field & 7) << 3) | (base & 7))
    out.extend(disp_bytes)
    return rex_x, rex_b, bytes(out)


class X86Emitter:
    """Single-pass direct-to-bytes x86-64 emitter with forward-label backpatching."""

    def __init__(self) -> None:
        self.buf = bytearray()
        self.labels: Dict[str, int] = {}
        self.fixups: List[Tuple[int, str]] = []  # (pos_of_rel32, label)
        self.insn_count = 0

    def _r(self, name: str) -> int:
        return REG_IDS[name]

    def _emit(self, data: bytes) -> None:
        self.buf.extend(data)
        self.insn_count += 1

    def label(self, name: str) -> None:
        self.labels[name] = len(self.buf)

    def finalize(self) -> bytes:
        for pos, name in self.fixups:
            if name not in self.labels:
                raise ValueError(f"Unresolved label: {name}")
            target = self.labels[name]
            rel = target - (pos + 4)
            self.buf[pos:pos + 4] = struct.pack("<i", rel)
        return bytes(self.buf)

    # --- Control Flow ---
    def nop(self) -> None:
        self._emit(b"\x90")

    def ret(self) -> None:
        self._emit(b"\xC3")

    def jmp(self, lbl: str) -> None:
        self.buf.append(0xE9)
        pos = len(self.buf)
        self.buf.extend(b"\x00\x00\x00\x00")
        self.fixups.append((pos, lbl))
        self.insn_count += 1

    def jcc(self, cc: str, lbl: str) -> None:
        c = CC_CODE[cc]
        self.buf.extend(bytes([0x0F, 0x80 | c]))
        pos = len(self.buf)
        self.buf.extend(b"\x00\x00\x00\x00")
        self.fixups.append((pos, lbl))
        self.insn_count += 1

    # --- Moves & Immediates ---
    def mov(self, dst: str, src: str, w: int = 64) -> None:
        if dst == src and w == 64:
            return
        d, s = self._r(dst), self._r(src)
        rw = 1 if w == 64 else 0
        self._emit(_rex(w=rw, r=(s >> 3), b=(d >> 3)) + b"\x89" + _modrm_reg(s, d))

    def movi(self, dst: str, imm: int, w: int = 64) -> None:
        d = self._r(dst)
        if imm == 0:
            # xor r32, r32 (zero-extends to 64 bits cleanly, 2-3 bytes)
            self._emit(_rex(w=0, r=(d >> 3), b=(d >> 3)) + b"\x31" + _modrm_reg(d, d))
            return
        if w == 32 or (0 <= imm <= 0xFFFFFFFF):
            self._emit(_rex(w=0, b=(d >> 3)) + bytes([0xB8 | (d & 7)]) + struct.pack("<I", imm & 0xFFFFFFFF))
        elif -0x80000000 <= imm <= 0x7FFFFFFF:
            self._emit(_rex(w=1, b=(d >> 3)) + b"\xC7" + _modrm_reg(0, d) + struct.pack("<i", imm))
        else:
            self._emit(_rex(w=1, b=(d >> 3)) + bytes([0xB8 | (d & 7)]) + struct.pack("<q", imm))

    # --- ALU Register-Register ---
    def _alu_rr(self, opcode: int, dst: str, src: str, w: int = 64) -> None:
        d, s = self._r(dst), self._r(src)
        rw = 1 if w == 64 else 0
        self._emit(_rex(w=rw, r=(s >> 3), b=(d >> 3)) + bytes([opcode]) + _modrm_reg(s, d))

    def add(self, dst: str, src: str, w: int = 64) -> None:
        self._alu_rr(0x01, dst, src, w)

    def sub(self, dst: str, src: str, w: int = 64) -> None:
        self._alu_rr(0x29, dst, src, w)

    def xor(self, dst: str, src: str, w: int = 64) -> None:
        self._alu_rr(0x31, dst, src, w)

    def and_(self, dst: str, src: str, w: int = 64) -> None:
        self._alu_rr(0x21, dst, src, w)

    def or_(self, dst: str, src: str, w: int = 64) -> None:
        self._alu_rr(0x09, dst, src, w)

    def cmp(self, lhs: str, rhs: str, w: int = 64) -> None:
        # AT&T: cmp rhs, lhs => Intel: cmp lhs, rhs => 0x39 /r with r/m=lhs, reg=rhs
        self._alu_rr(0x39, lhs, rhs, w)

    def test(self, lhs: str, rhs: str, w: int = 64) -> None:
        self._alu_rr(0x85, lhs, rhs, w)

    # --- ALU Immediate ---
    def _alu_imm(self, subop: int, dst: str, imm: int, w: int = 64) -> None:
        d = self._r(dst)
        rw = 1 if w == 64 else 0
        if -128 <= imm <= 127:
            self._emit(_rex(w=rw, b=(d >> 3)) + b"\x83" + _modrm_reg(subop, d) + struct.pack("<b", imm))
        elif -0x80000000 <= imm <= 0x7FFFFFFF:
            self._emit(_rex(w=rw, b=(d >> 3)) + b"\x81" + _modrm_reg(subop, d) + struct.pack("<i", imm))
        else:
            raise ValueError(f"Immediate {imm} out of int32 range for ALU imm")

    def addi(self, dst: str, imm: int, w: int = 64) -> None:
        self._alu_imm(0, dst, imm, w)

    def subi(self, dst: str, imm: int, w: int = 64) -> None:
        self._alu_imm(5, dst, imm, w)

    def andi(self, dst: str, imm: int, w: int = 64) -> None:
        self._alu_imm(4, dst, imm, w)

    def ori(self, dst: str, imm: int, w: int = 64) -> None:
        self._alu_imm(1, dst, imm, w)

    def xori(self, dst: str, imm: int, w: int = 64) -> None:
        self._alu_imm(6, dst, imm, w)

    def cmpi(self, lhs: str, imm: int, w: int = 64) -> None:
        self._alu_imm(7, lhs, imm, w)

    def inc(self, dst: str, w: int = 64) -> None:
        d = self._r(dst)
        rw = 1 if w == 64 else 0
        self._emit(_rex(w=rw, b=(d >> 3)) + b"\xFF" + _modrm_reg(0, d))

    def dec(self, dst: str, w: int = 64) -> None:
        d = self._r(dst)
        rw = 1 if w == 64 else 0
        self._emit(_rex(w=rw, b=(d >> 3)) + b"\xFF" + _modrm_reg(1, d))

    # --- Multiply & Shift ---
    def imul(self, dst: str, src: str, w: int = 64) -> None:
        d, s = self._r(dst), self._r(src)
        rw = 1 if w == 64 else 0
        self._emit(_rex(w=rw, r=(d >> 3), b=(s >> 3)) + b"\x0F\xAF" + _modrm_reg(d, s))

    def imuli(self, dst: str, src: str, imm: int, w: int = 64) -> None:
        d, s = self._r(dst), self._r(src)
        rw = 1 if w == 64 else 0
        if -128 <= imm <= 127:
            self._emit(_rex(w=rw, r=(d >> 3), b=(s >> 3)) + b"\x6B" + _modrm_reg(d, s) + struct.pack("<b", imm))
        else:
            self._emit(_rex(w=rw, r=(d >> 3), b=(s >> 3)) + b"\x69" + _modrm_reg(d, s) + struct.pack("<i", imm))

    def _shift(self, subop: int, dst: str, cnt: int, w: int = 64) -> None:
        d = self._r(dst)
        rw = 1 if w == 64 else 0
        self._emit(_rex(w=rw, b=(d >> 3)) + b"\xC1" + _modrm_reg(subop, d) + bytes([cnt & 0x3F]))

    def shl(self, dst: str, cnt: int, w: int = 64) -> None:
        self._shift(4, dst, cnt, w)

    def shr(self, dst: str, cnt: int, w: int = 64) -> None:
        self._shift(5, dst, cnt, w)

    def sar(self, dst: str, cnt: int, w: int = 64) -> None:
        self._shift(7, dst, cnt, w)

    # --- CMOV & LEA ---
    def cmov(self, cc: str, dst: str, src: str, w: int = 64) -> None:
        c = CC_CODE[cc]
        d, s = self._r(dst), self._r(src)
        rw = 1 if w == 64 else 0
        self._emit(_rex(w=rw, r=(d >> 3), b=(s >> 3)) + bytes([0x0F, 0x40 | c]) + _modrm_reg(d, s))

    def lea(self, dst: str, base: str, idx: Optional[str] = None,
            scale: int = 1, disp: int = 0, w: int = 64) -> None:
        d = self._r(dst)
        b = self._r(base)
        ix = self._r(idx) if idx is not None else None
        rx, rb, body = _encode_mem(d, b, ix, scale, disp)
        rw = 1 if w == 64 else 0
        self._emit(_rex(w=rw, r=(d >> 3), x=rx, b=rb) + b"\x8D" + body)

    # --- Memory Loads & Stores (1, 2, 4, 8 bytes) ---
    def load(self, dst: str, base: str, idx: Optional[str] = None,
             scale: int = 1, disp: int = 0, width_bytes: int = 8) -> None:
        d = self._r(dst)
        b = self._r(base)
        ix = self._r(idx) if idx is not None else None
        rx, rb, body = _encode_mem(d, b, ix, scale, disp)
        if width_bytes == 1:
            self._emit(_rex(w=0, r=(d >> 3), x=rx, b=rb) + b"\x0F\xB6" + body)
        elif width_bytes == 2:
            self._emit(_rex(w=0, r=(d >> 3), x=rx, b=rb) + b"\x0F\xB7" + body)
        elif width_bytes == 4:
            self._emit(_rex(w=0, r=(d >> 3), x=rx, b=rb) + b"\x8B" + body)
        elif width_bytes == 8:
            self._emit(_rex(w=1, r=(d >> 3), x=rx, b=rb) + b"\x8B" + body)
        else:
            raise ValueError(f"Unsupported load width {width_bytes}")

    def store(self, src: str, base: str, idx: Optional[str] = None,
              scale: int = 1, disp: int = 0, width_bytes: int = 8) -> None:
        s = self._r(src)
        b = self._r(base)
        ix = self._r(idx) if idx is not None else None
        rx, rb, body = _encode_mem(s, b, ix, scale, disp)
        if width_bytes == 1:
            # Force REX when s >= 4 so sil/dil are valid low-byte regs (not ah/dh/bh)
            self._emit(_rex(w=0, r=(s >> 3), x=rx, b=rb, force=(s >= 4)) + b"\x88" + body)
        elif width_bytes == 4:
            self._emit(_rex(w=0, r=(s >> 3), x=rx, b=rb) + b"\x89" + body)
        elif width_bytes == 8:
            self._emit(_rex(w=1, r=(s >> 3), x=rx, b=rb) + b"\x89" + body)
        else:
            raise ValueError(f"Unsupported store width {width_bytes}")
