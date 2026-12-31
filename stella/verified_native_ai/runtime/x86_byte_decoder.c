/* x86_byte_decoder.c — Minimal, 100% Solver-Free Post-Assembly x86-64 Byte Decoder & CFI Lifter.
 * Decodes raw x86-64 machine code directly from immutable (sealed) memory, constructs the
 * 1-bit instruction boundary bitmap, enforces CFI boundary alignment, rejects all syscall/
 * privileged/indirect-CF/mid-instruction-jump encodings, and builds the exact basic-block CFG.
 */
#include "x86_byte_decoder.h"
#include <stdio.h>
#include <string.h>

/* x86-64 reg IDs: 0=rax,1=rcx,2=rdx,3=rbx,4=rsp,5=rbp,6=rsi,7=rdi,8..15=r8..r15 */
static const uint16_t CALLEE_SAVED_MASK = (1u << 3) | (1u << 5) | (1u << 12) | (1u << 13) | (1u << 14) | (1u << 15);

const char *dec_error_name(DecError e) {
    switch (e) {
    case DEC_OK: return "DEC_OK";
    case DEC_ERR_EMPTY: return "DEC_ERR_EMPTY";
    case DEC_ERR_TOO_LARGE: return "DEC_ERR_TOO_LARGE";
    case DEC_ERR_TRUNCATED: return "DEC_ERR_TRUNCATED";
    case DEC_ERR_INSN_TOO_LONG: return "DEC_ERR_INSN_TOO_LONG";
    case DEC_ERR_BANNED_PREFIX: return "DEC_ERR_BANNED_PREFIX";
    case DEC_ERR_BANNED_OPCODE: return "DEC_ERR_BANNED_OPCODE";
    case DEC_ERR_SYSCALL_OR_INT: return "DEC_ERR_SYSCALL_OR_INT";
    case DEC_ERR_INDIRECT_CF: return "DEC_ERR_INDIRECT_CF";
    case DEC_ERR_RIP_RELATIVE: return "DEC_ERR_RIP_RELATIVE";
    case DEC_ERR_HIGH_BYTE_REG: return "DEC_ERR_HIGH_BYTE_REG";
    case DEC_ERR_CALLEE_SAVED_CLOBBER: return "DEC_ERR_CALLEE_SAVED_CLOBBER";
    case DEC_ERR_CFI_OOB_TARGET: return "DEC_ERR_CFI_OOB_TARGET";
    case DEC_ERR_CFI_MID_INSN: return "DEC_ERR_CFI_MID_INSN";
    case DEC_ERR_FALLTHROUGH_EOF: return "DEC_ERR_FALLTHROUGH_EOF";
    case DEC_ERR_TOO_MANY_BB: return "DEC_ERR_TOO_MANY_BB";
    case DEC_ERR_TOO_MANY_INSNS: return "DEC_ERR_TOO_MANY_INSNS";
    case DEC_ERR_UNSUPPORTED_SIB: return "DEC_ERR_UNSUPPORTED_SIB";
    default: return "DEC_ERR_UNKNOWN";
    }
}

static bool fail(DecodedProg *p, DecError e, size_t off, uint8_t b, const char *msg) {
    p->err = e;
    p->err_offset = (uint16_t)off;
    p->err_byte = b;
    snprintf(p->err_msg, sizeof(p->err_msg), "%s (off=0x%zx byte=0x%02x)", msg, off, b);
    return false;
}

static int32_t read_i32(const uint8_t *buf) {
    uint32_t v = (uint32_t)buf[0] | ((uint32_t)buf[1] << 8) | ((uint32_t)buf[2] << 16) | ((uint32_t)buf[3] << 24);
    return (int32_t)v;
}

static int64_t read_i64(const uint8_t *buf) {
    uint64_t lo = (uint32_t)read_i32(buf);
    uint64_t hi = (uint32_t)read_i32(buf + 4);
    return (int64_t)(lo | (hi << 32));
}

static DecCC map_x86_cc(uint8_t low4) {
    switch (low4 & 0x0F) {
    case 0x2: return DCC_B;
    case 0x3: return DCC_AE;
    case 0x4: return DCC_EQ;
    case 0x5: return DCC_NE;
    case 0x6: return DCC_BE;
    case 0x7: return DCC_A;
    case 0x8: return DCC_S;
    case 0x9: return DCC_NS;
    case 0xC: return DCC_LT;
    case 0xD: return DCC_GE;
    case 0xE: return DCC_LE;
    case 0xF: return DCC_GT;
    default:  return DCC_NONE;
    }
}

typedef struct {
    int8_t  reg;
    bool    is_mem;
    int8_t  base;
    int8_t  idx;
    int8_t  scale;
    int64_t disp;
} ModRmDecoded;

static bool decode_modrm(const uint8_t *code, size_t len, size_t *pos,
                         bool rex_r, bool rex_x, bool rex_b,
                         DecodedProg *p, size_t insn_start, ModRmDecoded *m) {
    if (*pos >= len) return fail(p, DEC_ERR_TRUNCATED, insn_start, 0, "truncated ModRM");
    uint8_t modrm = code[(*pos)++];
    uint8_t mod = (modrm >> 6) & 3;
    uint8_t reg = ((modrm >> 3) & 7) | (rex_r ? 8 : 0);
    uint8_t rm  = (modrm & 7) | (rex_b ? 8 : 0);

    m->reg = (int8_t)reg;
    m->idx = -1;
    m->scale = 1;
    m->disp = 0;

    if (mod == 3) {
        m->is_mem = false;
        m->base = (int8_t)rm;
        return true;
    }

    m->is_mem = true;
    uint8_t rm_low = modrm & 7;
    if (rm_low == 4) { /* SIB follows */
        if (*pos >= len) return fail(p, DEC_ERR_TRUNCATED, insn_start, modrm, "truncated SIB");
        uint8_t sib = code[(*pos)++];
        uint8_t sc = (sib >> 6) & 3;
        uint8_t ix_low = (sib >> 3) & 7;
        uint8_t ix = ix_low | (rex_x ? 8 : 0);
        uint8_t bs_low = sib & 7;
        uint8_t bs = bs_low | (rex_b ? 8 : 0);

        if (mod == 0 && bs_low == 5) {
            return fail(p, DEC_ERR_UNSUPPORTED_SIB, insn_start, sib, "disp32-only absolute SIB forbidden");
        }
        m->base = (int8_t)bs;
        if (ix != 4) { /* ix==4 (RSP without REX.X) means no index */
            m->idx = (int8_t)ix;
            m->scale = (int8_t)(1 << sc);
        }
    } else if (mod == 0 && rm_low == 5) {
        return fail(p, DEC_ERR_RIP_RELATIVE, insn_start, modrm, "RIP-relative ambient memory access forbidden");
    } else {
        m->base = (int8_t)rm;
    }

    if (mod == 1) {
        if (*pos >= len) return fail(p, DEC_ERR_TRUNCATED, insn_start, modrm, "truncated disp8");
        m->disp = (int8_t)code[(*pos)++];
    } else if (mod == 2) {
        if (*pos + 4 > len) return fail(p, DEC_ERR_TRUNCATED, insn_start, modrm, "truncated disp32");
        m->disp = read_i32(code + *pos);
        *pos += 4;
    }
    return true;
}

static void note_reg_read(DecodedProg *p, int8_t r) {
    if (r >= 0 && r < 16) p->used_reg_mask |= (uint16_t)(1u << r);
}

static bool note_reg_write(DecodedProg *p, int8_t r, bool allow_callee_saved, size_t off) {
    if (r < 0 || r >= 16) return true;
    p->used_reg_mask |= (uint16_t)(1u << r);
    p->written_reg_mask |= (uint16_t)(1u << r);
    if (!allow_callee_saved && ((CALLEE_SAVED_MASK >> r) & 1u)) {
        return fail(p, DEC_ERR_CALLEE_SAVED_CLOBBER, off, (uint8_t)r, "untrusted code writes callee-saved register");
    }
    return true;
}

bool x86_decode_and_build_cfg(const uint8_t *code, size_t len, bool allow_callee_saved, DecodedProg *p) {
    memset(p, 0, sizeof(*p));
    if (len == 0) return fail(p, DEC_ERR_EMPTY, 0, 0, "empty machine code");
    if (len > DEC_MAX_CODE_BYTES) return fail(p, DEC_ERR_TOO_LARGE, 0, 0, "code exceeds max byte budget");
    p->code_len = len;

    size_t pos = 0;
    while (pos < len) {
        if (p->n_insns >= DEC_MAX_INSNS) return fail(p, DEC_ERR_TOO_MANY_INSNS, pos, code[pos], "instruction budget exceeded");
        size_t start = pos;
        p->boundary[start] = 1;

        uint8_t b = code[pos];
        /* Hard-ban legacy prefixes: LOCK, REP/REPNE, segment overrides, 16-bit 0x66, addr-size 0x67 */
        if (b == 0xF0 || b == 0xF2 || b == 0xF3 || b == 0x66 || b == 0x67 ||
            b == 0x26 || b == 0x2E || b == 0x36 || b == 0x3E || b == 0x64 || b == 0x65) {
            return fail(p, DEC_ERR_BANNED_PREFIX, start, b, "banned legacy/segment/16-bit/LOCK/REP prefix");
        }

        bool has_rex = false, rex_w = false, rex_r = false, rex_x = false, rex_b = false;
        if ((b & 0xF0) == 0x40) {
            has_rex = true;
            rex_w = (b & 0x08) != 0;
            rex_r = (b & 0x04) != 0;
            rex_x = (b & 0x02) != 0;
            rex_b = (b & 0x01) != 0;
            pos++;
            if (pos >= len) return fail(p, DEC_ERR_TRUNCATED, start, b, "dangling REX prefix");
            b = code[pos];
            if ((b & 0xF0) == 0x40) return fail(p, DEC_ERR_BANNED_PREFIX, start, b, "redundant REX prefix forbidden");
        }

        DecInsn di;
        memset(&di, 0, sizeof(di));
        di.offset = (uint16_t)start;
        di.dst = di.src = di.idx = -1;
        di.scale = 1;
        di.target_off = -1;
        uint8_t opw = rex_w ? 64 : 32;

        pos++; /* consume primary opcode b */

        /* Explicit trap/syscall/privileged bans */
        if (b == 0xCC || b == 0xCD || b == 0xCE || b == 0xCF || b == 0xF4 || b == 0xFA || b == 0xFB ||
            b == 0xE4 || b == 0xE5 || b == 0xE6 || b == 0xE7 || b == 0xEC || b == 0xED || b == 0xEE || b == 0xEF) {
            return fail(p, DEC_ERR_SYSCALL_OR_INT, start, b, "banned int/iret/hlt/cli/sti/port-io opcode");
        }

        if (b == 0x90 && !has_rex) {
            di.op = DI_NOP; di.w = 64;
        } else if (b == 0xC3 && !has_rex) {
            di.op = DI_RET; di.w = 64;
        } else if (b == 0xEB && !has_rex) { /* jmp rel8 */
            if (pos >= len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated jmp rel8");
            int8_t rel = (int8_t)code[pos++];
            di.op = DI_JMP; di.w = 64; di.target_off = (int32_t)pos + (int32_t)rel;
        } else if (b == 0xE9 && !has_rex) { /* jmp rel32 */
            if (pos + 4 > len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated jmp rel32");
            int32_t rel = read_i32(code + pos); pos += 4;
            di.op = DI_JMP; di.w = 64; di.target_off = (int32_t)pos + rel;
        } else if ((b & 0xF0) == 0x70 && !has_rex) { /* jcc rel8 */
            if (pos >= len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated jcc rel8");
            DecCC cc = map_x86_cc(b & 0x0F);
            if (cc == DCC_NONE) return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "unsupported jcc condition");
            int8_t rel = (int8_t)code[pos++];
            di.op = DI_JCC; di.w = 64; di.cc = cc; di.target_off = (int32_t)pos + (int32_t)rel;
        } else if ((b & 0xF8) == 0xB8) { /* mov $imm32/$imm64, r */
            int8_t rd = (int8_t)((b & 7) | (rex_b ? 8 : 0));
            if (rex_w) {
                if (pos + 8 > len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated mov imm64");
                di.imm = read_i64(code + pos); pos += 8; di.w = 64;
            } else {
                if (pos + 4 > len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated mov imm32");
                di.imm = (uint32_t)read_i32(code + pos); pos += 4; di.w = 32;
            }
            di.op = DI_MOVI; di.dst = rd;
            if (!note_reg_write(p, rd, allow_callee_saved, start)) return false;
        } else if (b == 0x89 || b == 0x8B) { /* mov r/m, r  OR  mov r, r/m */
            ModRmDecoded m;
            if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
            if (!m.is_mem) {
                di.op = DI_MOV; di.w = opw;
                di.dst = (b == 0x89) ? m.base : m.reg;
                di.src = (b == 0x89) ? m.reg  : m.base;
                note_reg_read(p, di.src);
                if (!note_reg_write(p, di.dst, allow_callee_saved, start)) return false;
            } else if (b == 0x89) { /* store */
                di.op = DI_STORE; di.w = rex_w ? 8 : 4;
                di.dst = m.base; di.src = m.reg; di.idx = m.idx; di.scale = m.scale; di.imm = m.disp;
                note_reg_read(p, m.base); note_reg_read(p, m.reg); note_reg_read(p, m.idx);
            } else { /* load */
                di.op = DI_LOAD; di.w = rex_w ? 8 : 4;
                di.dst = m.reg; di.src = m.base; di.idx = m.idx; di.scale = m.scale; di.imm = m.disp;
                note_reg_read(p, m.base); note_reg_read(p, m.idx);
                if (!note_reg_write(p, m.reg, allow_callee_saved, start)) return false;
            }
        } else if (b == 0x88) { /* 1-byte store movb r8, m8 */
            ModRmDecoded m;
            if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
            if (!m.is_mem) return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "8-bit reg-reg movb forbidden");
            if (!has_rex && m.reg >= 4) return fail(p, DEC_ERR_HIGH_BYTE_REG, start, b, "high-byte register ah/ch/dh/bh forbidden");
            di.op = DI_STORE; di.w = 1;
            di.dst = m.base; di.src = m.reg; di.idx = m.idx; di.scale = m.scale; di.imm = m.disp;
            note_reg_read(p, m.base); note_reg_read(p, m.reg); note_reg_read(p, m.idx);
        } else if (b == 0xC7) { /* mov $imm32, r/m */
            ModRmDecoded m;
            if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
            if ((m.reg & 7) != 0) return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "unsupported 0xC7 /reg");
            if (pos + 4 > len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated mov imm32");
            int32_t imm = read_i32(code + pos); pos += 4;
            if (!m.is_mem) {
                di.op = DI_MOVI; di.w = opw; di.dst = m.base;
                di.imm = rex_w ? (int64_t)imm : (int64_t)(uint32_t)imm;
                if (!note_reg_write(p, di.dst, allow_callee_saved, start)) return false;
            } else {
                di.op = DI_STORE; di.w = rex_w ? 8 : 4;
                di.dst = m.base; di.idx = m.idx; di.scale = m.scale; di.imm = m.disp;
                note_reg_read(p, m.base); note_reg_read(p, m.idx);
            }
        } else if (b == 0x01 || b == 0x03 || b == 0x29 || b == 0x2B || b == 0x31 || b == 0x33 ||
                   b == 0x21 || b == 0x23 || b == 0x09 || b == 0x0B || b == 0x39 || b == 0x3B || b == 0x85) {
            ModRmDecoded m;
            if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
            if (m.is_mem) return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "memory-operand ALU/CMP forbidden; load first");
            bool rev = (b == 0x03 || b == 0x2B || b == 0x33 || b == 0x23 || b == 0x0B || b == 0x3B);
            int8_t d = rev ? m.reg : m.base;
            int8_t s = rev ? m.base : m.reg;
            di.w = opw; di.dst = d; di.src = s;
            note_reg_read(p, d); note_reg_read(p, s);
            if (b == 0x01 || b == 0x03) di.op = DI_ADD;
            else if (b == 0x29 || b == 0x2B) di.op = DI_SUB;
            else if (b == 0x31 || b == 0x33) di.op = (d == s) ? DI_XOR_ZERO : DI_OPAQUE_ALU;
            else if (b == 0x21 || b == 0x23 || b == 0x09 || b == 0x0B) di.op = DI_OPAQUE_ALU;
            else if (b == 0x39 || b == 0x3B) di.op = DI_CMP;
            else di.op = DI_TEST;
            if (di.op != DI_CMP && di.op != DI_TEST) {
                if (!note_reg_write(p, d, allow_callee_saved, start)) return false;
            }
        } else if (b == 0x81 || b == 0x83) { /* ALU/CMP r, imm32/imm8 */
            ModRmDecoded m;
            if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
            if (m.is_mem) return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "memory-operand imm ALU forbidden");
            int64_t imm = 0;
            if (b == 0x83) {
                if (pos >= len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated imm8");
                imm = (int8_t)code[pos++];
            } else {
                if (pos + 4 > len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated imm32");
                imm = (int64_t)read_i32(code + pos); pos += 4;
            }
            uint8_t subop = m.reg & 7;
            di.w = opw; di.dst = m.base; di.imm = imm;
            note_reg_read(p, di.dst);
            if (subop == 0) di.op = DI_ADDI;
            else if (subop == 4) di.op = DI_ANDI;
            else if (subop == 5) di.op = DI_SUBI;
            else if (subop == 7) di.op = DI_CMPI;
            else if (subop == 1 || subop == 6) di.op = DI_OPAQUE_ALU;
            else return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "unsupported 0x81/0x83 sub-opcode");
            if (di.op != DI_CMPI) {
                if (!note_reg_write(p, di.dst, allow_callee_saved, start)) return false;
            }
        } else if (b == 0xFF) { /* inc/dec reg ONLY; reject indirect jmp/call! */
            ModRmDecoded m;
            if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
            uint8_t subop = m.reg & 7;
            if (subop == 2 || subop == 3 || subop == 4 || subop == 5) {
                return fail(p, DEC_ERR_INDIRECT_CF, start, b, "indirect call/jmp (0xFF /2../5) forbidden");
            }
            if (m.is_mem || (subop != 0 && subop != 1)) {
                return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "unsupported 0xFF form");
            }
            di.op = (subop == 0) ? DI_INC : DI_DEC;
            di.w = opw; di.dst = m.base;
            note_reg_read(p, di.dst);
            if (!note_reg_write(p, di.dst, allow_callee_saved, start)) return false;
        } else if (b == 0xC1 || b == 0xD1) { /* shl/shr/sar reg, imm8 or 1 */
            ModRmDecoded m;
            if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
            if (m.is_mem) return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "memory shift forbidden");
            int64_t sh = 1;
            if (b == 0xC1) {
                if (pos >= len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated shift imm8");
                sh = code[pos++];
            }
            uint8_t subop = m.reg & 7;
            if (subop == 4) di.op = DI_SHL;
            else if (subop == 5) di.op = DI_SHR;
            else if (subop == 7) di.op = DI_SAR;
            else return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "unsupported shift/rotate sub-opcode");
            di.w = opw; di.dst = m.base; di.imm = sh;
            note_reg_read(p, di.dst);
            if (!note_reg_write(p, di.dst, allow_callee_saved, start)) return false;
        } else if (b == 0x8D) { /* lea */
            ModRmDecoded m;
            if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
            if (!m.is_mem) return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "invalid reg-form lea");
            di.op = DI_LEA; di.w = opw;
            di.dst = m.reg; di.src = m.base; di.idx = m.idx; di.scale = m.scale; di.imm = m.disp;
            note_reg_read(p, m.base); note_reg_read(p, m.idx);
            if (!note_reg_write(p, m.reg, allow_callee_saved, start)) return false;
        } else if (b == 0x69 || b == 0x6B) { /* imul r, r, imm32/imm8 */
            ModRmDecoded m;
            if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
            if (m.is_mem) return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "memory imul forbidden");
            int64_t imm = 0;
            if (b == 0x6B) {
                if (pos >= len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated imul imm8");
                imm = (int8_t)code[pos++];
            } else {
                if (pos + 4 > len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated imul imm32");
                imm = (int64_t)read_i32(code + pos); pos += 4;
            }
            di.op = DI_IMULI; di.w = opw; di.dst = m.reg; di.src = m.base; di.imm = imm;
            note_reg_read(p, m.base);
            if (!note_reg_write(p, m.reg, allow_callee_saved, start)) return false;
        } else if (b == 0x63 && rex_w) { /* movslq r64, r32 */
            ModRmDecoded m;
            if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
            if (m.is_mem) return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "memory movslq forbidden");
            di.op = DI_MOVSX; di.w = 32; di.dst_w = 64; di.dst = m.reg; di.src = m.base;
            note_reg_read(p, m.base);
            if (!note_reg_write(p, m.reg, allow_callee_saved, start)) return false;
        } else if (b == 0x0F) { /* Two-byte opcodes */
            if (pos >= len) return fail(p, DEC_ERR_TRUNCATED, start, b, "truncated 0x0F escape");
            uint8_t b2 = code[pos++];
            if (b2 == 0x05 || b2 == 0x34 || b2 == 0x07 || b2 == 0x35 || b2 == 0x0B || b2 == 0x30 || b2 == 0x32) {
                return fail(p, DEC_ERR_SYSCALL_OR_INT, start, b2, "banned syscall/sysenter/ud2/msr 0x0F opcode");
            }
            if ((b2 & 0xF0) == 0x80 && !has_rex) { /* jcc rel32 */
                if (pos + 4 > len) return fail(p, DEC_ERR_TRUNCATED, start, b2, "truncated jcc rel32");
                DecCC cc = map_x86_cc(b2 & 0x0F);
                if (cc == DCC_NONE) return fail(p, DEC_ERR_BANNED_OPCODE, start, b2, "unsupported 0F 8x jcc");
                int32_t rel = read_i32(code + pos); pos += 4;
                di.op = DI_JCC; di.w = 64; di.cc = cc; di.target_off = (int32_t)pos + rel;
            } else if ((b2 & 0xF0) == 0x40) { /* cmovcc */
                DecCC cc = map_x86_cc(b2 & 0x0F);
                if (cc == DCC_NONE) return fail(p, DEC_ERR_BANNED_OPCODE, start, b2, "unsupported cmovcc");
                ModRmDecoded m;
                if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
                if (m.is_mem) return fail(p, DEC_ERR_BANNED_OPCODE, start, b2, "memory cmov forbidden");
                di.op = DI_CMOV; di.w = opw; di.cc = cc; di.dst = m.reg; di.src = m.base;
                note_reg_read(p, m.reg); note_reg_read(p, m.base);
                if (!note_reg_write(p, m.reg, allow_callee_saved, start)) return false;
            } else if ((b2 & 0xF0) == 0x90) { /* setcc */
                DecCC cc = map_x86_cc(b2 & 0x0F);
                if (cc == DCC_NONE) return fail(p, DEC_ERR_BANNED_OPCODE, start, b2, "unsupported setcc");
                ModRmDecoded m;
                if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
                if (m.is_mem) return fail(p, DEC_ERR_BANNED_OPCODE, start, b2, "memory setcc forbidden");
                if (!has_rex && m.base >= 4) return fail(p, DEC_ERR_HIGH_BYTE_REG, start, b2, "setcc high-byte reg forbidden");
                di.op = DI_SETCC; di.w = 8; di.cc = cc; di.dst = m.base;
                note_reg_read(p, m.base);
                if (!note_reg_write(p, m.base, allow_callee_saved, start)) return false;
            } else if (b2 == 0xAF) { /* imul r, r */
                ModRmDecoded m;
                if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
                if (m.is_mem) return fail(p, DEC_ERR_BANNED_OPCODE, start, b2, "memory imul forbidden");
                di.op = DI_IMUL; di.w = opw; di.dst = m.reg; di.src = m.base;
                note_reg_read(p, m.reg); note_reg_read(p, m.base);
                if (!note_reg_write(p, m.reg, allow_callee_saved, start)) return false;
            } else if (b2 == 0xB6 || b2 == 0xB7) { /* movzx 8/16 -> 32/64 */
                ModRmDecoded m;
                if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
                uint8_t sw = (b2 == 0xB6) ? 1 : 2;
                if (m.is_mem) {
                    di.op = DI_LOAD; di.w = sw;
                    di.dst = m.reg; di.src = m.base; di.idx = m.idx; di.scale = m.scale; di.imm = m.disp;
                    note_reg_read(p, m.base); note_reg_read(p, m.idx);
                } else {
                    if (b2 == 0xB6 && !has_rex && m.base >= 4) return fail(p, DEC_ERR_HIGH_BYTE_REG, start, b2, "movzbl high-byte reg forbidden");
                    di.op = DI_MOVZX; di.w = (uint8_t)(sw * 8); di.dst_w = opw; di.dst = m.reg; di.src = m.base;
                    note_reg_read(p, m.base);
                }
                if (!note_reg_write(p, m.reg, allow_callee_saved, start)) return false;
            } else if (b2 == 0xBE || b2 == 0xBF) { /* movsx 8/16 -> 32/64 */
                ModRmDecoded m;
                if (!decode_modrm(code, len, &pos, rex_r, rex_x, rex_b, p, start, &m)) return false;
                if (m.is_mem) return fail(p, DEC_ERR_BANNED_OPCODE, start, b2, "memory movsx forbidden; load+extend");
                if (b2 == 0xBE && !has_rex && m.base >= 4) return fail(p, DEC_ERR_HIGH_BYTE_REG, start, b2, "movsbl high-byte reg forbidden");
                di.op = DI_MOVSX; di.w = (b2 == 0xBE) ? 8 : 16; di.dst_w = opw; di.dst = m.reg; di.src = m.base;
                note_reg_read(p, m.base);
                if (!note_reg_write(p, m.reg, allow_callee_saved, start)) return false;
            } else {
                return fail(p, DEC_ERR_BANNED_OPCODE, start, b2, "opcode outside permitted 0x0F subset");
            }
        } else if (b == 0xE8) {
            return fail(p, DEC_ERR_INDIRECT_CF, start, b, "unverified direct call (0xE8) forbidden in leaf kernel");
        } else {
            return fail(p, DEC_ERR_BANNED_OPCODE, start, b, "opcode outside permitted x86-64 subset");
        }

        if (pos - start > 15) return fail(p, DEC_ERR_INSN_TOO_LONG, start, code[start], "x86-64 instruction exceeds 15 bytes");
        di.len = (uint8_t)(pos - start);
        p->insns[p->n_insns++] = di;
    }

    /* Pass 2: CFI target validation against the 1-bit instruction boundary bitmap & basic-block leader discovery */
    bool is_leader[DEC_MAX_INSNS];
    memset(is_leader, 0, sizeof(is_leader));
    is_leader[0] = true;

    int off_to_insn[DEC_MAX_CODE_BYTES];
    for (size_t i = 0; i < len; i++) off_to_insn[i] = -1;
    for (int i = 0; i < p->n_insns; i++) off_to_insn[p->insns[i].offset] = i;

    for (int i = 0; i < p->n_insns; i++) {
        DecInsn *di = &p->insns[i];
        if (di->op == DI_JMP || di->op == DI_JCC) {
            if (di->target_off < 0 || (size_t)di->target_off >= len) {
                return fail(p, DEC_ERR_CFI_OOB_TARGET, di->offset, code[di->offset], "branch target out of sealed code bounds");
            }
            if (!p->boundary[di->target_off]) {
                return fail(p, DEC_ERR_CFI_MID_INSN, di->offset, code[di->offset], "CFI violation: branch target lands mid-instruction");
            }
            is_leader[off_to_insn[di->target_off]] = true;
            if (i + 1 < p->n_insns) is_leader[i + 1] = true;
            else if (di->op == DI_JCC) {
                return fail(p, DEC_ERR_FALLTHROUGH_EOF, di->offset, code[di->offset], "conditional branch falls off end of sealed code");
            }
        } else if (di->op == DI_RET) {
            if (i + 1 < p->n_insns) is_leader[i + 1] = true;
        }
    }

    /* Ensure last instruction terminates control flow (no fallthrough past EOF) */
    DecOp last_op = p->insns[p->n_insns - 1].op;
    if (last_op != DI_RET && last_op != DI_JMP) {
        return fail(p, DEC_ERR_FALLTHROUGH_EOF, p->insns[p->n_insns - 1].offset, 0, "control flow falls off end of sealed code");
    }

    /* Pass 3: Partition into basic blocks */
    int insn_to_bb[DEC_MAX_INSNS];
    int cur_bb = -1;
    for (int i = 0; i < p->n_insns; i++) {
        if (is_leader[i]) {
            if (cur_bb >= 0) p->blocks[cur_bb].end_insn = i;
            cur_bb = p->n_blocks++;
            if (p->n_blocks > DEC_MAX_BB) return fail(p, DEC_ERR_TOO_MANY_BB, p->insns[i].offset, 0, "basic block limit exceeded");
            p->blocks[cur_bb].start_insn = i;
            p->blocks[cur_bb].start_off = p->insns[i].offset;
            p->blocks[cur_bb].succ_true = -1;
            p->blocks[cur_bb].succ_false = -1;
            p->blocks[cur_bb].br_cc = DCC_NONE;
            p->blocks[cur_bb].ends_in_ret = false;
        }
        insn_to_bb[i] = cur_bb;
    }
    if (cur_bb >= 0) p->blocks[cur_bb].end_insn = p->n_insns;

    /* Wire block successors */
    for (int b = 0; b < p->n_blocks; b++) {
        DecBlock *blk = &p->blocks[b];
        const DecInsn *last = &p->insns[blk->end_insn - 1];
        if (last->op == DI_RET) {
            blk->ends_in_ret = true;
        } else if (last->op == DI_JMP) {
            blk->succ_true = insn_to_bb[off_to_insn[last->target_off]];
        } else if (last->op == DI_JCC) {
            blk->br_cc = last->cc;
            blk->succ_true = insn_to_bb[off_to_insn[last->target_off]];
            blk->succ_false = (b + 1 < p->n_blocks) ? (b + 1) : -1;
        } else {
            blk->succ_true = (b + 1 < p->n_blocks) ? (b + 1) : -1;
        }
    }

    p->err = DEC_OK;
    snprintf(p->err_msg, sizeof(p->err_msg), "OK (%zu B, %d insns, %d blocks)", len, p->n_insns, p->n_blocks);
    return true;
}
