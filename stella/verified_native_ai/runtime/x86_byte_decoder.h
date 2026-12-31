/* x86_byte_decoder.h — Minimal, 100% Solver-Free Post-Assembly x86-64 Byte Decoder & CFI Lifter
 * Eliminates Seam 3 (GAS text-vs-bytes divergence) by decoding ONLY sealed raw x86-64 machine bytes.
 * Enforces:
 *   1. Strict byte-level ISA whitelist (no syscall/sysenter/int/privileged/segment/LOCK/16-bit/indirect-CF).
 *   2. Exact 1-bit instruction-boundary bitmap; rejects mid-instruction branch targets (CFI smuggling).
 *   3. System V AMD64 ABI discipline (callee-saved register preservation & stack-frame balance).
 *   4. Direct lifting into hardened arf_verify_prod (D_min) or arf_verify_rq4 (D_RQ4) CFG structures.
 */
#ifndef ARF_X86_BYTE_DECODER_H
#define ARF_X86_BYTE_DECODER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define DEC_MAX_CODE_BYTES 4096
#define DEC_MAX_INSNS      512
#define DEC_MAX_BB         32
#define DEC_MAX_CAP_ARGS   6

typedef enum {
    DEC_OK = 0,
    DEC_ERR_EMPTY,
    DEC_ERR_TOO_LARGE,
    DEC_ERR_TRUNCATED,
    DEC_ERR_INSN_TOO_LONG,
    DEC_ERR_BANNED_PREFIX,
    DEC_ERR_BANNED_OPCODE,
    DEC_ERR_SYSCALL_OR_INT,
    DEC_ERR_INDIRECT_CF,
    DEC_ERR_RIP_RELATIVE,
    DEC_ERR_HIGH_BYTE_REG,
    DEC_ERR_CALLEE_SAVED_CLOBBER,
    DEC_ERR_CFI_OOB_TARGET,
    DEC_ERR_CFI_MID_INSN,
    DEC_ERR_FALLTHROUGH_EOF,
    DEC_ERR_TOO_MANY_BB,
    DEC_ERR_TOO_MANY_INSNS,
    DEC_ERR_UNSUPPORTED_SIB
} DecError;

typedef enum {
    DI_NOP = 0, DI_MOV, DI_MOVI, DI_MOVZX, DI_MOVSX,
    DI_ADD, DI_ADDI, DI_SUB, DI_SUBI, DI_INC, DI_DEC,
    DI_IMUL, DI_IMULI, DI_SHL, DI_SHR, DI_SAR, DI_ANDI, DI_XOR_ZERO, DI_OPAQUE_ALU,
    DI_LEA, DI_CMP, DI_CMPI, DI_TEST, DI_CMOV, DI_SETCC,
    DI_LOAD, DI_STORE, DI_JMP, DI_JCC, DI_RET
} DecOp;

typedef enum {
    DCC_NONE = 0, DCC_EQ, DCC_NE, DCC_LT, DCC_LE, DCC_GT, DCC_GE,
    DCC_B, DCC_BE, DCC_A, DCC_AE, DCC_S, DCC_NS
} DecCC;

typedef struct {
    uint16_t offset;
    uint8_t  len;
    DecOp    op;
    uint8_t  w;       /* operand width in bits (8/16/32/64) or mem bytes (1/2/4/8) */
    uint8_t  dst_w;   /* destination width for movsx/movzx */
    int8_t   dst;     /* x86 reg 0..15 or -1 */
    int8_t   src;     /* x86 reg 0..15 or -1 */
    int8_t   idx;     /* SIB index reg 0..15 or -1 */
    int8_t   scale;   /* 1,2,4,8 */
    int64_t  imm;     /* immediate or displacement */
    DecCC    cc;
    int32_t  target_off; /* byte offset for JMP/JCC, or -1 */
} DecInsn;

typedef struct {
    int      start_insn;
    int      end_insn;   /* exclusive */
    uint16_t start_off;
    int      succ_true;
    int      succ_false;
    DecCC    br_cc;
    bool     ends_in_ret;
} DecBlock;

typedef struct {
    DecError err;
    uint16_t err_offset;
    uint8_t  err_byte;
    char     err_msg[128];

    size_t   code_len;
    int      n_insns;
    int      n_blocks;
    uint16_t used_reg_mask;
    uint16_t written_reg_mask;
    uint8_t  boundary[DEC_MAX_CODE_BYTES]; /* 1 iff byte offset is a valid instruction start */
    DecInsn  insns[DEC_MAX_INSNS];
    DecBlock blocks[DEC_MAX_BB];
} DecodedProg;

const char *dec_error_name(DecError e);
bool x86_decode_and_build_cfg(const uint8_t *code, size_t len, bool allow_callee_saved, DecodedProg *out);

#endif
