/* sealed_runtime.c — Zero-Trust Seal-Before-Verify x86-64 Native Runtime (100% Solver-Free C11)
 * Implements:
 *   1. Kernel memfd_create + F_ADD_SEALS (SHRINK|GROW|WRITE|SEAL = 0xf) BEFORE decode/verify.
 *   2. Verification strictly on the immutable PROT_READ mapping (zero W^X TOCTOU window).
 *   3. Direct byte-lifting into BOTH arf_verify_prod_hardened (D_min) and arf_verify_rq4_hardened (D_RQ4).
 *   4. Static enforcement of read-only capability buffers (CAP_BUFFER_RO) and stack balance at ret.
 *   5. Append-only immutable versioned Capability Directory (HolyC symbol table without mutable pointers).
 *   6. Guard-paged (PROT_NONE | RW/RO | PROT_NONE) capability trampoline.
 */
#define _GNU_SOURCE
#include "sealed_runtime.h"
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define ARF_PROD_LIB
#include "../src/arf_verify_prod_hardened.c"
#include "../src/arf_verify_rq4_hardened.c"

/* System V AMD64 argument registers: rdi(7), rsi(6), rdx(2), rcx(1), r8(8), r9(9) */
static const int SYSV_ARG_REGS[6] = {7, 6, 2, 1, 8, 9};

static double rt_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

static uint64_t fnv1a_64(const uint8_t *data, size_t len) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; i++) { h ^= data[i]; h *= 1099511628211ULL; }
    return h;
}

static CondCode dcc_to_prod_cc(DecCC c) {
    switch (c) {
    case DCC_EQ: return CC_EQ; case DCC_NE: return CC_NE;
    case DCC_LT: return CC_LT; case DCC_LE: return CC_LE;
    case DCC_GT: return CC_GT; case DCC_GE: return CC_GE;
    case DCC_B:  return CC_B;  case DCC_BE: return CC_BE;
    case DCC_A:  return CC_A;  case DCC_AE: return CC_AE;
    case DCC_S:  return CC_S;  case DCC_NS: return CC_NS;
    default:     return CC_NONE;
    }
}

static Rq4CC dcc_to_rq4_cc(DecCC c, bool *ok) {
    switch (c) {
    case DCC_NONE: return C_NONE;
    case DCC_EQ: return C_EQ; case DCC_NE: return C_NE;
    case DCC_LT: return C_LT; case DCC_LE: return C_LE;
    case DCC_GT: return C_GT; case DCC_GE: return C_GE;
    case DCC_B:  return C_B;  case DCC_BE: return C_BE;
    case DCC_A:  return C_A;  case DCC_AE: return C_AE;
    default: *ok = false; return C_NONE;
    }
}

/* Lift DecodedProg -> arf_verify_prod_hardened FuncCFG + verify OBL-6, OBL-7, RO caps, & stack balance */
static void verify_via_prod(const DecodedProg *dp, const RtContract *ct, RtAdmitResult *res) {
    static FuncCFG fn;
    static State init, closed[MAX_BB];
    memset(&fn, 0, sizeof(fn));
    snprintf(fn.name, sizeof(fn.name), "%s", ct->name);

    /* Compact-map active registers (always include rsp=4 and rax=0 and contract arg regs) */
    int reg2cell[16];
    for (int r = 0; r < 16; r++) reg2cell[r] = -1;
    uint16_t live = dp->used_reg_mask | (1u << 0) | (1u << 4);
    for (int a = 0; a < ct->n_args && a < 6; a++) {
        if (ct->args[a].kind != RT_ARG_UNUSED) live |= (uint16_t)(1u << SYSV_ARG_REGS[a]);
    }
    int nc = 0;
    for (int r = 0; r < 16; r++) if ((live >> r) & 1u) reg2cell[r] = nc++;
    if (nc + 1 > MAX_V || dp->n_blocks > MAX_BB) {
        res->obl6_ok = res->obl7_ok = false; res->obl6_fails = 1;
        snprintf(res->diag, sizeof(res->diag), "cell/block budget exceeded (cells=%d bb=%d)", nc, dp->n_blocks);
        return;
    }

    fn.n_cells = nc;
    fn.n_blocks = dp->n_blocks;
    fn.entry = 0;
    fn.n_regions = 2;
    strcpy(fn.regions[0].name, "SCALAR");
    strcpy(fn.regions[1].name, "STACK"); fn.regions[1].cap = 4096;

    bool reg_ro[MAX_REGIONS];
    memset(reg_ro, 0, sizeof(reg_ro));
    int arg_rid[6] = {-1,-1,-1,-1,-1,-1};

    state_init_top(&init, nc);
    state_set_ptr(&init, reg2cell[4], REG_STACK, 0, 0); /* %rsp = STACK[0, 0] */

    /* Configure capability regions & argument initial ranges */
    for (int a = 0; a < ct->n_args && a < 6; a++) {
        const RtArgSpec *as = &ct->args[a];
        int c = reg2cell[SYSV_ARG_REGS[a]];
        if (as->kind == RT_ARG_BUF_RO || as->kind == RT_ARG_BUF_RW) {
            int rid = fn.n_regions++;
            snprintf(fn.regions[rid].name, sizeof(fn.regions[rid].name), "CAP_%d", a);
            fn.regions[rid].cap = as->cap_bytes;
            fn.regions[rid].stride = 1;
            fn.regions[rid].w_cell = fn.regions[rid].h_cell = -1;
            reg_ro[rid] = (as->kind == RT_ARG_BUF_RO);
            arg_rid[a] = rid;
            state_set_ptr(&init, c, (uint8_t)rid, 0, 0);
            if (fn.n_thresh < MAX_THRESH) fn.thresholds[fn.n_thresh++] = as->cap_bytes;
        } else if (as->kind == RT_ARG_SCALAR) {
            int64_t lo = as->lo, hi = as->hi;
            if (as->le_cap_of_arg >= 0 && as->le_cap_of_arg < ct->n_args) {
                int64_t div = as->elem_size > 0 ? as->elem_size : 1;
                int64_t cap_lim = ct->args[as->le_cap_of_arg].cap_bytes / div;
                if (cap_lim < hi) hi = cap_lim;
            }
            state_set_range(&init, c, lo, hi);
            if (hi < INT64_MAX && fn.n_thresh < MAX_THRESH) fn.thresholds[fn.n_thresh++] = hi;
        }
    }
    /* Standard thresholds + user thresholds */
    const int64_t std_th[] = {0, 1, 2, 4, 8, 16, 64, 256, 1024, 4096};
    for (size_t i = 0; i < sizeof(std_th)/sizeof(std_th[0]) && fn.n_thresh < MAX_THRESH; i++)
        fn.thresholds[fn.n_thresh++] = std_th[i];
    for (int i = 0; i < ct->n_thresholds && fn.n_thresh < MAX_THRESH; i++)
        fn.thresholds[fn.n_thresh++] = ct->thresholds[i];

    /* Lift decoded blocks & instructions */
    for (int b = 0; b < dp->n_blocks; b++) {
        const DecBlock *db = &dp->blocks[b];
        Block *blk = &fn.blocks[b];
        blk->id = b;
        blk->succ_true = db->succ_true;
        blk->succ_false = db->succ_false;
        blk->br_cc = dcc_to_prod_cc(db->br_cc);

        for (int ii = db->start_insn; ii < db->end_insn; ii++) {
            const DecInsn *di = &dp->insns[ii];
            if (di->op == DI_JMP || di->op == DI_JCC || di->op == DI_RET || di->op == DI_NOP) continue;
            if (blk->n_insns + 2 > MAX_INSNS) {
                res->obl6_ok = res->obl7_ok = false; res->obl6_fails = 1;
                snprintf(res->diag, sizeof(res->diag), "block %d exceeds MAX_INSNS", b);
                return;
            }
            Insn in; memset(&in, 0, sizeof(in));
            in.w = di->w; in.dst_w = di->dst_w;
            in.dst = (di->dst >= 0) ? reg2cell[di->dst] : -1;
            in.src = (di->src >= 0) ? reg2cell[di->src] : -1;
            in.idx = (di->idx >= 0) ? reg2cell[di->idx] : -1;
            in.scale = di->scale; in.imm = di->imm;
            in.cc = dcc_to_prod_cc(di->cc);

            switch (di->op) {
            case DI_MOV:      in.op = OP_MOV; break;
            case DI_MOVI:     in.op = OP_MOVI; break;
            case DI_MOVZX:    in.op = OP_MOVZX; break;
            case DI_MOVSX:    in.op = OP_MOVSX; break;
            case DI_ADD:      in.op = OP_ADD; break;
            case DI_ADDI:     in.op = OP_ADDI; break;
            case DI_SUB:      in.op = OP_SUB; break;
            case DI_SUBI:     in.op = OP_SUBI; break;
            case DI_INC:      in.op = OP_INC; break;
            case DI_DEC:      in.op = OP_DEC; break;
            case DI_IMUL:     in.op = OP_IMUL; break;
            case DI_IMULI:
                if (in.dst != in.src) {
                    Insn mv = {.op=OP_MOV, .w=di->w, .dst=in.dst, .src=in.src, .idx=-1, .scale=1};
                    blk->insns[blk->n_insns++] = mv;
                }
                in.op = OP_IMULI; in.src = -1; break;
            case DI_SHL:      in.op = OP_SHL; break;
            case DI_SHR:      in.op = OP_SHR; break;
            case DI_SAR:      in.op = OP_SAR; break;
            case DI_ANDI:     in.op = OP_ANDI; break;
            case DI_XOR_ZERO: in.op = OP_MOVI; in.w = 64; in.imm = 0; in.src = -1; break;
            case DI_OPAQUE_ALU:
                /* Sound over-approximation: dst becomes top scalar, flags cleared */
                in.op = OP_ANDI; in.w = di->w; in.imm = (di->w == 32) ? 0xAAAAAAAA : (int64_t)0xAAAAAAAAAAAAAAAAULL; break;
            case DI_LEA:      in.op = OP_LEA; break;
            case DI_CMP:      in.op = OP_CMP; break;
            case DI_CMPI:     in.op = OP_CMPI; break;
            case DI_TEST:     in.op = OP_TEST; break;
            case DI_CMOV:     in.op = OP_CMOV; break;
            case DI_SETCC:    in.op = OP_SETCC; break;
            case DI_LOAD:     in.op = OP_LOAD; break;
            case DI_STORE:    in.op = OP_STORE; break;
            default:          in.op = OP_NOP; break;
            }
            blk->insns[blk->n_insns++] = in;
        }
    }

    VerifyResult vr = verify_core(&fn, &init, closed);
    res->obl6_ok = vr.obl6_ok; res->obl6_fails = vr.obl6_fails;
    res->obl7_ok = vr.obl7_ok; res->obl7_fails = vr.obl7_fails;
    res->rq4_conv_ok = true;

    /* Post-fixpoint audit: Read-Only Capability Confinement + Stack Balance at every RET */
    int ro_fails = 0, stk_fails = 0;
    int rsp_cell = reg2cell[4];
    for (int b = 0; b < fn.n_blocks; b++) {
        if (closed[b].bot) continue;
        State cur = closed[b];
        for (int k = 0; k < fn.blocks[b].n_insns; k++) {
            const Insn *in = &fn.blocks[b].insns[k];
            if (in->op == OP_STORE) {
                uint8_t rid = cur.reg[in->dst];
                if (rid < fn.n_regions && reg_ro[rid]) ro_fails++;
            }
            exec_insn(&cur, &fn, in, false, NULL, NULL);
        }
        if (dp->blocks[b].ends_in_ret && !cur.bot) {
            if (cur.reg[rsp_cell] != REG_STACK || cur.iv[rsp_cell].s64_lo != 0 || cur.iv[rsp_cell].s64_hi != 0)
                stk_fails++;
        }
    }
    res->ro_cap_fails = ro_fails; res->ro_cap_ok = (ro_fails == 0);
    res->abi_stack_fails = stk_fails; res->abi_stack_ok = (stk_fails == 0);
    (void)arg_rid;
}

/* Lift DecodedProg -> arf_verify_rq4_hardened Rq4Func + verify */
static void verify_via_rq4(const DecodedProg *dp, const RtContract *ct, RtAdmitResult *res) {
    static Rq4Func fn;
    static Rq4State init;
    memset(&fn, 0, sizeof(fn));
    fn.name = ct->name;

    int reg2cell[16];
    for (int r = 0; r < 16; r++) reg2cell[r] = -1;
    uint16_t live = dp->used_reg_mask | (1u << 0) | (1u << 4);
    for (int a = 0; a < ct->n_args && a < 6; a++) {
        if (ct->args[a].kind != RT_ARG_UNUSED) live |= (uint16_t)(1u << SYSV_ARG_REGS[a]);
    }
    int nc = 0;
    for (int r = 0; r < 16; r++) if ((live >> r) & 1u) reg2cell[r] = nc++;
    if (nc + 1 > RQ4_MAX_V || dp->n_blocks > RQ4_MAX_BB) {
        res->obl6_ok = res->obl7_ok = res->rq4_conv_ok = false; res->rq4_conv_fails = 1;
        snprintf(res->diag, sizeof(res->diag), "RQ4 cell/block budget exceeded (cells=%d bb=%d)", nc, dp->n_blocks);
        return;
    }

    fn.n_cells = nc;
    fn.n_bb = dp->n_blocks;
    fn.entry = 0;
    fn.n_regs = 2;
    fn.regs[0] = (Rq4Reg){"SCALAR", 0, false};
    fn.regs[1] = (Rq4Reg){"STACK", 4096, false};

    bool reg_ro[RQ4_MAX_REG];
    memset(reg_ro, 0, sizeof(reg_ro));
    rq4_init_top(&init, nc);
    rq4_set_range(&init, reg2cell[4], 0, 0); init.reg[reg2cell[4]] = R_STACK;

    for (int a = 0; a < ct->n_args && a < 6; a++) {
        const RtArgSpec *as = &ct->args[a];
        int c = reg2cell[SYSV_ARG_REGS[a]];
        if (as->kind == RT_ARG_BUF_RO || as->kind == RT_ARG_BUF_RW) {
            if (fn.n_regs >= RQ4_MAX_REG) { res->obl6_ok = false; res->obl6_fails = 1; return; }
            int rid = fn.n_regs++;
            fn.regs[rid] = (Rq4Reg){"CAP", as->cap_bytes, false};
            reg_ro[rid] = (as->kind == RT_ARG_BUF_RO);
            rq4_set_range(&init, c, 0, 0); init.reg[c] = (uint8_t)rid;
            if (fn.n_th < RQ4_MAX_TH) fn.th[fn.n_th++] = as->cap_bytes;
        } else if (as->kind == RT_ARG_SCALAR) {
            int64_t lo = as->lo, hi = as->hi;
            if (as->le_cap_of_arg >= 0 && as->le_cap_of_arg < ct->n_args) {
                int64_t div = as->elem_size > 0 ? as->elem_size : 1;
                int64_t cap_lim = ct->args[as->le_cap_of_arg].cap_bytes / div;
                if (cap_lim < hi) hi = cap_lim;
            }
            rq4_set_range(&init, c, lo, hi);
            if (hi < INT64_MAX && fn.n_th < RQ4_MAX_TH) fn.th[fn.n_th++] = hi;
        }
    }
    const int64_t std_th[] = {0, 1, 4, 8, 16, 64, 256, 1024, 4096};
    for (size_t i = 0; i < sizeof(std_th)/sizeof(std_th[0]) && fn.n_th < RQ4_MAX_TH; i++)
        fn.th[fn.n_th++] = std_th[i];

    bool cc_ok = true;
    int conv_extra_fails = 0;
    for (int b = 0; b < dp->n_blocks; b++) {
        const DecBlock *db = &dp->blocks[b];
        Rq4Blk *blk = &fn.bb[b];
        blk->st = db->succ_true; blk->sf = db->succ_false;
        blk->cc = dcc_to_rq4_cc(db->br_cc, &cc_ok);
        if (!cc_ok) conv_extra_fails++;

        for (int ii = db->start_insn; ii < db->end_insn; ii++) {
            const DecInsn *di = &dp->insns[ii];
            if (di->op == DI_JMP || di->op == DI_JCC || di->op == DI_RET || di->op == DI_NOP) continue;
            if (blk->n_insns + 2 > RQ4_MAX_IN) { conv_extra_fails++; break; }
            Rq4Insn in; memset(&in, 0, sizeof(in));
            in.w = di->w;
            in.dst = (di->dst >= 0) ? reg2cell[di->dst] : -1;
            in.src = (di->src >= 0) ? reg2cell[di->src] : -1;
            in.idx = (di->idx >= 0) ? reg2cell[di->idx] : -1;
            in.scale = di->scale; in.imm = di->imm;
            in.cc = dcc_to_rq4_cc(di->cc, &cc_ok);

            switch (di->op) {
            case DI_MOV:   in.op = Q_MOV; break;
            case DI_MOVI:  in.op = Q_MOVI; break;
            case DI_ADD:   in.op = Q_ADD; break;
            case DI_ADDI:  in.op = Q_ADDI; break;
            case DI_SUB:   in.op = Q_SUB; break;
            case DI_SUBI:  in.op = Q_SUBI; break;
            case DI_INC:   in.op = Q_INC; break;
            case DI_DEC:   in.op = Q_DEC; break;
            case DI_IMUL:  in.op = Q_IMUL; break;
            case DI_SHL:   in.op = Q_SHL; break;
            case DI_SHR:   in.op = Q_SHR; break;
            case DI_ANDI:  in.op = Q_ANDI; break;
            case DI_XOR_ZERO: in.op = Q_MOVI; in.w = 64; in.imm = 0; in.src = -1; break;
            case DI_LEA:   in.op = Q_LEA; break;
            case DI_CMP:   in.op = Q_CMP; break;
            case DI_CMPI:  in.op = Q_CMPI; break;
            case DI_TEST:
                if (in.dst == in.src) { in.op = Q_CMPI; in.imm = 0; in.src = -1; }
                else { conv_extra_fails++; continue; }
                break;
            case DI_CMOV:  in.op = Q_CMOV; break;
            case DI_LOAD:  in.op = Q_LOAD; break;
            case DI_STORE: in.op = Q_STORE; break;
            default:       conv_extra_fails++; continue; /* Outside RQ4 subset (SAR/MOVSX/SETCC/etc.) */
            }
            blk->in[blk->n_insns++] = in;
        }
    }

    Rq4Res rr = rq4_verify(&fn, &init);
    res->rq4_conv_fails = rr.conv_fails + conv_extra_fails;
    res->rq4_conv_ok = (res->rq4_conv_fails == 0);
    res->obl6_ok = rr.obl6_ok; res->obl6_fails = rr.obl6_fails;
    res->obl7_ok = rr.obl7_ok; res->obl7_fails = rr.obl7_fails;

    /* Native RQ4 RO-capability + ABI stack-balance audit directly over rq4_last_inv (zero dependency on prod verifier!) */
    int ro_fails = 0, stk_fails = 0;
    int rsp_cell = reg2cell[4];
    for (int b = 0; b < fn.n_bb; b++) {
        if (rq4_last_inv[b].bot) continue;
        Rq4State cur = rq4_last_inv[b];
        for (int k = 0; k < fn.bb[b].n_insns; k++) {
            const Rq4Insn *in = &fn.bb[b].in[k];
            if (in->op == Q_STORE && in->dst >= 0) {
                uint8_t rid = cur.reg[in->dst];
                if (rid >= 2 && rid < RQ4_MAX_REG && reg_ro[rid]) ro_fails++;
                else if (rid == R_TOP || rid == R_SCALAR) ro_fails++;
            }
            rq4_step(&cur, &fn, in, false, NULL, NULL);
        }
        if (dp->blocks[b].ends_in_ret && !cur.bot) {
            if (cur.reg[rsp_cell] != R_STACK || cur.iv[rsp_cell].s64_lo != 0 || cur.iv[rsp_cell].s64_hi != 0)
                stk_fails++;
        }
    }
    res->ro_cap_fails = ro_fails; res->ro_cap_ok = (ro_fails == 0);
    res->abi_stack_fails = stk_fails; res->abi_stack_ok = (stk_fails == 0);
}

void rt_dir_init(RtCapDirectory *dir) { memset(dir, 0, sizeof(*dir)); }

void rt_dir_destroy(RtCapDirectory *dir) {
    for (int i = 0; i < dir->n_entries; i++) {
        if (dir->entries[i].active) {
            if (dir->entries[i].rx_addr && dir->entries[i].rx_addr != MAP_FAILED)
                munmap(dir->entries[i].rx_addr, dir->entries[i].map_len);
            if (dir->entries[i].memfd >= 0) close(dir->entries[i].memfd);
            dir->entries[i].active = false;
        }
    }
    dir->n_entries = 0;
}

RtAdmitResult rt_admit_bytes(RtCapDirectory *dir, const RtContract *contract,
                             const uint8_t *raw_bytes, size_t len, RtVerifierMode mode) {
    RtAdmitResult res;
    memset(&res, 0, sizeof(res));
    res.dir_slot = -1;
    res.code_bytes = (int)len;
    double t_start = rt_now_ms();

    if (!raw_bytes || len == 0 || len > DEC_MAX_CODE_BYTES) {
        res.decode_err = (len == 0) ? DEC_ERR_EMPTY : DEC_ERR_TOO_LARGE;
        snprintf(res.diag, sizeof(res.diag), "invalid code size %zu", len);
        return res;
    }

    /* STEP 1: SEAL-BEFORE-VERIFY (Zero W^X TOCTOU Window) */
    size_t page_sz = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_len = ((len + page_sz - 1) / page_sz) * page_sz;
    int fd = memfd_create(contract->name, MFD_CLOEXEC | MFD_ALLOW_SEALING);
    if (fd < 0) { snprintf(res.diag, sizeof(res.diag), "memfd_create failed errno=%d", errno); return res; }
    if (ftruncate(fd, (off_t)map_len) != 0) {
        snprintf(res.diag, sizeof(res.diag), "ftruncate failed errno=%d", errno); close(fd); return res;
    }
    /* Write raw bytes into memfd, pad tail with 0xCC (INT3 trap) */
    void *wr_map = mmap(NULL, map_len, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (wr_map == MAP_FAILED) {
        snprintf(res.diag, sizeof(res.diag), "mmap RW failed errno=%d", errno); close(fd); return res;
    }
    memset(wr_map, 0xCC, map_len);
    memcpy(wr_map, raw_bytes, len);
    munmap(wr_map, map_len); /* Unmap writable alias BEFORE sealing */

    /* Apply all 4 kernel seals: SHRINK | GROW | WRITE | SEAL (0xf) */
    int wanted_seals = F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE | F_SEAL_SEAL;
    if (fcntl(fd, F_ADD_SEALS, wanted_seals) != 0) {
        snprintf(res.diag, sizeof(res.diag), "F_ADD_SEALS failed errno=%d", errno); close(fd); return res;
    }
    int got_seals = fcntl(fd, F_GET_SEALS);
    res.seals_verified = got_seals;
    if ((got_seals & wanted_seals) != wanted_seals) {
        snprintf(res.diag, sizeof(res.diag), "seal verification failed got=0x%x", got_seals); close(fd); return res;
    }

    /* Map READ-ONLY from sealed memfd — verification inspects ONLY these immutable bytes! */
    const uint8_t *ro_bytes = (const uint8_t *)mmap(NULL, map_len, PROT_READ, MAP_SHARED, fd, 0);
    if (ro_bytes == MAP_FAILED) {
        snprintf(res.diag, sizeof(res.diag), "mmap RO failed errno=%d", errno); close(fd); return res;
    }
    res.fnv64_digest = fnv1a_64(ro_bytes, len);
    double t_sealed = rt_now_ms();
    res.seal_ms = t_sealed - t_start;

    /* STEP 2: POST-ASSEMBLY BYTE DECODE & CFI BITMAP ON IMMUTABLE SEALED BYTES */
    static DecodedProg dp;
    bool dec_ok = x86_decode_and_build_cfg(ro_bytes, len, false, &dp);
    double t_decoded = rt_now_ms();
    res.decode_ms = t_decoded - t_sealed;
    res.decode_err = dp.err;
    res.n_insns = dp.n_insns;
    res.n_blocks = dp.n_blocks;

    if (!dec_ok) {
        snprintf(res.diag, sizeof(res.diag), "DECODE_REJECT[%s]: %s", dec_error_name(dp.err), dp.err_msg);
        munmap((void *)ro_bytes, map_len); close(fd);
        res.total_admit_ms = rt_now_ms() - t_start;
        return res;
    }

    /* STEP 3: SOLVER-FREE STATIC VERIFICATION (OBL-6 + OBL-7 + RO-CAP + ABI-STACK) */
    if (mode == RT_VERIFIER_PROD) verify_via_prod(&dp, contract, &res);
    else verify_via_rq4(&dp, contract, &res);
    double t_verified = rt_now_ms();
    res.verify_ms = t_verified - t_decoded;

    munmap((void *)ro_bytes, map_len);

    bool all_ok = res.obl6_ok && res.obl7_ok && res.ro_cap_ok && res.abi_stack_ok && res.rq4_conv_ok;
    if (!all_ok) {
        snprintf(res.diag, sizeof(res.diag), "VERIFY_REJECT(obl6=%d obl7=%d ro=%d stk=%d conv=%d)",
                 res.obl6_fails, res.obl7_fails, res.ro_cap_fails, res.abi_stack_fails, res.rq4_conv_fails);
        close(fd);
        res.total_admit_ms = rt_now_ms() - t_start;
        return res;
    }

    /* STEP 4: PROMOTE SEALED IMMUTABLE MEMFD TO RX & PUBLISH IMMUTABLE VERSIONED DIR ENTRY */
    if (dir->n_entries >= RT_MAX_DIR_ENTRIES) {
        snprintf(res.diag, sizeof(res.diag), "directory full"); close(fd);
        res.total_admit_ms = rt_now_ms() - t_start;
        return res;
    }
    void *rx_addr = mmap(NULL, map_len, PROT_READ | PROT_EXEC, MAP_SHARED, fd, 0);
    if (rx_addr == MAP_FAILED) {
        snprintf(res.diag, sizeof(res.diag), "mmap RX failed errno=%d", errno); close(fd);
        res.total_admit_ms = rt_now_ms() - t_start;
        return res;
    }

    int next_ver = 1;
    for (int i = 0; i < dir->n_entries; i++) {
        if (dir->entries[i].active && strcmp(dir->entries[i].name, contract->name) == 0)
            if (dir->entries[i].version >= next_ver) next_ver = dir->entries[i].version + 1;
    }
    int slot = dir->n_entries++;
    RtDirEntry *e = &dir->entries[slot];
    e->active = true;
    snprintf(e->name, sizeof(e->name), "%s", contract->name);
    e->version = next_ver;
    e->digest = res.fnv64_digest;
    e->memfd = fd;
    e->rx_addr = rx_addr;
    e->map_len = map_len;
    e->code_len = len;
    e->contract = *contract;
    e->mode = mode;

    res.accepted = true;
    res.dir_slot = slot;
    res.version = next_ver;
    res.total_admit_ms = rt_now_ms() - t_start;
    snprintf(res.diag, sizeof(res.diag), "PROVED_AND_SEALED v%d (seals=0x%x, %d insns, %d bb)",
             next_ver, res.seals_verified, res.n_insns, res.n_blocks);
    return res;
}

const RtDirEntry *rt_dir_lookup_latest(const RtCapDirectory *dir, const char *name) {
    const RtDirEntry *best = NULL;
    for (int i = 0; i < dir->n_entries; i++) {
        if (dir->entries[i].active && strcmp(dir->entries[i].name, name) == 0) {
            if (!best || dir->entries[i].version > best->version) best = &dir->entries[i];
        }
    }
    return best;
}

const RtDirEntry *rt_dir_lookup_version(const RtCapDirectory *dir, const char *name, int version) {
    for (int i = 0; i < dir->n_entries; i++) {
        if (dir->entries[i].active && strcmp(dir->entries[i].name, name) == 0 && dir->entries[i].version == version)
            return &dir->entries[i];
    }
    return NULL;
}

bool rt_guard_buf_alloc(RtGuardBuf *gb, size_t cap_bytes) {
    memset(gb, 0, sizeof(*gb));
    size_t pgsz = (size_t)sysconf(_SC_PAGESIZE);
    size_t data_pages = ((cap_bytes + pgsz - 1) / pgsz) * pgsz;
    if (data_pages == 0) data_pages = pgsz;
    size_t total = data_pages + 2 * pgsz;
    void *base = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) return false;
    void *data = (uint8_t *)base + pgsz;
    if (mprotect(data, data_pages, PROT_READ | PROT_WRITE) != 0) {
        munmap(base, total); return false;
    }
    gb->alloc_base = base;
    gb->alloc_len = total;
    gb->data = data;
    gb->cap_bytes = cap_bytes;
    gb->readonly = false;
    return true;
}

void rt_guard_buf_set_ro(RtGuardBuf *gb, bool ro) {
    size_t pgsz = (size_t)sysconf(_SC_PAGESIZE);
    size_t data_pages = gb->alloc_len - 2 * pgsz;
    mprotect(gb->data, data_pages, ro ? PROT_READ : (PROT_READ | PROT_WRITE));
    gb->readonly = ro;
}

void rt_guard_buf_free(RtGuardBuf *gb) {
    if (gb->alloc_base && gb->alloc_base != MAP_FAILED) munmap(gb->alloc_base, gb->alloc_len);
    memset(gb, 0, sizeof(*gb));
}

typedef uint64_t (*native_fn6_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool rt_exec_verified(const RtDirEntry *entry, const uint64_t args[6],
                      const RtGuardBuf *bufs[6], uint64_t *ret_out, double *exec_ns_out) {
    if (!entry || !entry->active || !entry->rx_addr) return false;
    uint64_t call_args[6] = {0};
    const RtContract *ct = &entry->contract;
    for (int i = 0; i < ct->n_args && i < 6; i++) {
        const RtArgSpec *as = &ct->args[i];
        if (as->kind == RT_ARG_BUF_RO || as->kind == RT_ARG_BUF_RW) {
            if (!bufs || !bufs[i] || !bufs[i]->data || (int64_t)bufs[i]->cap_bytes < as->cap_bytes) return false;
            if (as->kind == RT_ARG_BUF_RW && bufs[i]->readonly) return false;
            call_args[i] = (uint64_t)(uintptr_t)bufs[i]->data;
        } else if (as->kind == RT_ARG_SCALAR) {
            int64_t v = (int64_t)args[i];
            int64_t hi = as->hi;
            if (as->le_cap_of_arg >= 0 && as->le_cap_of_arg < ct->n_args) {
                int64_t div = as->elem_size > 0 ? as->elem_size : 1;
                int64_t cap_lim = ct->args[as->le_cap_of_arg].cap_bytes / div;
                if (cap_lim < hi) hi = cap_lim;
            }
            if (v < as->lo || v > hi) return false;
            call_args[i] = args[i];
        }
    }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    native_fn6_t fn = (native_fn6_t)entry->rx_addr;
    uint64_t rv = fn(call_args[0], call_args[1], call_args[2], call_args[3], call_args[4], call_args[5]);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    if (ret_out) *ret_out = rv;
    if (exec_ns_out) *exec_ns_out = (double)(t1.tv_sec - t0.tv_sec) * 1e9 + (double)(t1.tv_nsec - t0.tv_nsec);
    return true;
}
