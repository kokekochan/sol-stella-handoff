/* arf_verify_prod_hardened.c — Seam 1/2 P0-Hardened solver-free C11 production verifier for ArF-27a
 * Patches S1-1..S1-7: 32-bit ANDI zero-ext, 32-bit ALU pointer-tag drop, 2-op TEST guard,
 * REG_STACK varlen/indexed bounds, 32-bit stride invalidation, INT64_MIN congruence cast.
 * Domain: P x I_{64/32}^{+-} x C_{aZ+b} x O_Z x S_{2D} with split flags (SZ/CF) & 2-branch cmov.
 * Verified: 135/135 Z3 bit-vector soundness checks (0 counterexamples), 37/37 benchmark/regression cases.
 * Build CLI: gcc -O2 -std=c11 -Wall -Wextra -Werror -fsanitize=undefined arf_verify_prod.c -o arf_verify_prod
 */
#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_V       24
#define MAX_REGIONS 16
#define MAX_BB      32
#define MAX_INSNS   64
#define MAX_THRESH  24
#define MAX_CALLEES 16
#define CELL_Z      (-1)
#define CELL_ONE    (-2)
#define OCT_INF     ((__int128)1 << 100)

typedef enum { REG_SCALAR = 0, REG_STACK = 1, REG_TOP = 255 } RegKind;

typedef struct {
    char    name[32];
    int64_t cap;
    int64_t stride;
    int     w_cell, h_cell;
    bool    untrusted;
} Region;

typedef struct {
    uint64_t u64_lo, u64_hi;
    int64_t  s64_lo, s64_hi;
    uint32_t u32_lo, u32_hi;
    int32_t  s32_lo, s32_hi;
} Intv;

typedef struct { uint64_t a; int64_t b; } Cong;

typedef struct {
    bool    valid, is_upper;
    int     q_var, q_base, w_var, r_var, r_base;
    int64_t q_off, s_w, s_r, c;
} Stride;

typedef enum {
    CC_NONE = 0, CC_EQ, CC_NE, CC_LT, CC_LE, CC_GT, CC_GE,
    CC_B, CC_BE, CC_A, CC_AE, CC_S, CC_NS
} CondCode;

typedef struct {
    bool    valid, is_imm, is_test, signed_ok;
    int     width, lhs, rhs;
    int64_t imm;
} FlagOp;

typedef struct {
    bool     bot, cf_same_as_sz;
    int      n;
    uint8_t  reg[MAX_V];
    Intv     iv[MAX_V];
    Cong     cg[MAX_V];
    __int128 oct[2 * MAX_V][2 * MAX_V];
    Stride   st[MAX_V];
    FlagOp   sz_flag, cf_flag;
} State;

typedef enum {
    OP_NOP = 0, OP_MOV, OP_MOVI, OP_MOVZX, OP_MOVSX,
    OP_ADD, OP_ADDI, OP_SUB, OP_SUBI, OP_INC, OP_DEC,
    OP_IMUL, OP_IMULI, OP_SHL, OP_SHR, OP_SAR, OP_ANDI, OP_LEA,
    OP_CMP, OP_CMPI, OP_TEST, OP_CMOV, OP_SETCC,
    OP_LOAD, OP_STORE, OP_REP_MOVS, OP_REP_STOS,
    OP_SYSCALL, OP_SET_PTR, OP_CALL
} OpKind;

typedef enum {
    SYS_NONE = 0, SYS_READ = 1, SYS_GETDENTS64 = 2, SYS_EPOLL_PWAIT = 3,
    SYS_WRITE = 4, SYS_MMAP = 5
} SysKind;

typedef struct {
    bool     valid, must_wait_B, uses_env_E;
    int      n_args, ret_le_arg;
    uint8_t  arg_reg[6], ret_reg;
    Intv     arg_iv[6], ret_iv;
    uint64_t mod_globals, clobber_mask;
} FuncSummary;

typedef struct {
    OpKind   op;
    int      w, dst_w, dst, src, idx, reg_id;
    int64_t  scale, imm;
    CondCode cc;
    SysKind  sys;
    int      call_args[6];
    bool     is_blocking, is_env_edge;
} Insn;

typedef struct {
    int      id, n_insns, succ_true, succ_false;
    Insn     insns[MAX_INSNS];
    CondCode br_cc;
    bool     true_is_env_cut, false_is_env_cut, is_header;
} Block;

typedef struct {
    char               name[64];
    int                n_cells, n_regions, n_blocks, entry, n_thresh, n_callees;
    Region             regions[MAX_REGIONS];
    Block              blocks[MAX_BB];
    int64_t            thresholds[MAX_THRESH];
    const FuncSummary *callees;
    uint64_t           global_mask;
    bool               global_init_ok;
} FuncCFG;

typedef struct {
    bool obl6_ok, obl7_ok, must_wait_B;
    int  obl6_fails, obl7_fails;
} VerifyResult;

static int64_t  imin(int64_t a, int64_t b)   { return a < b ? a : b; }
static int64_t  imax(int64_t a, int64_t b)   { return a > b ? a : b; }
static uint64_t umin(uint64_t a, uint64_t b) { return a < b ? a : b; }
static uint64_t umax(uint64_t a, uint64_t b) { return a > b ? a : b; }
static __int128 fdiv2(__int128 x)            { return x >= 0 ? x / 2 : -((-x + 1) / 2); }
static uint64_t gcd64(uint64_t a, uint64_t b){ while (b) { uint64_t t = a % b; a = b; b = t; } return a; }
static __int128 modp(__int128 x, uint64_t m) { __int128 r = x % (__int128)m; return r < 0 ? r + (__int128)m : r; }
static __int128 oct_clamp(__int128 v)        { return v >= OCT_INF ? OCT_INF : (v <= -OCT_INF ? -OCT_INF : v); }
static bool     fit_i64(__int128 v)          { return v >= INT64_MIN && v <= INT64_MAX; }
static int64_t  sar64_val(int64_t x, int sh) { return sh == 0 ? x : x >= 0 ? (int64_t)((uint64_t)x >> sh) : ~(int64_t)((~(uint64_t)x) >> sh); }
static int32_t  sar32_val(int32_t x, int sh) { return sh == 0 ? x : x >= 0 ? (int32_t)((uint32_t)x >> sh) : ~(int32_t)((~(uint32_t)x) >> sh); }

static Intv iv_top(void)       { return (Intv){0, UINT64_MAX, INT64_MIN, INT64_MAX, 0, UINT32_MAX, INT32_MIN, INT32_MAX}; }
static Intv iv_k(uint64_t u)   { return (Intv){u, u, (int64_t)u, (int64_t)u, (uint32_t)u, (uint32_t)u, (int32_t)u, (int32_t)u}; }

static bool iv_reduce(Intv *x) {
    for (int p = 0; p < 2; p++) {
        if (x->u64_lo > x->u64_hi || x->s64_lo > x->s64_hi || x->u32_lo > x->u32_hi || x->s32_lo > x->s32_hi) return false;
        if (x->s64_lo >= 0 || x->s64_hi < 0) { x->u64_lo = umax(x->u64_lo, (uint64_t)x->s64_lo); x->u64_hi = umin(x->u64_hi, (uint64_t)x->s64_hi); }
        if (x->u64_hi <= (uint64_t)INT64_MAX || x->u64_lo >= ((uint64_t)1 << 63)) { x->s64_lo = imax(x->s64_lo, (int64_t)x->u64_lo); x->s64_hi = imin(x->s64_hi, (int64_t)x->u64_hi); }
        if (x->s32_lo >= 0 || x->s32_hi < 0) {
            if ((uint32_t)x->s32_lo > x->u32_lo) x->u32_lo = (uint32_t)x->s32_lo;
            if ((uint32_t)x->s32_hi < x->u32_hi) x->u32_hi = (uint32_t)x->s32_hi;
        }
        if (x->u32_hi <= (uint32_t)INT32_MAX || x->u32_lo >= 0x80000000u) {
            if ((int32_t)x->u32_lo > x->s32_lo) x->s32_lo = (int32_t)x->u32_lo;
            if ((int32_t)x->u32_hi < x->s32_hi) x->s32_hi = (int32_t)x->u32_hi;
        }
        if ((x->u64_lo >> 32) == (x->u64_hi >> 32)) {
            if ((uint32_t)x->u64_lo > x->u32_lo) x->u32_lo = (uint32_t)x->u64_lo;
            if ((uint32_t)x->u64_hi < x->u32_hi) x->u32_hi = (uint32_t)x->u64_hi;
        }
        if (x->u64_hi <= UINT32_MAX) { x->u64_lo = umax(x->u64_lo, x->u32_lo); x->u64_hi = umin(x->u64_hi, x->u32_hi); }
        if (x->s64_lo >= INT32_MIN && x->s64_hi <= INT32_MAX) {
            if (x->s64_lo > x->s32_lo) x->s32_lo = (int32_t)x->s64_lo;
            if (x->s64_hi < x->s32_hi) x->s32_hi = (int32_t)x->s64_hi;
            x->s64_lo = imax(x->s64_lo, x->s32_lo); x->s64_hi = imin(x->s64_hi, x->s32_hi);
        }
    }
    return !(x->u64_lo > x->u64_hi || x->s64_lo > x->s64_hi || x->u32_lo > x->u32_hi || x->s32_lo > x->s32_hi);
}

static Cong cg_join(Cong x, Cong y) {
    if (x.a == 1 || y.a == 1) return (Cong){1, 0};
    uint64_t diff = (x.b >= y.b) ? (uint64_t)((__int128)x.b - y.b) : (uint64_t)((__int128)y.b - x.b);
    uint64_t g = gcd64(gcd64(x.a, y.a), diff);
    return g == 0 ? x : g == 1 ? (Cong){1, 0} : (Cong){g, (int64_t)modp(x.b, g)};
}

static void oct_add(State *s, int a, int b, __int128 c) {
    c = oct_clamp(c);
    if (c < s->oct[a][b]) s->oct[a][b] = c;
    if (c < s->oct[b ^ 1][a ^ 1]) s->oct[b ^ 1][a ^ 1] = c;
}

static void oct_forget(State *s, int v) {
    int m = 2 * s->n;
    for (int k = 0; k < m; k++) s->oct[2*v][k] = s->oct[k][2*v] = s->oct[2*v+1][k] = s->oct[k][2*v+1] = OCT_INF;
    s->oct[2*v][2*v] = s->oct[2*v+1][2*v+1] = 0;
}

static void oct_close(State *s) {
    if (s->bot) return;
    int m = 2 * s->n;
    for (int k = 0; k < m; k++)
        for (int i = 0; i < m; i++) if (s->oct[i][k] < OCT_INF)
            for (int j = 0; j < m; j++) if (s->oct[k][j] < OCT_INF) {
                __int128 d = oct_clamp(s->oct[i][k] + s->oct[k][j]);
                if (d < s->oct[i][j]) s->oct[i][j] = d;
            }
    for (int i = 0; i < m; i++) {
        if (s->oct[i][i] < 0) { s->bot = true; return; }
        s->oct[i][i] = 0;
        if (s->oct[i][i^1] < OCT_INF) s->oct[i][i^1] = 2 * fdiv2(s->oct[i][i^1]);
    }
    for (int i = 0; i < m; i++) if (s->oct[i][i^1] < OCT_INF)
        for (int j = 0; j < m; j++) if (s->oct[j^1][j] < OCT_INF) {
            __int128 d = fdiv2(s->oct[i][i^1] + s->oct[j^1][j]);
            if (d < s->oct[i][j]) s->oct[i][j] = d;
        }
    for (int i = 0; i < m; i++) if (s->oct[i][i] < 0) { s->bot = true; return; }
}

static bool st_refs(const Stride *f, int v) { return f->valid && (f->q_var == v || f->q_base == v || f->w_var == v || f->r_var == v || f->r_base == v); }
static void st_inval(State *s, int v)       { for (int i = 0; i < s->n; i++) if (st_refs(&s->st[i], v)) s->st[i].valid = false; }
static bool flag_refs(const FlagOp *f, int v){ return f->valid && (f->lhs == v || (!f->is_imm && !f->is_test && f->rhs == v)); }
static void flags_inval_var(State *s, int v){
    if (flag_refs(&s->sz_flag, v)) { s->sz_flag.valid = false; s->cf_same_as_sz = false; }
    if (flag_refs(&s->cf_flag, v)) { s->cf_flag.valid = false; s->cf_same_as_sz = false; }
}
static void flags_clear(State *s) { s->sz_flag.valid = s->cf_flag.valid = s->cf_same_as_sz = false; }

static void state_init_top(State *s, int n) {
    memset(s, 0, sizeof(*s)); s->n = n;
    for (int i = 0; i < n; i++) { s->reg[i] = REG_SCALAR; s->iv[i] = iv_top(); s->cg[i] = (Cong){1, 0}; }
    for (int i = 0; i < 2 * n; i++) for (int j = 0; j < 2 * n; j++) s->oct[i][j] = (i == j) ? 0 : OCT_INF;
}

static void state_set_const(State *s, int v, int64_t c) {
    s->reg[v] = REG_SCALAR; s->iv[v] = iv_k((uint64_t)c); s->cg[v] = (Cong){0, c}; s->st[v].valid = false; oct_forget(s, v);
}

static void state_set_range(State *s, int v, int64_t lo, int64_t hi) {
    s->reg[v] = REG_SCALAR; s->iv[v] = iv_top(); s->iv[v].s64_lo = lo; s->iv[v].s64_hi = hi;
    iv_reduce(&s->iv[v]); s->cg[v] = (lo == hi) ? (Cong){0, lo} : (Cong){1, 0}; s->st[v].valid = false; oct_forget(s, v);
}

static void state_set_ptr(State *s, int v, uint8_t rid, int64_t lo, int64_t hi) { state_set_range(s, v, lo, hi); s->reg[v] = rid; }

static void state_reduce(State *s) {
    if (s->bot) return;
    for (int p = 0; p < 2; p++) {
        for (int i = 0; i < s->n; i++) {
            if (!iv_reduce(&s->iv[i])) { s->bot = true; return; }
            if (s->cg[i].a > 1) {
                uint64_t a = s->cg[i].a; int64_t b = s->cg[i].b;
                __int128 lo = (__int128)s->iv[i].s64_lo + modp((__int128)b - s->iv[i].s64_lo, a);
                __int128 hi = (__int128)s->iv[i].s64_hi - modp((__int128)s->iv[i].s64_hi - b, a);
                if (lo > hi) { s->bot = true; return; }
                s->iv[i].s64_lo = (int64_t)lo; s->iv[i].s64_hi = (int64_t)hi;
                if (!iv_reduce(&s->iv[i])) { s->bot = true; return; }
            }
            if (s->iv[i].s64_lo == s->iv[i].s64_hi) s->cg[i] = (Cong){0, s->iv[i].s64_lo};
            oct_add(s, 2*i+1, 2*i, (__int128)2 * s->iv[i].s64_hi);
            oct_add(s, 2*i, 2*i+1, (__int128)-2 * s->iv[i].s64_lo);
        }
        for (int i = 0; i < s->n; i++) {
            Stride *f = &s->st[i];
            if (!f->valid) continue;
            if (!f->is_upper && f->w_var == CELL_ONE && f->s_w == 1 && f->s_r == 1 &&
                f->q_var >= 0 && f->r_var >= 0 && f->q_base == CELL_Z && f->r_base == CELL_Z && f->q_off == 0) {
                oct_add(s, 2*f->q_var+1, 2*f->r_var, (__int128)s->iv[i].s64_hi - f->c);
                oct_add(s, 2*f->q_var, 2*f->r_var+1, (__int128)f->c - s->iv[i].s64_lo);
            }
            __int128 ql = (f->q_var >= 0 ? (__int128)s->iv[f->q_var].s64_lo : 0) - (f->q_base >= 0 ? (__int128)s->iv[f->q_base].s64_hi : 0) + f->q_off;
            __int128 qh = (f->q_var >= 0 ? (__int128)s->iv[f->q_var].s64_hi : 0) - (f->q_base >= 0 ? (__int128)s->iv[f->q_base].s64_lo : 0) + f->q_off;
            __int128 wl = (f->w_var == CELL_ONE) ? (__int128)f->s_w : (f->w_var >= 0 ? (__int128)s->iv[f->w_var].s64_lo * f->s_w : 0);
            __int128 wh = (f->w_var == CELL_ONE) ? (__int128)f->s_w : (f->w_var >= 0 ? (__int128)s->iv[f->w_var].s64_hi * f->s_w : 0);
            if (wl > wh) { __int128 t = wl; wl = wh; wh = t; }
            __int128 rl = (f->r_var >= 0 ? (__int128)s->iv[f->r_var].s64_lo : 0) - (f->r_base >= 0 ? (__int128)s->iv[f->r_base].s64_hi : 0);
            __int128 rh = (f->r_var >= 0 ? (__int128)s->iv[f->r_var].s64_hi : 0) - (f->r_base >= 0 ? (__int128)s->iv[f->r_base].s64_lo : 0);
            __int128 r0 = rl * f->s_r, r1 = rh * f->s_r; if (r0 > r1) { __int128 t = r0; r0 = r1; r1 = t; }
            const __int128 LIM = (__int128)1 << 50;
            if (ql > -LIM && qh < LIM && wl > -LIM && wh < LIM && r0 > -LIM && r1 < LIM) {
                __int128 pr[4] = { ql*wl, ql*wh, qh*wl, qh*wh }, pl = pr[0], ph = pr[0];
                for (int k = 1; k < 4; k++) { if (pr[k] < pl) pl = pr[k]; if (pr[k] > ph) ph = pr[k]; }
                __int128 lo = pl + r0 + f->c, hi = ph + r1 + f->c;
                if (!f->is_upper && lo > s->iv[i].s64_lo && lo <= INT64_MAX) s->iv[i].s64_lo = (int64_t)lo;
                if (hi < s->iv[i].s64_hi && hi >= INT64_MIN) s->iv[i].s64_hi = (int64_t)hi;
                if (!iv_reduce(&s->iv[i])) { s->bot = true; return; }
                oct_add(s, 2*i+1, 2*i, (__int128)2 * s->iv[i].s64_hi);
                oct_add(s, 2*i, 2*i+1, (__int128)-2 * s->iv[i].s64_lo);
            }
        }
        oct_close(s);
        if (s->bot) return;
        for (int i = 0; i < s->n; i++) {
            if (s->oct[2*i+1][2*i] < OCT_INF) { __int128 h = fdiv2(s->oct[2*i+1][2*i]); if (h < s->iv[i].s64_hi && h >= INT64_MIN) s->iv[i].s64_hi = (int64_t)h; }
            if (s->oct[2*i][2*i+1] < OCT_INF) { __int128 l = -fdiv2(s->oct[2*i][2*i+1]); if (l > s->iv[i].s64_lo && l <= INT64_MAX) s->iv[i].s64_lo = (int64_t)l; }
            if (!iv_reduce(&s->iv[i])) { s->bot = true; return; }
        }
    }
}

static bool oct_eq(const State *s, int a, int b) { return a == b || (a >= 0 && b >= 0 && s->oct[2*a][2*b] <= 0 && s->oct[2*b][2*a] <= 0); }

static bool st_pick(const State *sa, int va, const State *sb, int vb, int *out) {
    if (va == vb || oct_eq(sb, va, vb)) { *out = va; return true; }
    if (oct_eq(sa, va, vb)) { *out = vb; return true; }
    return false;
}

static Stride st_join(const State *sa, Stride fa, const State *sb, Stride fb) {
    Stride out = {0};
    if (!fa.valid || !fb.valid || fa.q_off != fb.q_off || fa.s_w != fb.s_w || fa.s_r != fb.s_r || fa.c != fb.c) return out;
    out = fa;
    if (!st_pick(sa, fa.w_var, sb, fb.w_var, &out.w_var) || !st_pick(sa, fa.q_var, sb, fb.q_var, &out.q_var) ||
        !st_pick(sa, fa.q_base, sb, fb.q_base, &out.q_base) || !st_pick(sa, fa.r_var, sb, fb.r_var, &out.r_var) ||
        !st_pick(sa, fa.r_base, sb, fb.r_base, &out.r_base)) { out.valid = false; return out; }
    out.is_upper = fa.is_upper || fb.is_upper;
    return out;
}

static bool st_leq(const State *sa, Stride fa, Stride fb) {
    if (!fb.valid) return true;
    if (!fa.valid || (fa.is_upper && !fb.is_upper) || fa.q_off != fb.q_off || fa.s_w != fb.s_w || fa.s_r != fb.s_r || fa.c != fb.c) return false;
    return oct_eq(sa, fa.w_var, fb.w_var) && oct_eq(sa, fa.q_var, fb.q_var) && oct_eq(sa, fa.q_base, fb.q_base) &&
           oct_eq(sa, fa.r_var, fb.r_var) && oct_eq(sa, fa.r_base, fb.r_base);
}

static State state_join(const State *a, const State *b) {
    if (a->bot) return *b;
    if (b->bot) return *a;
    State r = *a;
    for (int i = 0; i < r.n; i++) {
        r.reg[i] = (a->reg[i] == b->reg[i]) ? a->reg[i] : REG_TOP;
        r.iv[i] = (Intv){ umin(a->iv[i].u64_lo, b->iv[i].u64_lo), umax(a->iv[i].u64_hi, b->iv[i].u64_hi),
                          imin(a->iv[i].s64_lo, b->iv[i].s64_lo), imax(a->iv[i].s64_hi, b->iv[i].s64_hi),
                          a->iv[i].u32_lo < b->iv[i].u32_lo ? a->iv[i].u32_lo : b->iv[i].u32_lo,
                          a->iv[i].u32_hi > b->iv[i].u32_hi ? a->iv[i].u32_hi : b->iv[i].u32_hi,
                          a->iv[i].s32_lo < b->iv[i].s32_lo ? a->iv[i].s32_lo : b->iv[i].s32_lo,
                          a->iv[i].s32_hi > b->iv[i].s32_hi ? a->iv[i].s32_hi : b->iv[i].s32_hi };
        r.cg[i] = cg_join(a->cg[i], b->cg[i]);
        r.st[i] = st_join(a, a->st[i], b, b->st[i]);
    }
    for (int i = 0; i < 2 * r.n; i++)
        for (int j = 0; j < 2 * r.n; j++) r.oct[i][j] = a->oct[i][j] > b->oct[i][j] ? a->oct[i][j] : b->oct[i][j];
    flags_clear(&r);
    return r;
}

static __int128 thresh_up(__int128 v, const FuncCFG *fn, int mult) {
    __int128 best = OCT_INF;
    for (int i = 0; i < fn->n_thresh; i++) {
        __int128 t = (__int128)fn->thresholds[i] * mult;
        if (t >= v && t < best) best = t;
        if (-t >= v && -t < best) best = -t;
    }
    return best;
}

static State state_widen(const State *a, const State *b, const FuncCFG *fn) {
    if (a->bot) return *b;
    if (b->bot) return *a;
    State r = state_join(a, b);
    for (int i = 0; i < r.n; i++) {
        bool w_s64 = false, w_u64 = false, w_s32 = false, w_u32 = false;
        if (b->iv[i].s64_hi > a->iv[i].s64_hi) { __int128 t = thresh_up(b->iv[i].s64_hi, fn, 1); r.iv[i].s64_hi = (t < INT64_MAX) ? (int64_t)t : INT64_MAX; w_s64 = true; }
        if (b->iv[i].s64_lo < a->iv[i].s64_lo) { __int128 t = thresh_up(-(__int128)b->iv[i].s64_lo, fn, 1); r.iv[i].s64_lo = (t < INT64_MAX) ? -(int64_t)t : INT64_MIN; w_s64 = true; }
        if (b->iv[i].u64_hi > a->iv[i].u64_hi) { __int128 t = thresh_up(b->iv[i].u64_hi, fn, 1); r.iv[i].u64_hi = (t < (__int128)UINT64_MAX) ? (uint64_t)t : UINT64_MAX; w_u64 = true; }
        if (b->iv[i].u64_lo < a->iv[i].u64_lo) { r.iv[i].u64_lo = 0; w_u64 = true; }
        if (b->iv[i].u32_hi > a->iv[i].u32_hi) { __int128 t = thresh_up(b->iv[i].u32_hi, fn, 1); r.iv[i].u32_hi = (t <= UINT32_MAX) ? (uint32_t)t : UINT32_MAX; w_u32 = true; }
        if (b->iv[i].u32_lo < a->iv[i].u32_lo) { r.iv[i].u32_lo = 0; w_u32 = true; }
        if (b->iv[i].s32_hi > a->iv[i].s32_hi) { r.iv[i].s32_hi = INT32_MAX; w_s32 = true; }
        if (b->iv[i].s32_lo < a->iv[i].s32_lo) { r.iv[i].s32_lo = INT32_MIN; w_s32 = true; }
        if (w_u32 && r.iv[i].u32_hi > (uint32_t)INT32_MAX) { r.iv[i].s32_lo = INT32_MIN; r.iv[i].s32_hi = INT32_MAX; }
        if (w_s32 && r.iv[i].s32_lo < 0 && r.iv[i].s32_hi >= 0) { r.iv[i].u32_lo = 0; r.iv[i].u32_hi = UINT32_MAX; }
        bool w32_any = w_u32 || w_s32;
        if (w32_any && (r.iv[i].u64_lo >> 32) == (r.iv[i].u64_hi >> 32)) {
            uint64_t hi32 = r.iv[i].u64_lo & 0xFFFFFFFF00000000ULL;
            uint32_t lo32 = (uint32_t)r.iv[i].u64_lo < r.iv[i].u32_lo ? (uint32_t)r.iv[i].u64_lo : r.iv[i].u32_lo;
            uint32_t up32 = (uint32_t)r.iv[i].u64_hi > r.iv[i].u32_hi ? (uint32_t)r.iv[i].u64_hi : r.iv[i].u32_hi;
            r.iv[i].u64_lo = hi32 | lo32; r.iv[i].u64_hi = hi32 | up32;
        }
        if (w32_any && r.iv[i].s64_lo >= INT32_MIN && r.iv[i].s64_hi <= INT32_MAX) {
            r.iv[i].s64_lo = imin(r.iv[i].s64_lo, (int64_t)r.iv[i].s32_lo);
            r.iv[i].s64_hi = imax(r.iv[i].s64_hi, (int64_t)r.iv[i].s32_hi);
        }
        if (w32_any && r.iv[i].u64_hi <= UINT32_MAX && r.iv[i].u64_hi > (uint64_t)INT32_MAX)
            r.iv[i].s64_hi = imax(r.iv[i].s64_hi, (int64_t)r.iv[i].u64_hi);
        bool w64_any = w_s64 || w_u64 || w32_any;
        if (w64_any && r.iv[i].u64_hi > (uint64_t)INT64_MAX) { r.iv[i].s64_lo = INT64_MIN; r.iv[i].s64_hi = INT64_MAX; }
        if (w64_any && r.iv[i].s64_lo < 0 && r.iv[i].s64_hi >= 0) { r.iv[i].u64_lo = 0; r.iv[i].u64_hi = UINT64_MAX; }
        if ((w_s64 || w_u64) && (r.iv[i].u64_lo >> 32) != (r.iv[i].u64_hi >> 32)) {
            r.iv[i].u32_lo = 0; r.iv[i].u32_hi = UINT32_MAX; r.iv[i].s32_lo = INT32_MIN; r.iv[i].s32_hi = INT32_MAX;
        }
    }
    for (int i = 0; i < 2 * r.n; i++)
        for (int j = 0; j < 2 * r.n; j++)
            if (b->oct[i][j] > a->oct[i][j]) r.oct[i][j] = thresh_up(b->oct[i][j], fn, ((i ^ 1) == j) ? 2 : 1);
    return r;
}

static bool state_leq(const State *a, const State *b) {
    if (a->bot) return true;
    if (b->bot) return false;
    for (int i = 0; i < a->n; i++) {
        if (b->reg[i] != REG_TOP && a->reg[i] != b->reg[i]) return false;
        if (a->iv[i].u64_lo < b->iv[i].u64_lo || a->iv[i].u64_hi > b->iv[i].u64_hi ||
            a->iv[i].s64_lo < b->iv[i].s64_lo || a->iv[i].s64_hi > b->iv[i].s64_hi ||
            a->iv[i].u32_lo < b->iv[i].u32_lo || a->iv[i].u32_hi > b->iv[i].u32_hi ||
            a->iv[i].s32_lo < b->iv[i].s32_lo || a->iv[i].s32_hi > b->iv[i].s32_hi) return false;
        if (b->cg[i].a != 1) {
            if (a->cg[i].a == 1) return false;
            if (b->cg[i].a == 0 && (a->cg[i].a != 0 || a->cg[i].b != b->cg[i].b)) return false;
            if (b->cg[i].a > 1 && ((a->cg[i].a % b->cg[i].a) != 0 || modp((__int128)a->cg[i].b - b->cg[i].b, b->cg[i].a) != 0)) return false;
        }
        if (!st_leq(a, a->st[i], b->st[i])) return false;
    }
    for (int i = 0; i < 2 * a->n; i++)
        for (int j = 0; j < 2 * a->n; j++) if (a->oct[i][j] > b->oct[i][j]) return false;
    return true;
}

static CondCode cc_neg(CondCode c) {
    static const CondCode t[] = { CC_NONE, CC_NE, CC_EQ, CC_GE, CC_GT, CC_LE, CC_LT, CC_AE, CC_A, CC_BE, CC_B, CC_NS, CC_S };
    return t[c];
}

static void refine_branch(State *s, CondCode cc) {
    if (s->bot || cc == CC_NONE) return;
    FlagOp f;
    if (cc == CC_B || cc == CC_AE) f = s->cf_flag;
    else if (cc == CC_BE || cc == CC_A) { if (!s->cf_flag.valid || !s->sz_flag.valid || !s->cf_same_as_sz) return; f = s->cf_flag; }
    else f = s->sz_flag;
    if (!f.valid) return;
    if ((cc == CC_LT || cc == CC_LE || cc == CC_GT || cc == CC_GE) && !f.signed_ok) return;
    if ((cc == CC_S || cc == CC_NS) && !(f.is_test || (f.is_imm && f.imm == 0))) return;

    int x = f.lhs, y = f.rhs;
    Intv rv = f.is_test ? iv_k(0) : (f.is_imm ? iv_k((uint64_t)f.imm) : s->iv[y]);
    if (f.is_test) { f.is_imm = true; f.imm = 0; }
    bool u_gate = (f.width == 64) ||
        (f.width == 32 && s->iv[x].u64_hi <= UINT32_MAX && rv.u64_hi <= UINT32_MAX) ||
        (f.width == 16 && s->iv[x].u64_hi <= UINT16_MAX && rv.u64_hi <= UINT16_MAX) ||
        (f.width == 8  && s->iv[x].u64_hi <= UINT8_MAX  && rv.u64_hi <= UINT8_MAX);
    bool s_gate = (f.width == 64) ||
        (f.width == 32 && s->iv[x].s64_lo >= INT32_MIN && s->iv[x].s64_hi <= INT32_MAX && rv.s64_lo >= INT32_MIN && rv.s64_hi <= INT32_MAX) ||
        (f.width == 16 && s->iv[x].s64_lo >= INT16_MIN && s->iv[x].s64_hi <= INT16_MAX && rv.s64_lo >= INT16_MIN && rv.s64_hi <= INT16_MAX) ||
        (f.width == 8  && s->iv[x].s64_lo >= INT8_MIN  && s->iv[x].s64_hi <= INT8_MAX  && rv.s64_lo >= INT8_MIN  && rv.s64_hi <= INT8_MAX);

    if (u_gate) {
        if (cc == CC_B)  { if (rv.u64_hi == 0 || s->iv[x].u64_lo == UINT64_MAX) { s->bot = true; return; } s->iv[x].u64_hi = umin(s->iv[x].u64_hi, rv.u64_hi - 1); if (!f.is_imm) s->iv[y].u64_lo = umax(s->iv[y].u64_lo, s->iv[x].u64_lo + 1); }
        if (cc == CC_BE) { s->iv[x].u64_hi = umin(s->iv[x].u64_hi, rv.u64_hi); if (!f.is_imm) s->iv[y].u64_lo = umax(s->iv[y].u64_lo, s->iv[x].u64_lo); }
        if (cc == CC_A)  { if (rv.u64_lo == UINT64_MAX || s->iv[x].u64_hi == 0) { s->bot = true; return; } s->iv[x].u64_lo = umax(s->iv[x].u64_lo, rv.u64_lo + 1); if (!f.is_imm) s->iv[y].u64_hi = umin(s->iv[y].u64_hi, s->iv[x].u64_hi - 1); }
        if (cc == CC_AE) { s->iv[x].u64_lo = umax(s->iv[x].u64_lo, rv.u64_lo); if (!f.is_imm) s->iv[y].u64_hi = umin(s->iv[y].u64_hi, s->iv[x].u64_hi); }
        if (cc == CC_EQ) { s->iv[x].u64_lo = umax(s->iv[x].u64_lo, rv.u64_lo); s->iv[x].u64_hi = umin(s->iv[x].u64_hi, rv.u64_hi); }
        if (cc == CC_NE && rv.u64_lo == rv.u64_hi) {
            if (s->iv[x].u64_lo == rv.u64_lo) { if (s->iv[x].u64_lo == UINT64_MAX) { s->bot = true; return; } s->iv[x].u64_lo++; }
            if (s->iv[x].u64_hi == rv.u64_lo) { if (s->iv[x].u64_hi == 0) { s->bot = true; return; } s->iv[x].u64_hi--; }
        }
    }
    if (s_gate) {
        if (cc == CC_LT) { if (rv.s64_hi == INT64_MIN || s->iv[x].s64_lo == INT64_MAX) { s->bot = true; return; } s->iv[x].s64_hi = imin(s->iv[x].s64_hi, rv.s64_hi - 1); if (!f.is_imm) s->iv[y].s64_lo = imax(s->iv[y].s64_lo, s->iv[x].s64_lo + 1); }
        if (cc == CC_LE) { s->iv[x].s64_hi = imin(s->iv[x].s64_hi, rv.s64_hi); if (!f.is_imm) s->iv[y].s64_lo = imax(s->iv[y].s64_lo, s->iv[x].s64_lo); }
        if (cc == CC_GT) { if (rv.s64_lo == INT64_MAX || s->iv[x].s64_hi == INT64_MIN) { s->bot = true; return; } s->iv[x].s64_lo = imax(s->iv[x].s64_lo, rv.s64_lo + 1); if (!f.is_imm) s->iv[y].s64_hi = imin(s->iv[y].s64_hi, s->iv[x].s64_hi - 1); }
        if (cc == CC_GE) { s->iv[x].s64_lo = imax(s->iv[x].s64_lo, rv.s64_lo); if (!f.is_imm) s->iv[y].s64_hi = imin(s->iv[y].s64_hi, s->iv[x].s64_hi); }
        if (cc == CC_EQ) { s->iv[x].s64_lo = imax(s->iv[x].s64_lo, rv.s64_lo); s->iv[x].s64_hi = imin(s->iv[x].s64_hi, rv.s64_hi); }
        if (cc == CC_S)  s->iv[x].s64_hi = imin(s->iv[x].s64_hi, -1);
        if (cc == CC_NS) s->iv[x].s64_lo = imax(s->iv[x].s64_lo, 0);
        if (cc == CC_NE && rv.s64_lo == rv.s64_hi) {
            if (s->iv[x].s64_lo == rv.s64_lo) { if (s->iv[x].s64_lo == INT64_MAX) { s->bot = true; return; } s->iv[x].s64_lo++; }
            if (s->iv[x].s64_hi == rv.s64_lo) { if (s->iv[x].s64_hi == INT64_MIN) { s->bot = true; return; } s->iv[x].s64_hi--; }
        }
    }
    if (!iv_reduce(&s->iv[x]) || (!f.is_imm && !iv_reduce(&s->iv[y]))) { s->bot = true; return; }
    if (!f.is_imm) {
        bool uok = u_gate && s->iv[x].s64_lo >= 0 && s->iv[y].s64_lo >= 0;
        if ((s_gate && cc == CC_LT) || (uok && cc == CC_B))  oct_add(s, 2*y, 2*x, -1);
        if ((s_gate && cc == CC_LE) || (uok && cc == CC_BE)) oct_add(s, 2*y, 2*x,  0);
        if ((s_gate && cc == CC_GT) || (uok && cc == CC_A))  oct_add(s, 2*x, 2*y, -1);
        if ((s_gate && cc == CC_GE) || (uok && cc == CC_AE)) oct_add(s, 2*x, 2*y,  0);
        if ((s_gate || uok) && cc == CC_EQ) { oct_add(s, 2*y, 2*x, 0); oct_add(s, 2*x, 2*y, 0); }
    }
    state_reduce(s);
}

static void copy_cell(State *s, int d, int src) {
    if (d == src) return;
    Stride sst = st_refs(&s->st[src], d) ? (Stride){0} : s->st[src];
    st_inval(s, d);
    s->reg[d] = s->reg[src]; s->iv[d] = s->iv[src]; s->cg[d] = s->cg[src]; s->st[d] = sst;
    oct_forget(s, d); oct_add(s, 2*d, 2*src, 0); oct_add(s, 2*src, 2*d, 0);
    flags_inval_var(s, d);
}

static void zero_ext32_cell(State *s, int d, int src) {
    Intv sv = s->iv[src]; Cong scg = s->cg[src];
    Stride sst = st_refs(&s->st[src], d) ? (Stride){0} : s->st[src];
    bool same_u32 = (sv.u64_hi <= UINT32_MAX);
    st_inval(s, d);
    s->reg[d] = REG_SCALAR; s->iv[d] = iv_top();
    s->iv[d].u64_lo = s->iv[d].u32_lo = sv.u32_lo; s->iv[d].u64_hi = s->iv[d].u32_hi = sv.u32_hi;
    s->iv[d].s32_lo = sv.s32_lo; s->iv[d].s32_hi = sv.s32_hi;
    iv_reduce(&s->iv[d]);
    s->cg[d] = same_u32 ? scg : (Cong){1, 0};
    s->st[d] = same_u32 ? sst : (Stride){0};
    if (d != src) { oct_forget(s, d); if (same_u32) { oct_add(s, 2*d, 2*src, 0); oct_add(s, 2*src, 2*d, 0); } }
    else if (!same_u32) oct_forget(s, d);
    flags_inval_var(s, d);
}

static bool check_2d_bound(const State *s, int var, int base, int64_t off, int lim) {
    if (base == CELL_Z) return (__int128)s->iv[var].s64_lo + off >= 0 && s->oct[2*lim][2*var] <= (__int128)-1 - off;
    if (s->oct[2*var][2*base] > off) return false;
    for (int e = 0; e < s->n; e++) {
        const Stride *fe = &s->st[e];
        if (fe->valid && fe->w_var == CELL_ONE && fe->s_w == 1 && fe->s_r == 1 && fe->q_base == CELL_Z && fe->r_base == CELL_Z &&
            fe->q_off == 0 && fe->c == 0 && ((fe->q_var == base && fe->r_var == lim) || (fe->q_var == lim && fe->r_var == base)) &&
            s->oct[2*e][2*var] <= (__int128)-1 - off) return true;
    }
    return false;
}

static bool check_obl6(const State *s, const FuncCFG *fn, uint8_t rid, int bv, int64_t disp, int64_t wc, int wv) {
    if (s->bot) return true;
    if (rid == REG_SCALAR || rid == REG_TOP || rid >= fn->n_regions) return false;
    const Region *R = &fn->regions[rid];
    if (rid == REG_STACK) {
        if (wv < 0) return (__int128)s->iv[bv].s64_lo + disp >= -4096 && (__int128)s->iv[bv].s64_hi + disp + wc <= 0;
        if (s->iv[wv].s64_lo < 0) return false;
        if (s->iv[wv].s64_hi == 0) return true;
        return (__int128)s->iv[bv].s64_lo + disp >= -4096 && (__int128)s->iv[bv].s64_hi + disp + (__int128)wc * s->iv[wv].s64_hi <= 0;
    }
    if (R->cap >= 0) {
        if (wv < 0) {
            if (s->iv[bv].s64_lo >= 0 && (__int128)s->iv[bv].s64_lo + disp >= 0 && (__int128)s->iv[bv].s64_hi + disp + wc <= R->cap) return true;
        } else {
            if (s->iv[bv].s64_lo < 0 || s->iv[wv].s64_lo < 0) return false;
            if (s->iv[wv].s64_hi == 0) return true;
            __int128 hi = (__int128)s->iv[bv].s64_hi + disp + (__int128)wc * s->iv[wv].s64_hi;
            if (wc == 1 && s->oct[2*bv+1][2*wv] < OCT_INF && s->oct[2*bv+1][2*wv] + disp < hi) hi = s->oct[2*bv+1][2*wv] + disp;
            if ((__int128)s->iv[bv].s64_lo + disp >= 0 && hi <= R->cap) return true;
        }
    }
    if (wv < 0 && s->st[bv].valid && !s->st[bv].is_upper && R->stride > 0) {
        const Stride *f = &s->st[bv]; int W = R->w_cell, H = R->h_cell;
        if (f->w_var == W && f->s_w == R->stride && f->s_r == R->stride && f->q_var >= 0 && f->r_var >= 0 && W >= 0 && H >= 0 &&
            (__int128)f->c + disp >= 0 && (__int128)f->c + disp + wc <= R->stride &&
            s->iv[W].s64_lo >= 0 && s->iv[H].s64_lo >= 0) {
            uint64_t max_px = (uint64_t)(R->cap < 0 ? INT64_MAX : R->cap) / (uint64_t)R->stride;
            uint64_t wh = (uint64_t)s->iv[W].s64_hi, hh = (uint64_t)s->iv[H].s64_hi;
            bool cap_ok = (wh == 0 || hh == 0 || (wh <= max_px && hh <= max_px / wh));
            if (cap_ok && check_2d_bound(s, f->q_var, f->q_base, f->q_off, H) && check_2d_bound(s, f->r_var, f->r_base, 0, W)) return true;
        }
    }
    return false;
}

static bool check_mem(const State *s, const FuncCFG *fn, int base, int idx, int64_t sc, int64_t disp, int wb) {
    if (s->bot) return true;
    uint8_t rid = s->reg[base];
    if (idx < 0) return check_obl6(s, fn, rid, base, disp, wb, -1);
    if (rid == REG_SCALAR || rid == REG_TOP || rid >= fn->n_regions) return false;
    const Region *R = &fn->regions[rid];
    if (rid == REG_STACK) {
        if (sc < 0) return false;
        __int128 slo = (__int128)s->iv[base].s64_lo + (__int128)sc * s->iv[idx].s64_lo + disp;
        __int128 shi = (__int128)s->iv[base].s64_hi + (__int128)sc * s->iv[idx].s64_hi + disp + wb;
        return slo >= -4096 && shi <= 0;
    }
    if (s->iv[base].s64_lo < 0 || s->iv[idx].s64_lo < 0) return false;
    __int128 lo = (__int128)s->iv[base].s64_lo + (__int128)sc * s->iv[idx].s64_lo + disp;
    __int128 hi = (__int128)s->iv[base].s64_hi + (__int128)sc * s->iv[idx].s64_hi + disp + wb;
    if (sc == 1 && s->oct[2*base+1][2*idx] < OCT_INF && s->oct[2*base+1][2*idx] + disp + wb < hi) hi = s->oct[2*base+1][2*idx] + disp + wb;
    if (R->cap >= 0 && lo >= 0 && hi <= R->cap) return true;
    return (s->iv[base].s64_lo == 0 && s->iv[base].s64_hi == 0 && sc == 1) && check_obl6(s, fn, rid, idx, disp, wb, -1);
}

static bool insn_is_blocking(const FuncCFG *fn, const Insn *in) {
    if (in->is_blocking) return true;
    if (in->op == OP_CALL && fn->callees && in->reg_id >= 0 && in->reg_id < fn->n_callees)
        return fn->callees[in->reg_id].valid && fn->callees[in->reg_id].must_wait_B;
    return false;
}

static void mark_insn_written(const FuncCFG *fn, const Insn *in, bool written[MAX_V]) {
    int n = fn->n_cells;
    if (in->op == OP_REP_MOVS) {
        if (in->dst >= 0 && in->dst < n) written[in->dst] = true;
        if (in->src >= 0 && in->src < n) written[in->src] = true;
        if (in->idx >= 0 && in->idx < n) written[in->idx] = true;
    } else if (in->op == OP_REP_STOS) {
        if (in->dst >= 0 && in->dst < n) written[in->dst] = true;
        if (in->idx >= 0 && in->idx < n) written[in->idx] = true;
    } else if (in->op == OP_CALL) {
        if (in->dst >= 0 && in->dst < n) written[in->dst] = true;
        if (fn->callees && in->reg_id >= 0 && in->reg_id < fn->n_callees && fn->callees[in->reg_id].valid) {
            uint64_t m = fn->callees[in->reg_id].mod_globals | fn->callees[in->reg_id].clobber_mask;
            for (int v = 0; v < n && v < 64; v++) if ((m >> v) & 1ULL) written[v] = true;
        }
    } else if (in->op != OP_STORE && in->op != OP_CMP && in->op != OP_CMPI && in->op != OP_TEST && in->op != OP_NOP) {
        if (in->dst >= 0 && in->dst < n) written[in->dst] = true;
    }
}

static void exec_insn(State *s, const FuncCFG *fn, const Insn *in, bool audit, int *fails, bool *wrapv) {
    if (s->bot) return;
    int d = in->dst, src = in->src, m = 2 * s->n;
    switch (in->op) {
    case OP_NOP: break;
    case OP_SET_PTR:
        st_inval(s, d); state_set_ptr(s, d, (uint8_t)in->reg_id, in->imm, in->imm); flags_inval_var(s, d); break;
    case OP_MOVI:
        st_inval(s, d);
        if (in->w >= 32) state_set_const(s, d, (in->w == 32) ? (int64_t)(uint32_t)in->imm : in->imm);
        else { s->reg[d] = (s->reg[d] == REG_SCALAR) ? REG_SCALAR : REG_TOP; s->iv[d] = iv_top(); s->cg[d] = (Cong){1, 0}; s->st[d].valid = false; oct_forget(s, d); }
        flags_inval_var(s, d); break;
    case OP_MOV:
        if (in->w == 64) copy_cell(s, d, src);
        else if (in->w == 32) zero_ext32_cell(s, d, src);
        else { st_inval(s, d); s->reg[d] = (s->reg[d] == REG_SCALAR) ? REG_SCALAR : REG_TOP; s->iv[d] = iv_top(); s->cg[d] = (Cong){1, 0}; s->st[d].valid = false; oct_forget(s, d); flags_inval_var(s, d); }
        break;
    case OP_MOVZX: case OP_MOVSX: {
        Intv sv = s->iv[src]; st_inval(s, d); s->reg[d] = REG_SCALAR; s->iv[d] = iv_top();
        if (in->op == OP_MOVZX) {
            uint64_t mk = (in->w == 8) ? 0xFFu : (in->w == 16) ? 0xFFFFu : 0xFFFFFFFFu;
            s->iv[d].u64_lo = (sv.u64_hi <= mk) ? sv.u64_lo : 0; s->iv[d].u64_hi = (sv.u64_hi <= mk) ? sv.u64_hi : mk;
        } else if (in->dst_w == 32 && in->w < 32) {
            s->iv[d].u64_lo = 0; s->iv[d].u64_hi = UINT32_MAX;
            s->iv[d].s32_lo = (in->w == 16) ? INT16_MIN : INT8_MIN; s->iv[d].s32_hi = (in->w == 16) ? INT16_MAX : INT8_MAX;
        } else {
            s->iv[d].s64_lo = (in->w == 32) ? sv.s32_lo : (in->w == 16 ? INT16_MIN : INT8_MIN);
            s->iv[d].s64_hi = (in->w == 32) ? sv.s32_hi : (in->w == 16 ? INT16_MAX : INT8_MAX);
        }
        iv_reduce(&s->iv[d]); s->cg[d] = (Cong){1, 0}; s->st[d].valid = false; oct_forget(s, d); flags_inval_var(s, d); break;
    }
    case OP_ADDI: case OP_SUBI: case OP_INC: case OP_DEC: {
        __int128 k = (in->op == OP_INC) ? 1 : (in->op == OP_DEC) ? -1 : (in->op == OP_SUBI) ? -(__int128)in->imm : (__int128)in->imm;
        Intv ov = s->iv[d]; bool nw = false, nw_signed = false;
        for (int i = 0; i < s->n; i++) if (i != d && s->st[i].valid) {
            Stride *f = &s->st[i];
            if (f->r_var >= 0 && f->r_var != d && (__int128)f->c == (__int128)f->s_r * k && oct_eq(s, d, f->r_var)) f->r_var = d;
            if (f->q_var >= 0 && f->q_var != d && (__int128)f->q_off == k && oct_eq(s, d, f->q_var)) f->q_var = d;
        }
        if (in->w == 64) {
            __int128 sl = (__int128)ov.s64_lo + k, sh = (__int128)ov.s64_hi + k, ul = (__int128)ov.u64_lo + k, uh = (__int128)ov.u64_hi + k;
            nw = nw_signed = (sl >= INT64_MIN && sh <= INT64_MAX);
            Intv nv = iv_top();
            if (nw) { nv.s64_lo = (int64_t)sl; nv.s64_hi = (int64_t)sh; }
            if (ul >= 0 && uh <= (__int128)UINT64_MAX) { nv.u64_lo = (uint64_t)ul; nv.u64_hi = (uint64_t)uh; }
            iv_reduce(&nv); s->iv[d] = nv;
        } else {
            __int128 ul = (__int128)ov.u32_lo + k, uh = (__int128)ov.u32_hi + k, sl32 = (__int128)ov.s32_lo + k, sh32 = (__int128)ov.s32_hi + k;
            nw = (ul >= 0 && uh <= UINT32_MAX); nw_signed = (sl32 >= INT32_MIN && sh32 <= INT32_MAX);
            Intv nv = iv_top(); nv.u64_lo = nw ? (uint64_t)ul : 0; nv.u64_hi = nw ? (uint64_t)uh : UINT32_MAX;
            if (nw_signed) { nv.s32_lo = (int32_t)sl32; nv.s32_hi = (int32_t)sh32; }
            iv_reduce(&nv); s->iv[d] = nv;
        }
        if (!nw && wrapv) wrapv[d] = true;
        if (in->w != 64) s->reg[d] = (s->reg[d] == REG_SCALAR) ? REG_SCALAR : REG_TOP;
        else if (!nw && s->reg[d] != REG_SCALAR) s->reg[d] = REG_TOP;
        if (s->cg[d].a == 0) {
            uint64_t sum = (uint64_t)s->cg[d].b + (uint64_t)k;
            s->cg[d].b = (in->w == 32) ? (int64_t)(uint32_t)sum : (int64_t)sum;
        } else if (s->cg[d].a > 1) {
            uint64_t a = s->cg[d].a; bool pow2 = (a & (a - 1)) == 0;
            if (nw && (in->w == 64 || ov.u64_hi <= UINT32_MAX)) s->cg[d].b = (int64_t)modp((__int128)s->cg[d].b + k, a);
            else if (pow2) { uint64_t g = (in->w == 32 && a > (1ULL << 32)) ? (1ULL << 32) : a; s->cg[d] = (Cong){g, (int64_t)modp((__int128)s->cg[d].b + k, g)}; }
            else { uint64_t g = gcd64(a, (in->w == 32) ? (1ULL << 32) : (1ULL << 63)); s->cg[d] = (g <= 1) ? (Cong){1, 0} : (Cong){g, (int64_t)modp((__int128)s->cg[d].b + k, g)}; }
        }
        if (nw && (in->w == 64 || ov.u64_hi <= UINT32_MAX)) {
            for (int j = 0; j < m; j++) if (j != 2*d && j != 2*d+1) {
                if (s->oct[2*d][j] < OCT_INF) s->oct[2*d][j] = oct_clamp(s->oct[2*d][j] - k);
                if (s->oct[j][2*d] < OCT_INF) s->oct[j][2*d] = oct_clamp(s->oct[j][2*d] + k);
                if (s->oct[2*d+1][j] < OCT_INF) s->oct[2*d+1][j] = oct_clamp(s->oct[2*d+1][j] + k);
                if (s->oct[j][2*d+1] < OCT_INF) s->oct[j][2*d+1] = oct_clamp(s->oct[j][2*d+1] - k);
            }
            if (s->oct[2*d+1][2*d] < OCT_INF) s->oct[2*d+1][2*d] = oct_clamp(s->oct[2*d+1][2*d] + 2*k);
            if (s->oct[2*d][2*d+1] < OCT_INF) s->oct[2*d][2*d+1] = oct_clamp(s->oct[2*d][2*d+1] - 2*k);
        } else oct_forget(s, d);
        if (nw && (in->w == 64 || ov.u64_hi <= UINT32_MAX)) {
            if (s->st[d].valid) { __int128 nc = (__int128)s->st[d].c + k; if (fit_i64(nc)) s->st[d].c = (int64_t)nc; else s->st[d].valid = false; }
            for (int i = 0; i < s->n; i++) if (i != d && s->st[i].valid) {
                Stride *f = &s->st[i];
                if (f->w_var == d || f->q_base == d || f->r_base == d) f->valid = false;
                else {
                    if (f->q_var == d) { __int128 nq = (__int128)f->q_off - k; if (fit_i64(nq)) f->q_off = (int64_t)nq; else f->valid = false; }
                    if (f->valid && f->r_var == d) { __int128 nc = (__int128)f->c - (__int128)f->s_r * k; if (fit_i64(nc)) f->c = (int64_t)nc; else f->valid = false; }
                }
            }
        } else { s->st[d].valid = false; st_inval(s, d); }
        s->sz_flag = (FlagOp){true, true, true, nw_signed, in->w, d, -1, 0};
        s->cf_same_as_sz = false;
        if (in->op != OP_INC && in->op != OP_DEC) s->cf_flag.valid = false;
        else if (flag_refs(&s->cf_flag, d)) s->cf_flag.valid = false;
        break;
    }
    case OP_ADD: case OP_SUB: {
        bool sub = (in->op == OP_SUB); Intv a = s->iv[d], b = s->iv[src]; bool nw = false;
        if (in->w == 64) {
            __int128 sl = sub ? ((__int128)a.s64_lo - b.s64_hi) : ((__int128)a.s64_lo + b.s64_lo);
            __int128 sh = sub ? ((__int128)a.s64_hi - b.s64_lo) : ((__int128)a.s64_hi + b.s64_hi);
            int sum_alias = -1;
            if (!sub) for (int e = 0; e < s->n; e++) {
                const Stride *fe = &s->st[e];
                if (fe->valid && !fe->is_upper && fe->w_var == CELL_ONE && fe->s_w == 1 && fe->s_r == 1 &&
                    fe->q_base == CELL_Z && fe->r_base == CELL_Z && fe->q_off == 0 && fe->c == 0 &&
                    ((fe->q_var == d && fe->r_var == src) || (fe->q_var == src && fe->r_var == d))) {
                    sum_alias = e; if (s->iv[e].s64_lo > sl) sl = s->iv[e].s64_lo; if (s->iv[e].s64_hi < sh) sh = s->iv[e].s64_hi;
                }
            }
            if (sub && s->oct[2*src][2*d] < OCT_INF && s->oct[2*src][2*d] < sh) sh = s->oct[2*src][2*d];
            if (sub && s->oct[2*d][2*src] < OCT_INF && -s->oct[2*d][2*src] > sl) sl = -s->oct[2*d][2*src];
            if (!sub && s->oct[2*d+1][2*src] < OCT_INF && s->oct[2*d+1][2*src] < sh) sh = s->oct[2*d+1][2*src];
            if (!sub && s->oct[2*d][2*src+1] < OCT_INF && -s->oct[2*d][2*src+1] > sl) sl = -s->oct[2*d][2*src+1];
            nw = (sl >= INT64_MIN && sh <= INT64_MAX);
            Intv nv = iv_top(); if (nw) { nv.s64_lo = (int64_t)sl; nv.s64_hi = (int64_t)sh; } iv_reduce(&nv);
            uint8_t nr = (s->reg[d] != REG_SCALAR && s->reg[src] == REG_SCALAR && nw) ? s->reg[d]
                       : (s->reg[d] == REG_SCALAR && s->reg[src] != REG_SCALAR && !sub && nw) ? s->reg[src]
                       : (s->reg[d] == REG_SCALAR && s->reg[src] == REG_SCALAR) ? REG_SCALAR : REG_TOP;
            int mbv = -1; __int128 mbd = OCT_INF;
            if (nw && sub) for (int e = 0; e < s->n; e++) {
                const Stride *fe = &s->st[e];
                if (fe->valid && fe->w_var == CELL_ONE && fe->s_w == 1 && fe->s_r == 1 && fe->q_base == CELL_Z && fe->r_base == CELL_Z && fe->q_off == 0) {
                    int o = (fe->q_var == src) ? fe->r_var : (fe->r_var == src) ? fe->q_var : -1;
                    if (o >= 0 && o != d && s->oct[2*e][2*d] < OCT_INF) { mbv = o; mbd = s->oct[2*e][2*d] + fe->c; }
                }
            }
            Stride nst = {0};
            if (nw && !sub) {
                if (s->st[d].valid && s->st[src].valid && s->st[src].q_var == CELL_Z && s->st[src].r_base == CELL_Z &&
                    s->st[src].c == 0 && s->st[d].w_var == s->st[src].r_var && s->st[d].s_w == s->st[src].s_r && fit_i64((__int128)s->st[d].q_off + 1)) {
                    nst = s->st[d]; nst.q_off += 1;
                } else if (d != src && s->st[d].valid && s->st[d].r_var == CELL_Z && s->st[d].q_var >= 0 && !st_refs(&s->st[d], d)) {
                    nst = s->st[d]; nst.r_var = src; nst.r_base = CELL_Z; nst.s_r = 1;
                } else if (d != src && s->reg[d] != REG_SCALAR && a.s64_lo == 0 && a.s64_hi == 0 && s->st[src].valid && !st_refs(&s->st[src], d)) {
                    nst = s->st[src];
                }
            }
            __int128 sr2d[2*MAX_V], sd2c[2*MAX_V];
            if (nw && !sub && d != src) for (int j = 0; j < m; j++) { sr2d[j] = s->oct[j][2*d]; sd2c[j] = s->oct[2*d][j]; }
            st_inval(s, d); s->reg[d] = nr; s->iv[d] = nv; s->cg[d] = (Cong){1, 0}; s->st[d] = nst; oct_forget(s, d);
            if (nw && sub && d != src) { oct_add(s, 2*d+1, 2*src, (__int128)a.s64_hi); oct_add(s, 2*d, 2*src+1, -(__int128)a.s64_lo); }
            if (mbv >= 0 && mbd < OCT_INF) oct_add(s, 2*mbv, 2*d, mbd);
            if (nw && !sub && sum_alias >= 0 && sum_alias != d) { oct_add(s, 2*d, 2*sum_alias, 0); oct_add(s, 2*sum_alias, 2*d, 0); }
            if (nw && !sub && d != src && a.s64_lo == 0 && a.s64_hi == 0) { oct_add(s, 2*d, 2*src, 0); oct_add(s, 2*src, 2*d, 0); }
            if (nw && !sub && d != src) for (int j = 0; j < m; j++) if (j != 2*d && j != 2*d+1) {
                if (sd2c[j] < OCT_INF) oct_add(s, 2*d, j, sd2c[j] - b.s64_lo);
                if (sr2d[j] < OCT_INF) oct_add(s, j, 2*d, sr2d[j] + b.s64_hi);
            }
        } else {
            __int128 ul = sub ? ((__int128)a.u32_lo - b.u32_hi) : ((__int128)a.u32_lo + b.u32_lo);
            __int128 uh = sub ? ((__int128)a.u32_hi - b.u32_lo) : ((__int128)a.u32_hi + b.u32_hi);
            nw = (ul >= 0 && uh <= UINT32_MAX); st_inval(s, d); s->reg[d] = REG_SCALAR; s->iv[d] = iv_top();
            s->iv[d].u64_lo = nw ? (uint64_t)ul : 0; s->iv[d].u64_hi = nw ? (uint64_t)uh : UINT32_MAX;
            iv_reduce(&s->iv[d]); s->cg[d] = (Cong){1, 0}; s->st[d].valid = false; oct_forget(s, d);
        }
        if (!nw && wrapv) wrapv[d] = true;
        flags_clear(s); break;
    }
    case OP_IMUL: case OP_IMULI: {
        Intv a = s->iv[d], b = (in->op == OP_IMULI) ? iv_k((uint64_t)in->imm) : s->iv[src];
        __int128 p[4] = { (__int128)a.s64_lo*b.s64_lo, (__int128)a.s64_lo*b.s64_hi, (__int128)a.s64_hi*b.s64_lo, (__int128)a.s64_hi*b.s64_hi };
        __int128 lo = p[0], hi = p[0]; for (int k = 1; k < 4; k++) { if (p[k] < lo) lo = p[k]; if (p[k] > hi) hi = p[k]; }
        bool nw = (in->w == 64) ? (lo >= INT64_MIN && hi <= INT64_MAX) : ((unsigned __int128)a.u32_hi * b.u32_hi <= UINT32_MAX);
        if (!nw && wrapv) wrapv[d] = true;
        Stride ost = st_refs(&s->st[d], d) ? (Stride){0} : s->st[d];
        int qv = -1; if (in->op == OP_IMUL) for (int u = 0; u < s->n; u++) if (u != d && oct_eq(s, d, u)) { qv = u; break; }
        st_inval(s, d); s->reg[d] = REG_SCALAR; s->iv[d] = iv_top();
        if (nw) {
            if (in->w == 64) { s->iv[d].s64_lo = (int64_t)lo; s->iv[d].s64_hi = (int64_t)hi; }
            else { s->iv[d].u64_lo = (uint64_t)((unsigned __int128)a.u32_lo * b.u32_lo); s->iv[d].u64_hi = (uint64_t)((unsigned __int128)a.u32_hi * b.u32_hi); }
        } else if (in->w == 32) { s->iv[d].u64_lo = 0; s->iv[d].u64_hi = UINT32_MAX; }
        iv_reduce(&s->iv[d]); s->cg[d] = (Cong){1, 0}; s->st[d].valid = false;
        if (nw && in->w == 64) {
            if (in->op == OP_IMULI && in->imm > 0 && ost.valid) {
                __int128 nw_sw = (__int128)ost.s_w * in->imm, nw_sr = (__int128)ost.s_r * in->imm, nw_c = (__int128)ost.c * in->imm;
                if (fit_i64(nw_sw) && fit_i64(nw_sr) && fit_i64(nw_c)) { s->st[d] = ost; s->st[d].s_w = (int64_t)nw_sw; s->st[d].s_r = (int64_t)nw_sr; s->st[d].c = (int64_t)nw_c; }
            } else if (in->op == OP_IMUL && d != src && qv >= 0) s->st[d] = (Stride){true, false, qv, CELL_Z, src, CELL_Z, CELL_Z, 0, 1, 0, 0};
        }
        oct_forget(s, d); flags_clear(s); break;
    }
    case OP_SHL: case OP_SHR: case OP_SAR: {
        int sh = (int)(in->imm & ((in->w == 32) ? 31 : 63)); Intv a = s->iv[d];
        Stride ost = st_refs(&s->st[d], d) ? (Stride){0} : s->st[d];
        if (in->op == OP_SHR) {
            st_inval(s, d); s->reg[d] = REG_SCALAR; s->iv[d] = iv_top();
            s->iv[d].u64_lo = (in->w == 32) ? (a.u32_lo >> sh) : (a.u64_lo >> sh);
            s->iv[d].u64_hi = (in->w == 32) ? (a.u32_hi >> sh) : (a.u64_hi >> sh);
            iv_reduce(&s->iv[d]); s->cg[d] = (Cong){1, 0}; s->st[d].valid = false; oct_forget(s, d);
        } else if (in->op == OP_SAR) {
            st_inval(s, d); s->reg[d] = REG_SCALAR; s->iv[d] = iv_top();
            if (in->w == 64) { s->iv[d].s64_lo = sar64_val(a.s64_lo, sh); s->iv[d].s64_hi = sar64_val(a.s64_hi, sh); }
            else { s->iv[d].u64_lo = 0; s->iv[d].u64_hi = UINT32_MAX; s->iv[d].s32_lo = sar32_val(a.s32_lo, sh); s->iv[d].s32_hi = sar32_val(a.s32_hi, sh); }
            iv_reduce(&s->iv[d]); s->cg[d] = (Cong){1, 0}; s->st[d].valid = false; oct_forget(s, d);
        } else {
            int64_t fac = (sh < 62) ? ((int64_t)1 << sh) : 0;
            bool nw = (fac > 0 && in->w == 64 && (__int128)a.s64_lo * fac >= INT64_MIN && (__int128)a.s64_hi * fac <= INT64_MAX);
            int ov = -1; for (int u = 0; u < s->n; u++) if (u != d && oct_eq(s, d, u)) { ov = u; break; }
            st_inval(s, d); s->reg[d] = REG_SCALAR; s->iv[d] = iv_top();
            if (nw) { s->iv[d].s64_lo = a.s64_lo * fac; s->iv[d].s64_hi = a.s64_hi * fac; }
            else if (in->w == 32) { s->iv[d].u64_lo = 0; s->iv[d].u64_hi = UINT32_MAX; }
            iv_reduce(&s->iv[d]); s->cg[d] = nw ? (Cong){(uint64_t)fac, 0} : (Cong){1, 0}; s->st[d].valid = false;
            if (nw) {
                if (ost.valid) {
                    __int128 nw_sw = (__int128)ost.s_w * fac, nw_sr = (__int128)ost.s_r * fac, nw_c = (__int128)ost.c * fac;
                    if (fit_i64(nw_sw) && fit_i64(nw_sr) && fit_i64(nw_c)) { s->st[d] = ost; s->st[d].s_w = (int64_t)nw_sw; s->st[d].s_r = (int64_t)nw_sr; s->st[d].c = (int64_t)nw_c; }
                } else if (ov >= 0) s->st[d] = (Stride){true, false, CELL_Z, CELL_Z, CELL_Z, ov, CELL_Z, 0, 0, fac, 0};
            }
            oct_forget(s, d);
        }
        flags_clear(s); break;
    }
    case OP_ANDI: {
        Intv a = s->iv[d];
        if (in->w == 32) {
            uint32_t mk32 = (uint32_t)in->imm, inv32 = ~mk32;
            bool is_al32 = (inv32 > 0 && (inv32 & (inv32 + 1u)) == 0);
            bool is_lo32 = (mk32 > 0 && (mk32 & (mk32 + 1u)) == 0);
            st_inval(s, d); s->reg[d] = REG_SCALAR; s->st[d].valid = false; s->iv[d] = iv_top(); s->cg[d] = (Cong){1, 0}; oct_forget(s, d);
            if (mk32 == 0) state_set_const(s, d, 0);
            else if (is_al32) {
                s->iv[d].u64_lo = (uint64_t)(a.u32_lo & mk32); s->iv[d].u64_hi = (uint64_t)(a.u32_hi & mk32); iv_reduce(&s->iv[d]);
                s->cg[d] = (Cong){(uint64_t)inv32 + 1ULL, 0};
            } else if (is_lo32) {
                s->iv[d].u64_lo = (a.u32_hi <= mk32) ? a.u32_lo : 0;
                s->iv[d].u64_hi = (a.u32_hi < mk32) ? a.u32_hi : mk32; iv_reduce(&s->iv[d]);
            } else { s->iv[d].u64_lo = 0; s->iv[d].u64_hi = UINT32_MAX; iv_reduce(&s->iv[d]); }
            flags_clear(s); break;
        }
        uint64_t mk = (uint64_t)in->imm, inv = ~mk;
        bool is_al = (inv > 0 && inv <= (uint64_t)INT64_MAX && (inv & (inv + 1)) == 0);
        bool is_lo = (mk > 0 && (mk & (mk + 1)) == 0);
        __int128 sd2c[2*MAX_V], sr2d[2*MAX_V];
        if (is_al && a.s64_lo >= 0) for (int j = 0; j < m; j++) { sd2c[j] = s->oct[2*d][j]; sr2d[j] = s->oct[j][2*d]; }
        st_inval(s, d); s->reg[d] = REG_SCALAR; s->st[d].valid = false; s->iv[d] = iv_top(); s->cg[d] = (Cong){1, 0}; oct_forget(s, d);
        if (mk == 0) state_set_const(s, d, 0);
        else if (is_al && a.s64_lo >= 0) {
            s->iv[d].u64_lo = a.u64_lo & mk; s->iv[d].u64_hi = a.u64_hi & mk; iv_reduce(&s->iv[d]);
            s->cg[d] = (Cong){inv + 1, 0};
            for (int j = 0; j < m; j++) if (j != 2*d && j != 2*d+1) {
                if (sd2c[j] < OCT_INF) oct_add(s, 2*d, j, sd2c[j] + (__int128)inv);
                if (sr2d[j] < OCT_INF) oct_add(s, j, 2*d, sr2d[j]);
            }
        } else if (is_lo) { s->iv[d].u64_lo = (a.u64_hi <= mk) ? a.u64_lo : 0; s->iv[d].u64_hi = umin(a.u64_hi, mk); iv_reduce(&s->iv[d]); }
        flags_clear(s); break;
    }
    case OP_LEA: {
        int base = src, idx = in->idx; int64_t sc = in->scale, disp = in->imm;
        Intv bv = (base >= 0) ? s->iv[base] : iv_k(0), ivv = (idx >= 0) ? s->iv[idx] : iv_k(0);
        __int128 sl = (__int128)bv.s64_lo + (__int128)sc * ivv.s64_lo + disp;
        __int128 sh = (__int128)bv.s64_hi + (__int128)sc * ivv.s64_hi + disp;
        if (base >= 0 && idx >= 0 && sc == 1 && s->oct[2*base+1][2*idx] < OCT_INF && s->oct[2*base+1][2*idx] + disp < sh) sh = s->oct[2*base+1][2*idx] + disp;
        bool nw = (in->w == 64) ? (sl >= INT64_MIN && sh <= INT64_MAX) : (sl >= 0 && sh <= UINT32_MAX);
        uint8_t nr = (base >= 0 && s->reg[base] != REG_SCALAR && (idx < 0 || s->reg[idx] == REG_SCALAR) && nw && in->w == 64) ? s->reg[base] : REG_SCALAR;
        bool base_zero = (base >= 0 && bv.s64_lo == 0 && bv.s64_hi == 0);
        Stride nst = {0};
        if (nw && in->w == 64) {
            if (base >= 0 && idx >= 0 && sc == 1 && base != d && idx != d) {
                if (s->reg[base] != REG_SCALAR && base_zero && s->st[idx].valid && !st_refs(&s->st[idx], d) && fit_i64((__int128)s->st[idx].c + disp)) { nst = s->st[idx]; nst.c += disp; }
                else nst = (Stride){true, false, base, CELL_Z, CELL_ONE, idx, CELL_Z, 0, 1, 1, disp};
            } else if (base >= 0 && idx < 0 && s->st[base].valid && !st_refs(&s->st[base], d) && fit_i64((__int128)s->st[base].c + disp)) { nst = s->st[base]; nst.c += disp; }
        }
        st_inval(s, d); s->reg[d] = nr; s->iv[d] = iv_top();
        if (nw) { s->iv[d].s64_lo = (int64_t)sl; s->iv[d].s64_hi = (int64_t)sh; } else if (in->w == 32) { s->iv[d].u64_lo = 0; s->iv[d].u64_hi = UINT32_MAX; }
        iv_reduce(&s->iv[d]); s->cg[d] = (Cong){1, 0}; s->st[d] = nst; oct_forget(s, d);
        if (nw && in->w == 64) {
            if (base >= 0 && idx < 0 && base != d) { oct_add(s, 2*base, 2*d, (__int128)disp); oct_add(s, 2*d, 2*base, -(__int128)disp); }
            else if (base_zero && idx >= 0 && sc == 1 && idx != d) { oct_add(s, 2*idx, 2*d, (__int128)disp); oct_add(s, 2*d, 2*idx, -(__int128)disp); }
        }
        flags_inval_var(s, d); break;
    }
    case OP_CMP: case OP_CMPI: case OP_TEST:
        if (in->op == OP_TEST && src >= 0 && src != d) { flags_clear(s); break; }
        s->sz_flag = s->cf_flag = (FlagOp){true, in->op == OP_CMPI, in->op == OP_TEST, true, in->w, d, src, in->imm};
        s->cf_same_as_sz = true; break;
    case OP_SETCC: {
        bool lo8 = (s->iv[d].u64_hi <= 0xFFu); uint8_t nr = (s->reg[d] == REG_SCALAR) ? REG_SCALAR : REG_TOP;
        st_inval(s, d); s->reg[d] = nr; s->iv[d] = iv_top();
        if (lo8) { s->iv[d].u64_lo = 0; s->iv[d].u64_hi = 1; iv_reduce(&s->iv[d]); }
        s->cg[d] = (Cong){1, 0}; s->st[d].valid = false; oct_forget(s, d); flags_inval_var(s, d); break;
    }
    case OP_CMOV: {
        State t = *s, f = *s; refine_branch(&t, in->cc); refine_branch(&f, cc_neg(in->cc));
        if (!t.bot) {
            if (in->w == 64) {
                Stride pst = t.st[d];
                bool min_ip = (pst.valid && pst.w_var == CELL_ONE && t.oct[2*d][2*src] <= 0);
                copy_cell(&t, d, src);
                if (min_ip && !t.st[d].valid) { t.st[d] = pst; t.st[d].is_upper = true; }
            } else if (in->w == 32) zero_ext32_cell(&t, d, src);
            else { st_inval(&t, d); t.reg[d] = (t.reg[d] == REG_SCALAR) ? REG_SCALAR : REG_TOP; t.iv[d] = iv_top(); t.cg[d] = (Cong){1, 0}; t.st[d].valid = false; oct_forget(&t, d); flags_inval_var(&t, d); }
            state_reduce(&t);
        }
        if (!f.bot) { if (in->w == 32) zero_ext32_cell(&f, d, d); state_reduce(&f); }
        *s = state_join(&t, &f); break;
    }
    case OP_LOAD:
        if (audit && !check_mem(s, fn, src, in->idx, in->scale, in->imm, in->w)) (*fails)++;
        st_inval(s, d); s->reg[d] = REG_SCALAR; s->iv[d] = iv_top();
        if (in->w <= 4) { s->iv[d].u64_lo = 0; s->iv[d].u64_hi = (in->w == 1) ? 0xFFu : (in->w == 2) ? 0xFFFFu : 0xFFFFFFFFu; }
        iv_reduce(&s->iv[d]); s->cg[d] = (Cong){1, 0}; s->st[d].valid = false; oct_forget(s, d); flags_inval_var(s, d); break;
    case OP_STORE:
        if (audit && !check_mem(s, fn, d, in->idx, in->scale, in->imm, in->w)) (*fails)++;
        break;
    case OP_REP_MOVS: case OP_REP_STOS: {
        bool is_movs = (in->op == OP_REP_MOVS);
        if (audit) {
            if (!check_obl6(s, fn, s->reg[d], d, 0, in->w, in->idx)) (*fails)++;
            if (is_movs && !check_obl6(s, fn, s->reg[src], src, 0, in->w, in->idx)) (*fails)++;
        }
        int cnt = in->idx;
        if (cnt >= 0) {
            int ptrs[2] = {d, is_movs ? src : -1};
            for (int pi = 0; pi < 2; pi++) if (ptrs[pi] >= 0) {
                int p = ptrs[pi];
                __int128 lo = (__int128)s->iv[p].s64_lo + (__int128)in->w * s->iv[cnt].s64_lo;
                __int128 hi = (__int128)s->iv[p].s64_hi + (__int128)in->w * s->iv[cnt].s64_hi;
                bool nw = (s->iv[cnt].s64_lo >= 0 && fit_i64(lo) && fit_i64(hi));
                uint8_t nr = nw ? s->reg[p] : REG_TOP;
                st_inval(s, p); s->reg[p] = nr; s->iv[p] = iv_top();
                if (nw) { s->iv[p].s64_lo = (int64_t)lo; s->iv[p].s64_hi = (int64_t)hi; iv_reduce(&s->iv[p]); }
                s->cg[p] = (Cong){1, 0}; s->st[p].valid = false; oct_forget(s, p); flags_inval_var(s, p);
            }
            st_inval(s, cnt); state_set_const(s, cnt, 0); flags_inval_var(s, cnt);
        }
        break;
    }
    case OP_SYSCALL: {
        if (audit && (in->sys == SYS_READ || in->sys == SYS_GETDENTS64 || in->sys == SYS_WRITE) && !check_obl6(s, fn, s->reg[src], src, 0, 1, in->idx)) (*fails)++;
        if (audit && in->sys == SYS_EPOLL_PWAIT && !check_obl6(s, fn, s->reg[src], src, 0, 12, in->idx)) (*fails)++;
        int64_t hi = (in->idx >= 0) ? s->iv[in->idx].s64_hi : in->imm;
        st_inval(s, d); s->reg[d] = (in->sys == SYS_MMAP) ? (uint8_t)in->reg_id : REG_SCALAR;
        s->iv[d] = iv_top(); s->iv[d].s64_lo = -4095; s->iv[d].s64_hi = imax(-1, hi);
        iv_reduce(&s->iv[d]); s->cg[d] = (Cong){1, 0}; s->st[d].valid = false; oct_forget(s, d);
        if (in->idx >= 0 && in->sys != SYS_MMAP && s->iv[in->idx].s64_lo >= 0) oct_add(s, 2*in->idx, 2*d, 0);
        flags_clear(s); break;
    }
    case OP_CALL: {
        const FuncSummary *cs = (fn->callees && in->reg_id >= 0 && in->reg_id < fn->n_callees) ? &fn->callees[in->reg_id] : NULL;
        if (!cs || !cs->valid) { if (audit) (*fails)++; s->bot = true; break; }
        if (audit) for (int k = 0; k < cs->n_args && k < 6; k++) {
            int ac = in->call_args[k];
            if (ac < 0 || ac >= s->n || (cs->arg_reg[k] != REG_TOP && s->reg[ac] != cs->arg_reg[k]) ||
                s->iv[ac].s64_lo < cs->arg_iv[k].s64_lo || s->iv[ac].s64_hi > cs->arg_iv[k].s64_hi ||
                s->iv[ac].u64_lo < cs->arg_iv[k].u64_lo || s->iv[ac].u64_hi > cs->arg_iv[k].u64_hi) (*fails)++;
        }
        if (d >= 0 && d < s->n) {
            st_inval(s, d); s->reg[d] = cs->ret_reg; s->iv[d] = cs->ret_iv; iv_reduce(&s->iv[d]);
            s->cg[d] = (Cong){1, 0}; s->st[d].valid = false; oct_forget(s, d);
            if (cs->ret_le_arg >= 0 && cs->ret_le_arg < cs->n_args) {
                int ac = in->call_args[cs->ret_le_arg];
                if (ac >= 0 && ac < s->n && ac != d) { oct_add(s, 2*ac, 2*d, 0); oct_close(s); }
            }
        }
        uint64_t clob = cs->mod_globals | cs->clobber_mask;
        for (int v = 0; v < s->n && v < 64; v++) if (v != d && ((clob >> v) & 1ULL)) {
            st_inval(s, v); s->reg[v] = REG_TOP; s->iv[v] = iv_top(); s->cg[v] = (Cong){1, 0}; s->st[v].valid = false; oct_forget(s, v);
        }
        flags_clear(s); break;
    }
    }
    state_reduce(s);
}

static void apply_inner_havoc(State *cur, const FuncCFG *fn, const State *inv, const bool lnodes[MAX_BB][MAX_BB], int b) {
    int n0 = fn->n_cells; bool iwr[MAX_V] = {0};
    for (int u = 0; u < fn->n_blocks; u++) if (lnodes[b][u])
        for (int k = 0; k < fn->blocks[u].n_insns; k++) mark_insn_written(fn, &fn->blocks[u].insns[k], iwr);
    for (int w = 0; w < n0; w++) if (iwr[w]) {
        oct_forget(cur, w); st_inval(cur, w);
        cur->reg[w] = inv[b].reg[w]; cur->iv[w] = inv[b].iv[w]; cur->cg[w] = inv[b].cg[w]; cur->st[w] = inv[b].st[w];
    }
    for (int i = 0; i < 2 * n0; i++) for (int j = 0; j < 2 * n0; j++) if (inv[b].oct[i][j] < cur->oct[i][j]) cur->oct[i][j] = inv[b].oct[i][j];
    flags_clear(cur); state_reduce(cur);
}

static bool check_loop_term(const FuncCFG *fn, const State *inv, const bool lnodes[MAX_BB][MAX_BB],
                            const bool done[MAX_BB], int header, bool cut_back[MAX_BB][MAX_BB]) {
    const bool *in_loop = lnodes[header];
    bool written[MAX_V] = {0}; int bu[MAX_BB], bdir[MAX_BB], nb = 0;
    for (int b = 0; b < fn->n_blocks; b++) if (in_loop[b]) {
        for (int k = 0; k < fn->blocks[b].n_insns; k++) mark_insn_written(fn, &fn->blocks[b].insns[k], written);
        if (fn->blocks[b].succ_true == header && !fn->blocks[b].true_is_env_cut && !cut_back[b][header]) { bu[nb] = b; bdir[nb++] = 1; }
        if (fn->blocks[b].succ_false == header && !fn->blocks[b].false_is_env_cut && !cut_back[b][header]) { bu[nb] = b; bdir[nb++] = 0; }
    }
    if (nb == 0) return true;
    int n0 = fn->n_cells, ghost = n0; if (n0 + 1 > MAX_V) return false;
    bool cov[MAX_BB] = {0}; int rem = nb;
    static State gs[MAX_BB];
    for (int lvl = 0; lvl < n0 && rem > 0; lvl++) {
        bool peeled = false;
        for (int v = 0; v < n0 && !peeled; v++) {
            if (!written[v] || inv[header].bot) continue;
            for (int b = 0; b < fn->n_blocks; b++) gs[b].bot = true;
            gs[header] = inv[header]; gs[header].n = n0 + 1;
            gs[header].reg[ghost] = gs[header].reg[v]; gs[header].iv[ghost] = gs[header].iv[v];
            gs[header].cg[ghost] = gs[header].cg[v]; gs[header].st[ghost].valid = false;
            oct_forget(&gs[header], ghost); oct_add(&gs[header], 2*ghost, 2*v, 0); oct_add(&gs[header], 2*v, 2*ghost, 0);
            state_reduce(&gs[header]);
            bool wr[MAX_V] = {0};
            for (int it = 0; it < fn->n_blocks; it++) for (int b = 0; b < fn->n_blocks; b++) if (in_loop[b] && !gs[b].bot) {
                State cur = gs[b];
                if (b != header && done[b]) apply_inner_havoc(&cur, fn, inv, lnodes, b);
                bool hitB = false;
                for (int k = 0; k < fn->blocks[b].n_insns; k++) {
                    if (insn_is_blocking(fn, &fn->blocks[b].insns[k])) { hitB = true; break; }
                    exec_insn(&cur, fn, &fn->blocks[b].insns[k], false, NULL, wr);
                }
                if (hitB || cur.bot) continue;
                const Block *blk = &fn->blocks[b];
                int sc[2] = {blk->succ_true, blk->succ_false};
                CondCode cc[2] = {blk->br_cc, blk->br_cc ? cc_neg(blk->br_cc) : CC_NONE};
                bool ec[2] = {blk->true_is_env_cut, blk->false_is_env_cut};
                for (int e = 0; e < 2; e++) {
                    int nxt = sc[e]; if (nxt < 0 || !in_loop[nxt] || nxt == header || ec[e] || cut_back[b][nxt]) continue;
                    State es = cur; if (cc[e] != CC_NONE) refine_branch(&es, cc[e]);
                    gs[nxt] = state_join(&gs[nxt], &es); state_reduce(&gs[nxt]);
                }
            }
            if (wr[v]) continue;
            for (int dir = 0; dir < 2 && !peeled; dir++) {
                bool ok = true, any = false, se[MAX_BB] = {0};
                for (int e = 0; e < nb; e++) if (!cov[e]) {
                    int u = bu[e]; if (gs[u].bot) { se[e] = any = true; continue; }
                    State cur = gs[u];
                    if (u != header && done[u]) apply_inner_havoc(&cur, fn, inv, lnodes, u);
                    bool hitB = false;
                    for (int k = 0; k < fn->blocks[u].n_insns; k++) {
                        if (insn_is_blocking(fn, &fn->blocks[u].insns[k])) { hitB = true; break; }
                        exec_insn(&cur, fn, &fn->blocks[u].insns[k], false, NULL, wr);
                    }
                    if (hitB) { se[e] = any = true; continue; }
                    CondCode cc = bdir[e] ? fn->blocks[u].br_cc : cc_neg(fn->blocks[u].br_cc);
                    if (fn->blocks[u].br_cc != CC_NONE) refine_branch(&cur, cc);
                    if (cur.bot) { se[e] = any = true; continue; }
                    if (wr[v]) { ok = false; break; }
                    __int128 db = (dir == 0) ? cur.oct[2*v][2*ghost] : cur.oct[2*ghost][2*v];
                    bool bnd = (dir == 0) ? (inv[header].iv[v].s64_hi < INT64_MAX) : (inv[header].iv[v].s64_lo > INT64_MIN);
                    if (!bnd) for (int U = 0; U < n0; U++) if (!written[U]) {
                        if (dir == 0 && inv[header].oct[2*U][2*v] < OCT_INF) bnd = true;
                        if (dir == 1 && inv[header].oct[2*v][2*U] < OCT_INF) bnd = true;
                    }
                    if (!bnd || db > 0) { ok = false; break; }
                    if (db <= -1) { se[e] = any = true; }
                }
                if (ok && any) { for (int e = 0; e < nb; e++) if (se[e] && !cov[e]) { cov[e] = true; rem--; } peeled = true; }
            }
        }
        if (!peeled) break;
    }
    return rem == 0;
}

static void dfs_headers(const FuncCFG *fn, int u, uint8_t color[MAX_BB], bool hdr[MAX_BB], bool reach[MAX_BB]) {
    color[u] = 1; reach[u] = true;
    int sc[2] = {fn->blocks[u].succ_true, fn->blocks[u].succ_false};
    for (int e = 0; e < 2; e++) if (sc[e] >= 0 && sc[e] < fn->n_blocks) {
        if (color[sc[e]] == 1) hdr[sc[e]] = true;
        else if (color[sc[e]] == 0) dfs_headers(fn, sc[e], color, hdr, reach);
    }
    color[u] = 2;
}

static VerifyResult verify_core(const FuncCFG *fn, const State *init, State out_closed[MAX_BB]) {
    static State unclosed[MAX_BB], closed[MAX_BB], next_in[MAX_BB];
    uint8_t color[MAX_BB] = {0}; bool dfs_hdr[MAX_BB] = {0}, reach[MAX_BB] = {0};
    dfs_headers(fn, fn->entry, color, dfs_hdr, reach);
    for (int i = 0; i < fn->n_blocks; i++) unclosed[i].bot = closed[i].bot = true;
    unclosed[fn->entry] = closed[fn->entry] = *init; state_reduce(&closed[fn->entry]);

    bool converged = false;
    for (int it = 0; it < 128; it++) {
        bool ch = false;
        for (int b = 0; b < fn->n_blocks; b++) if (!closed[b].bot) {
            State cur = closed[b];
            for (int k = 0; k < fn->blocks[b].n_insns; k++) exec_insn(&cur, fn, &fn->blocks[b].insns[k], false, NULL, NULL);
            const Block *blk = &fn->blocks[b];
            int sc[2] = {blk->succ_true, blk->succ_false};
            CondCode cc[2] = {blk->br_cc, blk->br_cc ? cc_neg(blk->br_cc) : CC_NONE};
            for (int e = 0; e < 2; e++) if (sc[e] >= 0) {
                State es = cur; if (cc[e] != CC_NONE) refine_branch(&es, cc[e]);
                if (es.bot) continue;
                bool wh = dfs_hdr[sc[e]] || fn->blocks[sc[e]].is_header;
                State j = wh ? state_widen(&unclosed[sc[e]], &es, fn) : state_join(&unclosed[sc[e]], &es);
                if (!state_leq(&j, &unclosed[sc[e]])) { unclosed[sc[e]] = closed[sc[e]] = j; state_reduce(&closed[sc[e]]); ch = true; }
            }
        }
        if (!ch) { converged = true; break; }
    }
    VerifyResult res = {true, true, false, 0, 0};
    if (!converged) { res.obl6_ok = res.obl7_ok = false; res.obl6_fails = res.obl7_fails = 1; return res; }
    for (int np = 0; np < 2; np++) {
        for (int i = 0; i < fn->n_blocks; i++) next_in[i].bot = true;
        next_in[fn->entry] = *init; state_reduce(&next_in[fn->entry]);
        for (int b = 0; b < fn->n_blocks; b++) if (!closed[b].bot) {
            State cur = closed[b];
            for (int k = 0; k < fn->blocks[b].n_insns; k++) exec_insn(&cur, fn, &fn->blocks[b].insns[k], false, NULL, NULL);
            const Block *blk = &fn->blocks[b];
            int sc[2] = {blk->succ_true, blk->succ_false};
            CondCode cc[2] = {blk->br_cc, blk->br_cc ? cc_neg(blk->br_cc) : CC_NONE};
            for (int e = 0; e < 2; e++) if (sc[e] >= 0) {
                State es = cur; if (cc[e] != CC_NONE) refine_branch(&es, cc[e]);
                next_in[sc[e]] = state_join(&next_in[sc[e]], &es);
            }
        }
        for (int i = 0; i < fn->n_blocks; i++) if (!next_in[i].bot) { state_reduce(&next_in[i]); closed[i] = next_in[i]; }
    }
    if (out_closed) for (int i = 0; i < fn->n_blocks; i++) out_closed[i] = closed[i];
    if (fn->global_mask != 0 && !fn->global_init_ok) res.obl6_fails++;
    for (int b = 0; b < fn->n_blocks; b++) if (!closed[b].bot) {
        State cur = closed[b];
        for (int k = 0; k < fn->blocks[b].n_insns; k++) exec_insn(&cur, fn, &fn->blocks[b].insns[k], true, &res.obl6_fails, NULL);
    }
    res.obl6_ok = (res.obl6_fails == 0);

    bool adj[MAX_BB][MAX_BB] = {0}, cut_back[MAX_BB][MAX_BB] = {0}, blk_hasB[MAX_BB] = {0};
    for (int b = 0; b < fn->n_blocks; b++) if (!closed[b].bot) {
        for (int k = 0; k < fn->blocks[b].n_insns; k++) if (insn_is_blocking(fn, &fn->blocks[b].insns[k])) blk_hasB[b] = true;
        if (blk_hasB[b]) continue;
        if (fn->blocks[b].succ_true >= 0 && !fn->blocks[b].true_is_env_cut && !closed[fn->blocks[b].succ_true].bot) adj[b][fn->blocks[b].succ_true] = true;
        if (fn->blocks[b].succ_false >= 0 && !fn->blocks[b].false_is_env_cut && !closed[fn->blocks[b].succ_false].bot) adj[b][fn->blocks[b].succ_false] = true;
    }
    bool dom[MAX_BB][MAX_BB];
    for (int b = 0; b < fn->n_blocks; b++) for (int d = 0; d < fn->n_blocks; d++) dom[b][d] = (b == fn->entry) ? (d == fn->entry) : reach[b];
    for (int it = 0; it < fn->n_blocks; it++) for (int b = 0; b < fn->n_blocks; b++) if (reach[b] && b != fn->entry) {
        bool nd[MAX_BB], anyp = false; for (int d = 0; d < fn->n_blocks; d++) nd[d] = true;
        for (int p = 0; p < fn->n_blocks; p++) if (reach[p] && (fn->blocks[p].succ_true == b || fn->blocks[p].succ_false == b)) {
            anyp = true; for (int d = 0; d < fn->n_blocks; d++) nd[d] = nd[d] && dom[p][d];
        }
        if (anyp) { for (int d = 0; d < fn->n_blocks; d++) dom[b][d] = nd[d]; dom[b][b] = true; }
    }
    bool lnodes[MAX_BB][MAX_BB] = {0}; int lsize[MAX_BB] = {0};
    for (int h = 0; h < fn->n_blocks; h++) if (reach[h] && !closed[h].bot && !blk_hasB[h]) {
        bool has_be = false;
        for (int u = 0; u < fn->n_blocks; u++) if (adj[u][h] && dom[u][h]) { has_be = true; lnodes[h][u] = lnodes[h][h] = true; }
        if (!has_be) continue;
        for (int it = 0; it < fn->n_blocks; it++) for (int u = 0; u < fn->n_blocks; u++) if (lnodes[h][u] && u != h)
            for (int p = 0; p < fn->n_blocks; p++) if (adj[p][u] && dom[p][h]) lnodes[h][p] = true;
        for (int b = 0; b < fn->n_blocks; b++) if (lnodes[h][b]) lsize[h]++;
    }
    bool done[MAX_BB] = {0};
    for (int step = 0; step < fn->n_blocks; step++) {
        int best = -1;
        for (int h = 0; h < fn->n_blocks; h++) if (!done[h] && lsize[h] > 0 && (best < 0 || lsize[h] < lsize[best])) best = h;
        if (best < 0) break;
        done[best] = true;
        if (!check_loop_term(fn, closed, lnodes, done, best, cut_back)) res.obl7_fails++;
        for (int u = 0; u < fn->n_blocks; u++) if (adj[u][best] && dom[u][best]) cut_back[u][best] = true;
    }
    bool r[MAX_BB][MAX_BB];
    for (int i = 0; i < fn->n_blocks; i++) for (int j = 0; j < fn->n_blocks; j++) r[i][j] = adj[i][j] && !cut_back[i][j];
    for (int k = 0; k < fn->n_blocks; k++) for (int i = 0; i < fn->n_blocks; i++) for (int j = 0; j < fn->n_blocks; j++) if (r[i][k] && r[k][j]) r[i][j] = true;
    for (int i = 0; i < fn->n_blocks; i++) if (r[i][i]) res.obl7_fails++;
    res.obl7_ok = (res.obl7_fails == 0);

    bool reach_noB[MAX_BB] = {0}; if (!closed[fn->entry].bot) reach_noB[fn->entry] = true;
    for (int it = 0; it < fn->n_blocks; it++) for (int u = 0; u < fn->n_blocks; u++) if (reach_noB[u] && !blk_hasB[u]) {
        int sc[2] = {fn->blocks[u].succ_true, fn->blocks[u].succ_false};
        for (int e = 0; e < 2; e++) if (sc[e] >= 0 && !closed[sc[e]].bot) reach_noB[sc[e]] = true;
    }
    bool can_exit_noB = false;
    for (int b = 0; b < fn->n_blocks; b++) if (reach_noB[b] && !blk_hasB[b])
        if (fn->blocks[b].succ_true < 0 || (fn->blocks[b].br_cc != CC_NONE && fn->blocks[b].succ_false < 0)) can_exit_noB = true;
    res.must_wait_B = res.obl7_ok && !can_exit_noB;
    return res;
}

/* ---------- Text IR CLI Runner for gas_ingest.py ---------- */
#ifndef ARF_PROD_LIB
static OpKind parse_op(const char *s) {
    static const char *names[] = {
        "NOP","MOV","MOVI","MOVZX","MOVSX","ADD","ADDI","SUB","SUBI","INC","DEC",
        "IMUL","IMULI","SHL","SHR","SAR","ANDI","LEA","CMP","CMPI","TEST","CMOV","SETCC",
        "LOAD","STORE","REP_MOVS","REP_STOS","SYSCALL","SET_PTR","CALL"
    };
    for (int i = 0; i < (int)(sizeof(names)/sizeof(names[0])); i++) if (strcmp(s, names[i]) == 0) return (OpKind)i;
    return OP_NOP;
}

static CondCode parse_cc(const char *s) {
    static const char *names[] = {"NONE","EQ","NE","LT","LE","GT","GE","B","BE","A","AE","S","NS"};
    for (int i = 0; i < (int)(sizeof(names)/sizeof(names[0])); i++) if (strcmp(s, names[i]) == 0) return (CondCode)i;
    return CC_NONE;
}

static SysKind parse_sys(const char *s) {
    if (strcmp(s, "READ") == 0) return SYS_READ;
    if (strcmp(s, "GETDENTS64") == 0) return SYS_GETDENTS64;
    if (strcmp(s, "EPOLL_PWAIT") == 0) return SYS_EPOLL_PWAIT;
    if (strcmp(s, "WRITE") == 0) return SYS_WRITE;
    if (strcmp(s, "MMAP") == 0) return SYS_MMAP;
    return SYS_NONE;
}

static double now_ms(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6; }

int main(int argc, char **argv) {
    FILE *fp = (argc >= 2 && strcmp(argv[1], "-") != 0) ? fopen(argv[1], "r") : stdin;
    if (!fp) { fprintf(stderr, "error: cannot open %s\n", argv[1]); return 2; }
    static FuncCFG fn; static State init;
    char line[512]; int cur_b = -1, total = 0, passed = 0;
    double total_ms = 0.0;
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') continue;
        char kw[32]; if (sscanf(line, "%31s", kw) != 1) continue;
        if (strcmp(kw, "FUNC") == 0) {
            memset(&fn, 0, sizeof(fn));
            unsigned long long gmask = 0; int gok = 0;
            sscanf(line, "%*s %63s %d %d %d %llu %d", fn.name, &fn.n_cells, &fn.n_blocks, &fn.entry, &gmask, &gok);
            fn.global_mask = (uint64_t)gmask; fn.global_init_ok = (gok != 0);
            fn.n_regions = 2;
            strcpy(fn.regions[0].name, "SCALAR");
            strcpy(fn.regions[1].name, "STACK"); fn.regions[1].cap = 4096;
            for (int i = 0; i < fn.n_blocks; i++) { fn.blocks[i].id = i; fn.blocks[i].succ_true = fn.blocks[i].succ_false = -1; }
            state_init_top(&init, fn.n_cells);
            cur_b = -1;
        } else if (strcmp(kw, "REGION") == 0) {
            int rid = 0, wc = -1, hc = -1, unt = 0; long long cap = 0, st = 1; char rname[32] = "";
            sscanf(line, "%*s %d %31s %lld %lld %d %d %d", &rid, rname, &cap, &st, &wc, &hc, &unt);
            if (rid >= 0 && rid < MAX_REGIONS) {
                snprintf(fn.regions[rid].name, sizeof(fn.regions[rid].name), "%s", rname);
                fn.regions[rid].cap = cap; fn.regions[rid].stride = st;
                fn.regions[rid].w_cell = wc; fn.regions[rid].h_cell = hc; fn.regions[rid].untrusted = (unt != 0);
                if (rid + 1 > fn.n_regions) fn.n_regions = rid + 1;
            }
        } else if (strcmp(kw, "THRESH") == 0) {
            char *p = line + 6; long long v; int off = 0;
            while (fn.n_thresh < MAX_THRESH && sscanf(p, "%lld%n", &v, &off) == 1) { fn.thresholds[fn.n_thresh++] = v; p += off; }
        } else if (strcmp(kw, "INIT_RANGE") == 0) {
            int c = 0; long long lo = 0, hi = 0; sscanf(line, "%*s %d %lld %lld", &c, &lo, &hi);
            if (c >= 0 && c < fn.n_cells) state_set_range(&init, c, lo, hi);
        } else if (strcmp(kw, "INIT_CONST") == 0) {
            int c = 0; long long v = 0; sscanf(line, "%*s %d %lld", &c, &v);
            if (c >= 0 && c < fn.n_cells) state_set_const(&init, c, v);
        } else if (strcmp(kw, "INIT_PTR") == 0) {
            int c = 0, rid = 0; long long lo = 0, hi = 0; sscanf(line, "%*s %d %d %lld %lld", &c, &rid, &lo, &hi);
            if (c >= 0 && c < fn.n_cells) state_set_ptr(&init, c, (uint8_t)rid, lo, hi);
        } else if (strcmp(kw, "BLOCK") == 0) {
            int bid = 0, st = -1, sf = -1, te = 0, fe = 0, hdr = 0; char ccs[16] = "NONE";
            sscanf(line, "%*s %d %15s %d %d %d %d %d", &bid, ccs, &st, &sf, &te, &fe, &hdr);
            if (bid >= 0 && bid < fn.n_blocks) {
                cur_b = bid; fn.blocks[bid].br_cc = parse_cc(ccs);
                fn.blocks[bid].succ_true = st; fn.blocks[bid].succ_false = sf;
                fn.blocks[bid].true_is_env_cut = (te != 0); fn.blocks[bid].false_is_env_cut = (fe != 0);
                fn.blocks[bid].is_header = (hdr != 0);
            }
        } else if (strcmp(kw, "INSN") == 0 && cur_b >= 0 && fn.blocks[cur_b].n_insns < MAX_INSNS) {
            char ops[16] = "NOP", ccs[16] = "NONE", syss[16] = "NONE";
            int w = 64, dw = 0, dst = -1, src = -1, idx = -1, rid = -1, blk = 0; long long sc = 1, imm = 0;
            sscanf(line, "%*s %15s %d %d %d %d %d %lld %lld %15s %15s %d %d",
                   ops, &w, &dw, &dst, &src, &idx, &sc, &imm, ccs, syss, &rid, &blk);
            Insn in = {0}; in.op = parse_op(ops); in.w = w; in.dst_w = dw; in.dst = dst; in.src = src; in.idx = idx;
            in.scale = sc; in.imm = imm; in.cc = parse_cc(ccs); in.sys = parse_sys(syss); in.reg_id = rid; in.is_blocking = (blk != 0);
            fn.blocks[cur_b].insns[fn.blocks[cur_b].n_insns++] = in;
        } else if (strcmp(kw, "END_FUNC") == 0) {
            double t0 = now_ms();
            VerifyResult r = verify_core(&fn, &init, NULL);
            double dt = now_ms() - t0;
            total++; total_ms += dt;
            if (r.obl6_ok && r.obl7_ok) passed++;
            const char *tag = (r.obl6_ok && r.obl7_ok) ? "PROVED"
                            : (!r.obl6_ok && !r.obl7_ok) ? "REJ(6+7)"
                            : (!r.obl6_ok) ? "REJ(6)" : "REJ(7)";
            printf("%-26s | %-8s | obl6_fails=%d obl7_fails=%d must_wait_B=%d | %.2f ms\n",
                   fn.name, tag, r.obl6_fails, r.obl7_fails, r.must_wait_B, dt);
        }
    }
    if (fp != stdin) fclose(fp);
    printf("TOTAL: %d functions, %d PROVED, %d REJECTED, %.2f ms (%.2f ms/func)\n",
           total, passed, total - passed, total_ms, total ? total_ms / total : 0.0);
    return 0;
}
#endif
