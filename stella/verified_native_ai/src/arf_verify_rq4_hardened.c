/* arf_verify_rq4_hardened.c — Seam 1/2 P0-Hardened RQ4 Minimal Co-Design Core
 * Patches S1-1 (32-bit Q_ANDI zero-ext), S1-2 (32-bit ALU pointer-tag drop),
 * S1-4 & S1-6 (R_STACK indexed + varlen bounds checks in rq4_chk).
 * Domain: P x I_{64/32}^{+-} x Zones (n x n DBM) + 2-branch cmov + syntactic C1'/C2/C3/C4 checker.
 * Eliminates Congruences (C_{aZ+b}), Octagon sums (O_Z \ Zones), and 2-D Strides (S_{2D}).
 * Under C1' (bounded-half refill / drain-before-refill), C2 (explicit pos+w<=cap),
 * C3 (A1-default 1920x1080x4 + direct recomputation), and C4 (canonical 64/32-bit cmp;jcc),
 * discharges OBL-6 and OBL-7 in O(n^3) Zones closure with minimal auditable TCB.
 */
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#define RQ4_MAX_V   16
#define RQ4_MAX_REG 8
#define RQ4_MAX_BB  16
#define RQ4_MAX_IN  28
#define RQ4_MAX_TH  16
#define Z_INF       ((__int128)1 << 100)

typedef enum { R_SCALAR = 0, R_STACK = 1, R_TOP = 255 } RKind;
typedef enum {
    C_NONE = 0, C_EQ, C_NE, C_LT, C_LE, C_GT, C_GE, C_B, C_BE, C_A, C_AE
} Rq4CC;
typedef enum {
    Q_NOP = 0, Q_MOV, Q_MOVI, Q_ADD, Q_ADDI, Q_SUB, Q_SUBI, Q_INC, Q_DEC,
    Q_IMUL, Q_SHL, Q_SHR, Q_ANDI, Q_LEA, Q_CMP, Q_CMPI, Q_CMOV,
    Q_LOAD, Q_STORE, Q_REP_MOVS, Q_SYSCALL, Q_SET_PTR
} Rq4Op;
typedef enum { QS_NONE = 0, QS_READ, QS_GETDENTS64, QS_EPOLL_PWAIT, QS_WRITE } Rq4Sys;

typedef struct { const char *name; int64_t cap; bool untrusted; } Rq4Reg;
typedef struct {
    uint64_t u64_lo, u64_hi; int64_t s64_lo, s64_hi;
    uint32_t u32_lo, u32_hi; int32_t s32_lo, s32_hi;
} Rq4Iv;
typedef struct { bool valid, is_imm, signed_ok; int w, lhs, rhs; int64_t imm; } Rq4Flag;
typedef struct {
    bool bot, cf_same; int n;
    uint8_t reg[RQ4_MAX_V];
    Rq4Iv iv[RQ4_MAX_V];
    __int128 z[RQ4_MAX_V][RQ4_MAX_V]; /* Zones DBM: v_j - v_i <= z[i][j] */
    Rq4Flag sz, cf;
} Rq4State;
typedef struct {
    Rq4Op op; int w, dst, src, idx, rid; int64_t scale, imm; Rq4CC cc; Rq4Sys sys; bool is_blocking;
} Rq4Insn;
typedef struct {
    int n_insns, st, sf; Rq4Insn in[RQ4_MAX_IN]; Rq4CC cc; bool t_env, f_env, hdr;
} Rq4Blk;
typedef struct {
    const char *name; int n_cells, n_regs, n_bb, entry, n_th;
    Rq4Reg regs[RQ4_MAX_REG]; Rq4Blk bb[RQ4_MAX_BB]; int64_t th[RQ4_MAX_TH];
} Rq4Func;
typedef struct { bool conv_ok, obl6_ok, obl7_ok; int conv_fails, obl6_fails, obl7_fails; } Rq4Res;

static int64_t  rmin(int64_t a, int64_t b)   { return a < b ? a : b; }
static int64_t  rmax(int64_t a, int64_t b)   { return a > b ? a : b; }
static uint64_t rumin(uint64_t a, uint64_t b){ return a < b ? a : b; }
static uint64_t rumax(uint64_t a, uint64_t b){ return a > b ? a : b; }
static __int128 zclamp(__int128 v)           { return v >= Z_INF ? Z_INF : (v <= -Z_INF ? -Z_INF : v); }
static Rq4Iv    riv_top(void)                { return (Rq4Iv){0, UINT64_MAX, INT64_MIN, INT64_MAX, 0, UINT32_MAX, INT32_MIN, INT32_MAX}; }
static Rq4Iv    riv_k(uint64_t u)            { return (Rq4Iv){u, u, (int64_t)u, (int64_t)u, (uint32_t)u, (uint32_t)u, (int32_t)u, (int32_t)u}; }
static Rq4CC    rcc_neg(Rq4CC c)             { static const Rq4CC t[] = {C_NONE,C_NE,C_EQ,C_GE,C_GT,C_LE,C_LT,C_AE,C_A,C_BE,C_B}; return t[c]; }

static bool riv_red(Rq4Iv *x) {
    for (int p = 0; p < 2; p++) {
        if (x->u64_lo > x->u64_hi || x->s64_lo > x->s64_hi || x->u32_lo > x->u32_hi || x->s32_lo > x->s32_hi) return false;
        if (x->s64_lo >= 0 || x->s64_hi < 0) { x->u64_lo = rumax(x->u64_lo, (uint64_t)x->s64_lo); x->u64_hi = rumin(x->u64_hi, (uint64_t)x->s64_hi); }
        if (x->u64_hi <= (uint64_t)INT64_MAX || x->u64_lo >= ((uint64_t)1 << 63)) { x->s64_lo = rmax(x->s64_lo, (int64_t)x->u64_lo); x->s64_hi = rmin(x->s64_hi, (int64_t)x->u64_hi); }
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
        if (x->u64_hi <= UINT32_MAX) { x->u64_lo = rumax(x->u64_lo, x->u32_lo); x->u64_hi = rumin(x->u64_hi, x->u32_hi); }
        if (x->s64_lo >= INT32_MIN && x->s64_hi <= INT32_MAX) {
            if (x->s64_lo > x->s32_lo) x->s32_lo = (int32_t)x->s64_lo;
            if (x->s64_hi < x->s32_hi) x->s32_hi = (int32_t)x->s64_hi;
            x->s64_lo = rmax(x->s64_lo, x->s32_lo); x->s64_hi = rmin(x->s64_hi, x->s32_hi);
        }
    }
    return !(x->u64_lo > x->u64_hi || x->s64_lo > x->s64_hi || x->u32_lo > x->u32_hi || x->s32_lo > x->s32_hi);
}

static void z_add(Rq4State *s, int i, int j, __int128 c) { c = zclamp(c); if (c < s->z[i][j]) s->z[i][j] = c; }
static void z_forget(Rq4State *s, int v) {
    for (int k = 0; k < s->n; k++) s->z[v][k] = s->z[k][v] = Z_INF;
    s->z[v][v] = 0;
}
static void z_close(Rq4State *s) {
    if (s->bot) return;
    for (int k = 0; k < s->n; k++)
        for (int i = 0; i < s->n; i++) if (s->z[i][k] < Z_INF)
            for (int j = 0; j < s->n; j++) if (s->z[k][j] < Z_INF) {
                __int128 d = zclamp(s->z[i][k] + s->z[k][j]); if (d < s->z[i][j]) s->z[i][j] = d;
            }
    for (int i = 0; i < s->n; i++) { if (s->z[i][i] < 0) { s->bot = true; return; } s->z[i][i] = 0; }
}

static void rf_inval(Rq4State *s, int v) {
    if (s->sz.valid && (s->sz.lhs == v || (!s->sz.is_imm && s->sz.rhs == v))) { s->sz.valid = false; s->cf_same = false; }
    if (s->cf.valid && (s->cf.lhs == v || (!s->cf.is_imm && s->cf.rhs == v))) { s->cf.valid = false; s->cf_same = false; }
}
static void rq4_init_top(Rq4State *s, int n) {
    memset(s, 0, sizeof(*s)); s->n = n;
    for (int i = 0; i < n; i++) { s->reg[i] = R_SCALAR; s->iv[i] = riv_top(); for (int j = 0; j < n; j++) s->z[i][j] = (i == j) ? 0 : Z_INF; }
}
static void rq4_set_range(Rq4State *s, int v, int64_t lo, int64_t hi) {
    s->reg[v] = R_SCALAR; s->iv[v] = riv_top(); s->iv[v].s64_lo = lo; s->iv[v].s64_hi = hi; riv_red(&s->iv[v]); z_forget(s, v);
}
static void rq4_reduce(Rq4State *s) {
    if (s->bot) return;
    for (int i = 0; i < s->n; i++) if (!riv_red(&s->iv[i])) { s->bot = true; return; }
    z_close(s); if (s->bot) return;
    for (int i = 0; i < s->n; i++) for (int j = 0; j < s->n; j++) if (i != j && s->z[i][j] < Z_INF) {
        __int128 hi = (__int128)s->iv[i].s64_hi + s->z[i][j], lo = (__int128)s->iv[j].s64_lo - s->z[i][j];
        if (hi < s->iv[j].s64_hi && hi >= INT64_MIN) s->iv[j].s64_hi = (int64_t)hi;
        if (lo > s->iv[i].s64_lo && lo <= INT64_MAX) s->iv[i].s64_lo = (int64_t)lo;
    }
    for (int i = 0; i < s->n; i++) if (!riv_red(&s->iv[i])) { s->bot = true; return; }
}
static Rq4State rq4_join(const Rq4State *a, const Rq4State *b) {
    if (a->bot) return *b;
    if (b->bot) return *a;
    Rq4State r = *a;
    for (int i = 0; i < r.n; i++) {
        r.reg[i] = (a->reg[i] == b->reg[i]) ? a->reg[i] : R_TOP;
        r.iv[i] = (Rq4Iv){ rumin(a->iv[i].u64_lo, b->iv[i].u64_lo), rumax(a->iv[i].u64_hi, b->iv[i].u64_hi),
                           rmin(a->iv[i].s64_lo, b->iv[i].s64_lo), rmax(a->iv[i].s64_hi, b->iv[i].s64_hi),
                           a->iv[i].u32_lo < b->iv[i].u32_lo ? a->iv[i].u32_lo : b->iv[i].u32_lo,
                           a->iv[i].u32_hi > b->iv[i].u32_hi ? a->iv[i].u32_hi : b->iv[i].u32_hi,
                           a->iv[i].s32_lo < b->iv[i].s32_lo ? a->iv[i].s32_lo : b->iv[i].s32_lo,
                           a->iv[i].s32_hi > b->iv[i].s32_hi ? a->iv[i].s32_hi : b->iv[i].s32_hi };
        for (int j = 0; j < r.n; j++) r.z[i][j] = a->z[i][j] > b->z[i][j] ? a->z[i][j] : b->z[i][j];
    }
    r.sz.valid = r.cf.valid = r.cf_same = false; return r;
}
static __int128 rq4_th(__int128 v, const Rq4Func *fn) {
    __int128 best = Z_INF;
    for (int i = 0; i < fn->n_th; i++) { if (fn->th[i] >= v && fn->th[i] < best) best = fn->th[i]; if (-fn->th[i] >= v && -fn->th[i] < best) best = -fn->th[i]; }
    return best;
}
static Rq4State rq4_widen(const Rq4State *a, const Rq4State *b, const Rq4Func *fn) {
    if (a->bot) return *b;
    if (b->bot) return *a;
    Rq4State r = rq4_join(a, b);
    for (int i = 0; i < r.n; i++) {
        bool ws64 = false, wu64 = false, ws32 = false, wu32 = false;
        if (b->iv[i].s64_hi > a->iv[i].s64_hi) { __int128 t = rq4_th(b->iv[i].s64_hi, fn); r.iv[i].s64_hi = t < INT64_MAX ? (int64_t)t : INT64_MAX; ws64 = true; }
        if (b->iv[i].s64_lo < a->iv[i].s64_lo) { __int128 t = rq4_th(-(__int128)b->iv[i].s64_lo, fn); r.iv[i].s64_lo = t < INT64_MAX ? -(int64_t)t : INT64_MIN; ws64 = true; }
        if (b->iv[i].u64_hi > a->iv[i].u64_hi) { __int128 t = rq4_th(b->iv[i].u64_hi, fn); r.iv[i].u64_hi = t < (__int128)UINT64_MAX ? (uint64_t)t : UINT64_MAX; wu64 = true; }
        if (b->iv[i].u64_lo < a->iv[i].u64_lo) { r.iv[i].u64_lo = 0; wu64 = true; }
        if (b->iv[i].u32_hi > a->iv[i].u32_hi) { __int128 t = rq4_th(b->iv[i].u32_hi, fn); r.iv[i].u32_hi = t <= UINT32_MAX ? (uint32_t)t : UINT32_MAX; wu32 = true; }
        if (b->iv[i].u32_lo < a->iv[i].u32_lo) { r.iv[i].u32_lo = 0; wu32 = true; }
        if (b->iv[i].s32_hi > a->iv[i].s32_hi) { r.iv[i].s32_hi = INT32_MAX; ws32 = true; }
        if (b->iv[i].s32_lo < a->iv[i].s32_lo) { r.iv[i].s32_lo = INT32_MIN; ws32 = true; }
        if (wu32 && r.iv[i].u32_hi > (uint32_t)INT32_MAX) { r.iv[i].s32_lo = INT32_MIN; r.iv[i].s32_hi = INT32_MAX; }
        if (ws32 && r.iv[i].s32_lo < 0 && r.iv[i].s32_hi >= 0) { r.iv[i].u32_lo = 0; r.iv[i].u32_hi = UINT32_MAX; }
        bool w32 = wu32 || ws32, w64 = ws64 || wu64 || w32;
        if (w32 && (r.iv[i].u64_lo >> 32) == (r.iv[i].u64_hi >> 32)) {
            uint64_t h = r.iv[i].u64_lo & 0xFFFFFFFF00000000ULL;
            r.iv[i].u64_lo = h | ((uint32_t)r.iv[i].u64_lo < r.iv[i].u32_lo ? (uint32_t)r.iv[i].u64_lo : r.iv[i].u32_lo);
            r.iv[i].u64_hi = h | ((uint32_t)r.iv[i].u64_hi > r.iv[i].u32_hi ? (uint32_t)r.iv[i].u64_hi : r.iv[i].u32_hi);
        }
        if (w32 && r.iv[i].s64_lo >= INT32_MIN && r.iv[i].s64_hi <= INT32_MAX) { r.iv[i].s64_lo = rmin(r.iv[i].s64_lo, r.iv[i].s32_lo); r.iv[i].s64_hi = rmax(r.iv[i].s64_hi, r.iv[i].s32_hi); }
        if (w32 && r.iv[i].u64_hi <= UINT32_MAX && r.iv[i].u64_hi > (uint64_t)INT32_MAX) r.iv[i].s64_hi = rmax(r.iv[i].s64_hi, (int64_t)r.iv[i].u64_hi);
        if (w64 && r.iv[i].u64_hi > (uint64_t)INT64_MAX) { r.iv[i].s64_lo = INT64_MIN; r.iv[i].s64_hi = INT64_MAX; }
        if (w64 && r.iv[i].s64_lo < 0 && r.iv[i].s64_hi >= 0) { r.iv[i].u64_lo = 0; r.iv[i].u64_hi = UINT64_MAX; }
        if ((ws64 || wu64) && (r.iv[i].u64_lo >> 32) != (r.iv[i].u64_hi >> 32)) { r.iv[i].u32_lo = 0; r.iv[i].u32_hi = UINT32_MAX; r.iv[i].s32_lo = INT32_MIN; r.iv[i].s32_hi = INT32_MAX; }
        for (int j = 0; j < r.n; j++) if (b->z[i][j] > a->z[i][j]) r.z[i][j] = rq4_th(b->z[i][j], fn);
    }
    return r;
}
static bool rq4_leq(const Rq4State *a, const Rq4State *b) {
    if (a->bot) return true;
    if (b->bot) return false;
    for (int i = 0; i < a->n; i++) {
        if ((b->reg[i] != R_TOP && a->reg[i] != b->reg[i]) ||
            a->iv[i].u64_lo < b->iv[i].u64_lo || a->iv[i].u64_hi > b->iv[i].u64_hi ||
            a->iv[i].s64_lo < b->iv[i].s64_lo || a->iv[i].s64_hi > b->iv[i].s64_hi ||
            a->iv[i].u32_lo < b->iv[i].u32_lo || a->iv[i].u32_hi > b->iv[i].u32_hi ||
            a->iv[i].s32_lo < b->iv[i].s32_lo || a->iv[i].s32_hi > b->iv[i].s32_hi) return false;
        for (int j = 0; j < a->n; j++) if (a->z[i][j] > b->z[i][j]) return false;
    }
    return true;
}

static void rq4_refine(Rq4State *s, Rq4CC cc) {
    if (s->bot || cc == C_NONE) return;
    Rq4Flag f = (cc == C_B || cc == C_AE) ? s->cf : (cc == C_BE || cc == C_A) ? (s->cf_same ? s->cf : (Rq4Flag){0}) : s->sz;
    if (!f.valid || ((cc == C_LT || cc == C_LE || cc == C_GT || cc == C_GE) && !f.signed_ok)) return;
    int x = f.lhs, y = f.rhs; Rq4Iv rv = f.is_imm ? riv_k((uint64_t)f.imm) : s->iv[y];
    bool ug = (f.w == 64) || (f.w == 32 && s->iv[x].u64_hi <= UINT32_MAX && rv.u64_hi <= UINT32_MAX);
    bool sg = (f.w == 64) || (f.w == 32 && s->iv[x].s64_lo >= INT32_MIN && s->iv[x].s64_hi <= INT32_MAX && rv.s64_lo >= INT32_MIN && rv.s64_hi <= INT32_MAX);
    if (ug) {
        if (cc == C_B)  { if (rv.u64_hi == 0 || s->iv[x].u64_lo == UINT64_MAX) { s->bot = true; return; } s->iv[x].u64_hi = rumin(s->iv[x].u64_hi, rv.u64_hi - 1); if (!f.is_imm) s->iv[y].u64_lo = rumax(s->iv[y].u64_lo, s->iv[x].u64_lo + 1); }
        if (cc == C_BE) { s->iv[x].u64_hi = rumin(s->iv[x].u64_hi, rv.u64_hi); if (!f.is_imm) s->iv[y].u64_lo = rumax(s->iv[y].u64_lo, s->iv[x].u64_lo); }
        if (cc == C_A)  { if (rv.u64_lo == UINT64_MAX || s->iv[x].u64_hi == 0) { s->bot = true; return; } s->iv[x].u64_lo = rumax(s->iv[x].u64_lo, rv.u64_lo + 1); if (!f.is_imm) s->iv[y].u64_hi = rumin(s->iv[y].u64_hi, s->iv[x].u64_hi - 1); }
        if (cc == C_AE) { s->iv[x].u64_lo = rumax(s->iv[x].u64_lo, rv.u64_lo); if (!f.is_imm) s->iv[y].u64_hi = rumin(s->iv[y].u64_hi, s->iv[x].u64_hi); }
        if (cc == C_EQ) { s->iv[x].u64_lo = rumax(s->iv[x].u64_lo, rv.u64_lo); s->iv[x].u64_hi = rumin(s->iv[x].u64_hi, rv.u64_hi); }
        if (cc == C_NE && rv.u64_lo == rv.u64_hi) {
            if (s->iv[x].u64_lo == rv.u64_lo) { if (s->iv[x].u64_lo == UINT64_MAX) { s->bot = true; return; } s->iv[x].u64_lo++; }
            if (s->iv[x].u64_hi == rv.u64_lo) { if (s->iv[x].u64_hi == 0) { s->bot = true; return; } s->iv[x].u64_hi--; }
        }
    }
    if (sg) {
        if (cc == C_LT) { if (rv.s64_hi == INT64_MIN || s->iv[x].s64_lo == INT64_MAX) { s->bot = true; return; } s->iv[x].s64_hi = rmin(s->iv[x].s64_hi, rv.s64_hi - 1); if (!f.is_imm) s->iv[y].s64_lo = rmax(s->iv[y].s64_lo, s->iv[x].s64_lo + 1); }
        if (cc == C_LE) { s->iv[x].s64_hi = rmin(s->iv[x].s64_hi, rv.s64_hi); if (!f.is_imm) s->iv[y].s64_lo = rmax(s->iv[y].s64_lo, s->iv[x].s64_lo); }
        if (cc == C_GT) { if (rv.s64_lo == INT64_MAX || s->iv[x].s64_hi == INT64_MIN) { s->bot = true; return; } s->iv[x].s64_lo = rmax(s->iv[x].s64_lo, rv.s64_lo + 1); if (!f.is_imm) s->iv[y].s64_hi = rmin(s->iv[y].s64_hi, s->iv[x].s64_hi - 1); }
        if (cc == C_GE) { s->iv[x].s64_lo = rmax(s->iv[x].s64_lo, rv.s64_lo); if (!f.is_imm) s->iv[y].s64_hi = rmin(s->iv[y].s64_hi, s->iv[x].s64_hi); }
        if (cc == C_EQ) { s->iv[x].s64_lo = rmax(s->iv[x].s64_lo, rv.s64_lo); s->iv[x].s64_hi = rmin(s->iv[x].s64_hi, rv.s64_hi); }
    }
    if (!riv_red(&s->iv[x]) || (!f.is_imm && !riv_red(&s->iv[y]))) { s->bot = true; return; }
    if (!f.is_imm) {
        bool uok = ug && s->iv[x].s64_lo >= 0 && s->iv[y].s64_lo >= 0;
        if ((sg && cc == C_LT) || (uok && cc == C_B))  z_add(s, y, x, -1);
        if ((sg && cc == C_LE) || (uok && cc == C_BE)) z_add(s, y, x,  0);
        if ((sg && cc == C_GT) || (uok && cc == C_A))  z_add(s, x, y, -1);
        if ((sg && cc == C_GE) || (uok && cc == C_AE)) z_add(s, x, y,  0);
        if ((sg || uok) && cc == C_EQ) { z_add(s, y, x, 0); z_add(s, x, y, 0); }
    }
    rq4_reduce(s);
}

static bool rq4_chk(const Rq4State *s, const Rq4Func *fn, int base, int idx, int64_t sc, int64_t disp, int64_t wc, int wv) {
    if (s->bot) return true;
    uint8_t rid = s->reg[base];
    if (rid == R_SCALAR || rid == R_TOP || rid >= fn->n_regs) return false;
    const Rq4Reg *R = &fn->regs[rid];
    if (R->cap < 0) return false; /* C3 requires fixed ceiling capacity (A1-default) */
    if (idx >= 0 && sc < 0) return false;
    __int128 ilo = (idx >= 0) ? (__int128)sc * s->iv[idx].s64_lo : 0, ihi = (idx >= 0) ? (__int128)sc * s->iv[idx].s64_hi : 0;
    if (rid == R_STACK) {
        if (wv >= 0) {
            if (s->iv[wv].s64_lo < 0) return false;
            if (s->iv[wv].s64_hi == 0) return true;
            return (__int128)s->iv[base].s64_lo + ilo + disp >= -4096 && (__int128)s->iv[base].s64_hi + ihi + disp + (__int128)wc * s->iv[wv].s64_hi <= 0;
        }
        return (__int128)s->iv[base].s64_lo + ilo + disp >= -4096 && (__int128)s->iv[base].s64_hi + ihi + disp + wc <= 0;
    }
    if (idx >= 0 && s->iv[idx].s64_lo < 0) return false;
    if (wv >= 0) {
        if (s->iv[base].s64_lo < 0 || s->iv[wv].s64_lo < 0) return false;
        if (s->iv[wv].s64_hi == 0) return true;
        return (__int128)s->iv[base].s64_lo + disp >= 0 && (__int128)s->iv[base].s64_hi + disp + (__int128)wc * s->iv[wv].s64_hi <= R->cap;
    }
    return s->iv[base].s64_lo >= 0 && (__int128)s->iv[base].s64_lo + ilo + disp >= 0 && (__int128)s->iv[base].s64_hi + ihi + disp + wc <= R->cap;
}

/* Syntactic Convention Checker (C1'/C2/C3/C4): zero-cost AST audit before abstract fixpoint */
static int rq4_check_conventions(const Rq4Func *fn) {
    int fails = 0;
    for (int r = 2; r < fn->n_regs; r++) if (fn->regs[r].cap < 0) fails++; /* C3: fixed static ceiling */
    for (int b = 0; b < fn->n_bb; b++) {
        bool inc_since_cmp = false;
        for (int k = 0; k < fn->bb[b].n_insns; k++) {
            const Rq4Insn *in = &fn->bb[b].in[k];
            if ((in->op == Q_CMP || in->op == Q_CMPI) && in->w < 32) fails++; /* C4: no 8/16-bit flag ops */
            if (in->op == Q_CMP || in->op == Q_CMPI) inc_since_cmp = false;
            if (in->op == Q_INC || in->op == Q_DEC) inc_since_cmp = true;
            if (in->op == Q_CMOV && (in->cc == C_BE || in->cc == C_A) && inc_since_cmp) fails++;
        }
        if ((fn->bb[b].cc == C_BE || fn->bb[b].cc == C_A) && inc_since_cmp) fails++; /* C4: no inc/dec before jbe/ja */
    }
    return fails;
}

static void rq4_step(Rq4State *s, const Rq4Func *fn, const Rq4Insn *in, bool audit, int *fails, bool *wrapv) {
    if (s->bot) return;
    int d = in->dst, src = in->src;
    switch (in->op) {
    case Q_NOP: break;
    case Q_SET_PTR: rq4_set_range(s, d, in->imm, in->imm); s->reg[d] = (uint8_t)in->rid; rf_inval(s, d); break;
    case Q_MOVI:
        if (in->w >= 32) rq4_set_range(s, d, in->w == 32 ? (int64_t)(uint32_t)in->imm : in->imm, in->w == 32 ? (int64_t)(uint32_t)in->imm : in->imm);
        else { s->reg[d] = (s->reg[d] == R_SCALAR) ? R_SCALAR : R_TOP; s->iv[d] = riv_top(); z_forget(s, d); }
        rf_inval(s, d); break;
    case Q_MOV:
        if (in->w == 64 && d != src) { s->reg[d] = s->reg[src]; s->iv[d] = s->iv[src]; z_forget(s, d); z_add(s, d, src, 0); z_add(s, src, d, 0); }
        else if (in->w == 32) {
            bool u32 = s->iv[src].u64_hi <= UINT32_MAX; Rq4Iv sv = s->iv[src];
            s->reg[d] = R_SCALAR; s->iv[d] = riv_top(); s->iv[d].u64_lo = s->iv[d].u32_lo = sv.u32_lo; s->iv[d].u64_hi = s->iv[d].u32_hi = sv.u32_hi;
            s->iv[d].s32_lo = sv.s32_lo; s->iv[d].s32_hi = sv.s32_hi; riv_red(&s->iv[d]);
            if (d != src) { z_forget(s, d); if (u32) { z_add(s, d, src, 0); z_add(s, src, d, 0); } } else if (!u32) z_forget(s, d);
        } else if (in->w < 32) { s->reg[d] = (s->reg[d] == R_SCALAR) ? R_SCALAR : R_TOP; s->iv[d] = riv_top(); z_forget(s, d); }
        rf_inval(s, d); break;
    case Q_ADDI: case Q_SUBI: case Q_INC: case Q_DEC: {
        __int128 k = in->op == Q_INC ? 1 : in->op == Q_DEC ? -1 : in->op == Q_SUBI ? -(__int128)in->imm : (__int128)in->imm;
        Rq4Iv ov = s->iv[d]; bool nw, nws;
        if (in->w == 64) {
            __int128 sl = (__int128)ov.s64_lo + k, sh = (__int128)ov.s64_hi + k;
            nw = nws = (sl >= INT64_MIN && sh <= INT64_MAX);
            s->iv[d] = riv_top(); if (nw) { s->iv[d].s64_lo = (int64_t)sl; s->iv[d].s64_hi = (int64_t)sh; } riv_red(&s->iv[d]);
        } else {
            __int128 ul = (__int128)ov.u32_lo + k, uh = (__int128)ov.u32_hi + k, sl32 = (__int128)ov.s32_lo + k, sh32 = (__int128)ov.s32_hi + k;
            nw = (ul >= 0 && uh <= UINT32_MAX); nws = (sl32 >= INT32_MIN && sh32 <= INT32_MAX);
            s->iv[d] = riv_top(); s->iv[d].u64_lo = nw ? (uint64_t)ul : 0; s->iv[d].u64_hi = nw ? (uint64_t)uh : UINT32_MAX;
            if (nws) { s->iv[d].s32_lo = (int32_t)sl32; s->iv[d].s32_hi = (int32_t)sh32; } riv_red(&s->iv[d]);
        }
        if (!nw && wrapv) wrapv[d] = true;
        if (in->w != 64) s->reg[d] = (s->reg[d] == R_SCALAR) ? R_SCALAR : R_TOP;
        else if (!nw && s->reg[d] != R_SCALAR) s->reg[d] = R_TOP;
        if (nw && (in->w == 64 || ov.u64_hi <= UINT32_MAX)) {
            for (int j = 0; j < s->n; j++) if (j != d) {
                if (s->z[d][j] < Z_INF) s->z[d][j] = zclamp(s->z[d][j] - k);
                if (s->z[j][d] < Z_INF) s->z[j][d] = zclamp(s->z[j][d] + k);
            }
        } else z_forget(s, d);
        s->sz = (Rq4Flag){true, true, nws, in->w, d, -1, 0}; s->cf_same = false;
        if (in->op != Q_INC && in->op != Q_DEC) s->cf.valid = false;
        else if (s->cf.valid && (s->cf.lhs == d || (!s->cf.is_imm && s->cf.rhs == d))) s->cf.valid = false;
        break;
    }
    case Q_ADD: case Q_SUB: {
        bool sub = (in->op == Q_SUB), nw = false; Rq4Iv a = s->iv[d], b = s->iv[src];
        if (in->w == 64) {
            __int128 sl = sub ? ((__int128)a.s64_lo - b.s64_hi) : ((__int128)a.s64_lo + b.s64_lo);
            __int128 sh = sub ? ((__int128)a.s64_hi - b.s64_lo) : ((__int128)a.s64_hi + b.s64_hi);
            if (sub && s->z[src][d] < Z_INF && s->z[src][d] < sh) sh = s->z[src][d];
            if (sub && s->z[d][src] < Z_INF && -s->z[d][src] > sl) sl = -s->z[d][src];
            nw = (sl >= INT64_MIN && sh <= INT64_MAX);
            __int128 old_r[RQ4_MAX_V], old_c[RQ4_MAX_V];
            if (nw && !sub && d != src) for (int j = 0; j < s->n; j++) { old_r[j] = s->z[j][d]; old_c[j] = s->z[d][j]; }
            s->reg[d] = (s->reg[d] != R_SCALAR && s->reg[src] == R_SCALAR && nw) ? s->reg[d] : (s->reg[d] == R_SCALAR && s->reg[src] == R_SCALAR) ? R_SCALAR : R_TOP;
            s->iv[d] = riv_top(); if (nw) { s->iv[d].s64_lo = (int64_t)sl; s->iv[d].s64_hi = (int64_t)sh; } riv_red(&s->iv[d]);
            z_forget(s, d);
            if (nw && !sub && d != src) for (int j = 0; j < s->n; j++) if (j != d) {
                if (old_c[j] < Z_INF) z_add(s, d, j, old_c[j] - b.s64_lo);
                if (old_r[j] < Z_INF) z_add(s, j, d, old_r[j] + b.s64_hi);
            }
        } else {
            __int128 ul = sub ? ((__int128)a.u32_lo - b.u32_hi) : ((__int128)a.u32_lo + b.u32_lo);
            __int128 uh = sub ? ((__int128)a.u32_hi - b.u32_lo) : ((__int128)a.u32_hi + b.u32_hi);
            nw = (ul >= 0 && uh <= UINT32_MAX); s->reg[d] = R_SCALAR; s->iv[d] = riv_top();
            s->iv[d].u64_lo = nw ? (uint64_t)ul : 0; s->iv[d].u64_hi = nw ? (uint64_t)uh : UINT32_MAX;
            riv_red(&s->iv[d]); z_forget(s, d);
        }
        if (!nw && wrapv) wrapv[d] = true;
        s->sz.valid = s->cf.valid = s->cf_same = false; break;
    }
    case Q_IMUL: {
        Rq4Iv a = s->iv[d], b = s->iv[src];
        __int128 p[4] = {(__int128)a.s64_lo*b.s64_lo, (__int128)a.s64_lo*b.s64_hi, (__int128)a.s64_hi*b.s64_lo, (__int128)a.s64_hi*b.s64_hi}, lo = p[0], hi = p[0];
        for (int k = 1; k < 4; k++) { if (p[k] < lo) lo = p[k]; if (p[k] > hi) hi = p[k]; }
        bool nw = (in->w == 64) ? (lo >= INT64_MIN && hi <= INT64_MAX) : ((unsigned __int128)a.u32_hi * b.u32_hi <= UINT32_MAX);
        s->reg[d] = R_SCALAR; s->iv[d] = riv_top();
        if (nw) { if (in->w == 64) { s->iv[d].s64_lo = (int64_t)lo; s->iv[d].s64_hi = (int64_t)hi; } else { s->iv[d].u64_lo = (uint64_t)((unsigned __int128)a.u32_lo*b.u32_lo); s->iv[d].u64_hi = (uint64_t)((unsigned __int128)a.u32_hi*b.u32_hi); } }
        else if (in->w == 32) { s->iv[d].u64_lo = 0; s->iv[d].u64_hi = UINT32_MAX; }
        riv_red(&s->iv[d]); z_forget(s, d); s->sz.valid = s->cf.valid = s->cf_same = false; break;
    }
    case Q_SHL: case Q_SHR: case Q_ANDI: {
        Rq4Iv a = s->iv[d]; s->reg[d] = R_SCALAR; s->iv[d] = riv_top();
        if (in->op == Q_SHR) { int sh = (int)(in->imm & (in->w == 32 ? 31 : 63)); s->iv[d].u64_lo = (in->w == 32 ? a.u32_lo : a.u64_lo) >> sh; s->iv[d].u64_hi = (in->w == 32 ? a.u32_hi : a.u64_hi) >> sh; }
        else if (in->op == Q_SHL) { int sh = (int)(in->imm & (in->w == 32 ? 31 : 63)); int64_t f = sh < 62 ? (1LL << sh) : 0; if (f > 0 && in->w == 64 && (__int128)a.s64_lo*f >= INT64_MIN && (__int128)a.s64_hi*f <= INT64_MAX) { s->iv[d].s64_lo = a.s64_lo*f; s->iv[d].s64_hi = a.s64_hi*f; } else if (in->w == 32) { s->iv[d].u64_lo = 0; s->iv[d].u64_hi = UINT32_MAX; } }
        else if (in->w == 32) { uint32_t mk32 = (uint32_t)in->imm, inv32 = ~mk32; if (mk32 == 0) s->iv[d] = riv_k(0); else if (inv32 > 0 && (inv32 & (inv32+1u)) == 0) { s->iv[d].u64_lo = (uint64_t)(a.u32_lo & mk32); s->iv[d].u64_hi = (uint64_t)(a.u32_hi & mk32); } else { s->iv[d].u64_lo = 0; s->iv[d].u64_hi = UINT32_MAX; } }
        else { uint64_t mk = (uint64_t)in->imm, inv = ~mk; if (mk == 0) s->iv[d] = riv_k(0); else if (inv > 0 && inv <= (uint64_t)INT64_MAX && (inv & (inv+1)) == 0 && a.s64_lo >= 0) { s->iv[d].u64_lo = a.u64_lo & mk; s->iv[d].u64_hi = a.u64_hi & mk; } }
        riv_red(&s->iv[d]); z_forget(s, d); s->sz.valid = s->cf.valid = s->cf_same = false; break;
    }
    case Q_LEA: {
        Rq4Iv bv = src >= 0 ? s->iv[src] : riv_k(0), ivv = in->idx >= 0 ? s->iv[in->idx] : riv_k(0);
        __int128 sl = (__int128)bv.s64_lo + (__int128)in->scale * ivv.s64_lo + in->imm, sh = (__int128)bv.s64_hi + (__int128)in->scale * ivv.s64_hi + in->imm;
        bool nw = (in->w == 64) ? (sl >= INT64_MIN && sh <= INT64_MAX) : (sl >= 0 && sh <= UINT32_MAX);
        uint8_t nr = (src >= 0 && s->reg[src] != R_SCALAR && (in->idx < 0 || s->reg[in->idx] == R_SCALAR) && nw && in->w == 64) ? s->reg[src] : R_SCALAR;
        s->reg[d] = nr; s->iv[d] = riv_top(); if (nw) { s->iv[d].s64_lo = (int64_t)sl; s->iv[d].s64_hi = (int64_t)sh; } riv_red(&s->iv[d]);
        z_forget(s, d); if (nw && in->w == 64 && src >= 0 && in->idx < 0 && src != d) { z_add(s, src, d, in->imm); z_add(s, d, src, -(__int128)in->imm); }
        rf_inval(s, d); break;
    }
    case Q_CMP: case Q_CMPI: s->sz = s->cf = (Rq4Flag){true, in->op == Q_CMPI, true, in->w, d, src, in->imm}; s->cf_same = true; break;
    case Q_CMOV: {
        Rq4State t = *s, f = *s; rq4_refine(&t, in->cc); rq4_refine(&f, rcc_neg(in->cc));
        if (!t.bot) { Rq4Insn mv = {.op=Q_MOV, .w=in->w, .dst=d, .src=src}; rq4_step(&t, fn, &mv, false, NULL, NULL); }
        if (!f.bot && in->w == 32) { Rq4Insn mv = {.op=Q_MOV, .w=32, .dst=d, .src=d}; rq4_step(&f, fn, &mv, false, NULL, NULL); }
        *s = rq4_join(&t, &f); break;
    }
    case Q_LOAD:
        if (audit && !rq4_chk(s, fn, src, in->idx, in->scale, in->imm, in->w, -1)) (*fails)++;
        s->reg[d] = R_SCALAR; s->iv[d] = riv_top(); if (in->w <= 4) { s->iv[d].u64_lo = 0; s->iv[d].u64_hi = in->w == 1 ? 0xFFu : in->w == 2 ? 0xFFFFu : 0xFFFFFFFFu; }
        riv_red(&s->iv[d]); z_forget(s, d); rf_inval(s, d); break;
    case Q_STORE: if (audit && !rq4_chk(s, fn, d, in->idx, in->scale, in->imm, in->w, -1)) (*fails)++; break;
    case Q_REP_MOVS:
        if (audit && (!rq4_chk(s, fn, d, -1, 1, 0, in->w, in->idx) || !rq4_chk(s, fn, src, -1, 1, 0, in->w, in->idx))) (*fails)++;
        s->reg[d] = R_TOP; s->iv[d] = riv_top(); z_forget(s, d);
        s->reg[src] = R_TOP; s->iv[src] = riv_top(); z_forget(s, src);
        rq4_set_range(s, in->idx, 0, 0); rf_inval(s, d); rf_inval(s, src); rf_inval(s, in->idx); break;
    case Q_SYSCALL: {
        if (audit && (in->sys == QS_READ || in->sys == QS_GETDENTS64 || in->sys == QS_WRITE) && !rq4_chk(s, fn, src, -1, 1, 0, 1, in->idx)) (*fails)++;
        if (audit && in->sys == QS_EPOLL_PWAIT && !rq4_chk(s, fn, src, -1, 1, 0, 12, in->idx)) (*fails)++;
        int64_t hi = (in->idx >= 0) ? s->iv[in->idx].s64_hi : in->imm;
        rq4_set_range(s, d, -4095, rmax(-1, hi));
        if (in->idx >= 0 && s->iv[in->idx].s64_lo >= 0) z_add(s, in->idx, d, 0);
        s->sz.valid = s->cf.valid = s->cf_same = false; break;
    }
    }
    rq4_reduce(s);
}

static void rq4_havoc(Rq4State *cur, const Rq4Func *fn, const Rq4State *inv, const bool ln[RQ4_MAX_BB][RQ4_MAX_BB], int b) {
    int n0 = fn->n_cells; bool iw[RQ4_MAX_V] = {0};
    for (int u = 0; u < fn->n_bb; u++) if (ln[b][u]) for (int k = 0; k < fn->bb[u].n_insns; k++) {
        const Rq4Insn *in = &fn->bb[u].in[k];
        if (in->op == Q_REP_MOVS) { iw[in->dst] = iw[in->src] = iw[in->idx] = true; }
        else if (in->op != Q_STORE && in->op != Q_CMP && in->op != Q_CMPI && in->op != Q_NOP) iw[in->dst] = true;
    }
    for (int w = 0; w < n0; w++) if (iw[w]) { z_forget(cur, w); cur->reg[w] = inv[b].reg[w]; cur->iv[w] = inv[b].iv[w]; }
    for (int i = 0; i < n0; i++) for (int j = 0; j < n0; j++) if (inv[b].z[i][j] < cur->z[i][j]) cur->z[i][j] = inv[b].z[i][j];
    cur->sz.valid = cur->cf.valid = cur->cf_same = false; rq4_reduce(cur);
}

static bool rq4_loop_term(const Rq4Func *fn, const Rq4State *inv, const bool ln[RQ4_MAX_BB][RQ4_MAX_BB], const bool dn[RQ4_MAX_BB], int h, bool cut[RQ4_MAX_BB][RQ4_MAX_BB]) {
    bool wr[RQ4_MAX_V] = {0}; int bu[RQ4_MAX_BB], bd[RQ4_MAX_BB], nb = 0, n0 = fn->n_cells, g = n0;
    for (int b = 0; b < fn->n_bb; b++) if (ln[h][b]) {
        for (int k = 0; k < fn->bb[b].n_insns; k++) {
            const Rq4Insn *in = &fn->bb[b].in[k];
            if (in->op == Q_REP_MOVS) { wr[in->dst] = wr[in->src] = wr[in->idx] = true; }
            else if (in->op != Q_STORE && in->op != Q_CMP && in->op != Q_CMPI && in->op != Q_NOP) wr[in->dst] = true;
        }
        if (fn->bb[b].st == h && !fn->bb[b].t_env && !cut[b][h]) { bu[nb] = b; bd[nb++] = 1; }
        if (fn->bb[b].sf == h && !fn->bb[b].f_env && !cut[b][h]) { bu[nb] = b; bd[nb++] = 0; }
    }
    if (nb == 0) return true;
    if (n0 + 1 > RQ4_MAX_V) return false;
    bool cov[RQ4_MAX_BB] = {0}; int rem = nb; static Rq4State gs[RQ4_MAX_BB];
    for (int lvl = 0; lvl < n0 && rem > 0; lvl++) {
        bool peeled = false;
        for (int v = 0; v < n0 && !peeled; v++) if (wr[v] && !inv[h].bot) {
            for (int b = 0; b < fn->n_bb; b++) gs[b].bot = true;
            gs[h] = inv[h]; gs[h].n = n0 + 1; gs[h].reg[g] = gs[h].reg[v]; gs[h].iv[g] = gs[h].iv[v];
            z_forget(&gs[h], g); z_add(&gs[h], g, v, 0); z_add(&gs[h], v, g, 0); rq4_reduce(&gs[h]);
            bool wv[RQ4_MAX_V] = {0};
            for (int it = 0; it < fn->n_bb; it++) for (int b = 0; b < fn->n_bb; b++) if (ln[h][b] && !gs[b].bot) {
                Rq4State cur = gs[b]; bool hitB = false;
                if (b != h && dn[b]) rq4_havoc(&cur, fn, inv, ln, b);
                for (int k = 0; k < fn->bb[b].n_insns; k++) { if (fn->bb[b].in[k].is_blocking) { hitB = true; break; } rq4_step(&cur, fn, &fn->bb[b].in[k], false, NULL, wv); }
                if (hitB || cur.bot) continue;
                int sc[2] = {fn->bb[b].st, fn->bb[b].sf}; Rq4CC cc[2] = {fn->bb[b].cc, fn->bb[b].cc ? rcc_neg(fn->bb[b].cc) : C_NONE}; bool ec[2] = {fn->bb[b].t_env, fn->bb[b].f_env};
                for (int e = 0; e < 2; e++) if (sc[e] >= 0 && ln[h][sc[e]] && sc[e] != h && !ec[e] && !cut[b][sc[e]]) {
                    Rq4State es = cur; if (cc[e] != C_NONE) rq4_refine(&es, cc[e]); gs[sc[e]] = rq4_join(&gs[sc[e]], &es); rq4_reduce(&gs[sc[e]]);
                }
            }
            if (wv[v]) continue;
            for (int dir = 0; dir < 2 && !peeled; dir++) {
                bool ok = true, any = false, se[RQ4_MAX_BB] = {0};
                for (int e = 0; e < nb; e++) if (!cov[e]) {
                    int u = bu[e]; if (gs[u].bot) { se[e] = any = true; continue; }
                    Rq4State cur = gs[u]; bool hitB = false;
                    if (u != h && dn[u]) rq4_havoc(&cur, fn, inv, ln, u);
                    for (int k = 0; k < fn->bb[u].n_insns; k++) { if (fn->bb[u].in[k].is_blocking) { hitB = true; break; } rq4_step(&cur, fn, &fn->bb[u].in[k], false, NULL, wv); }
                    if (hitB) { se[e] = any = true; continue; }
                    if (fn->bb[u].cc != C_NONE) rq4_refine(&cur, bd[e] ? fn->bb[u].cc : rcc_neg(fn->bb[u].cc));
                    if (cur.bot) { se[e] = any = true; continue; }
                    if (wv[v]) { ok = false; break; }
                    __int128 db = (dir == 0) ? cur.z[v][g] : cur.z[g][v];
                    bool bnd = (dir == 0) ? (inv[h].iv[v].s64_hi < INT64_MAX) : (inv[h].iv[v].s64_lo > INT64_MIN);
                    if (!bnd) for (int U = 0; U < n0; U++) if (!wr[U] && ((dir == 0 && inv[h].z[U][v] < Z_INF) || (dir == 1 && inv[h].z[v][U] < Z_INF))) bnd = true;
                    if (!bnd || db > 0) { ok = false; break; }
                    if (db <= -1) se[e] = any = true;
                }
                if (ok && any) { for (int e = 0; e < nb; e++) if (se[e] && !cov[e]) { cov[e] = true; rem--; } peeled = true; }
            }
        }
        if (!peeled) break;
    }
    return rem == 0;
}

static void rq4_dfs(const Rq4Func *fn, int u, uint8_t col[RQ4_MAX_BB], bool hdr[RQ4_MAX_BB], bool rch[RQ4_MAX_BB]) {
    col[u] = 1; rch[u] = true; int sc[2] = {fn->bb[u].st, fn->bb[u].sf};
    for (int e = 0; e < 2; e++) if (sc[e] >= 0 && sc[e] < fn->n_bb) { if (col[sc[e]] == 1) hdr[sc[e]] = true; else if (!col[sc[e]]) rq4_dfs(fn, sc[e], col, hdr, rch); }
    col[u] = 2;
}

static Rq4State rq4_last_inv[RQ4_MAX_BB];

Rq4Res rq4_verify(const Rq4Func *fn, const Rq4State *init) {
    Rq4Res res = {true, true, true, rq4_check_conventions(fn), 0, 0};
    res.conv_ok = (res.conv_fails == 0);
    static Rq4State unc[RQ4_MAX_BB], cl[RQ4_MAX_BB], nxt[RQ4_MAX_BB];
    uint8_t col[RQ4_MAX_BB] = {0}; bool hdr[RQ4_MAX_BB] = {0}, rch[RQ4_MAX_BB] = {0};
    rq4_dfs(fn, fn->entry, col, hdr, rch);
    for (int i = 0; i < fn->n_bb; i++) unc[i].bot = cl[i].bot = rq4_last_inv[i].bot = true;
    unc[fn->entry] = cl[fn->entry] = *init; rq4_reduce(&cl[fn->entry]);
    bool conv = false;
    for (int it = 0; it < 128; it++) {
        bool ch = false;
        for (int b = 0; b < fn->n_bb; b++) if (!cl[b].bot) {
            Rq4State cur = cl[b];
            for (int k = 0; k < fn->bb[b].n_insns; k++) rq4_step(&cur, fn, &fn->bb[b].in[k], false, NULL, NULL);
            int sc[2] = {fn->bb[b].st, fn->bb[b].sf}; Rq4CC cc[2] = {fn->bb[b].cc, fn->bb[b].cc ? rcc_neg(fn->bb[b].cc) : C_NONE};
            for (int e = 0; e < 2; e++) if (sc[e] >= 0) {
                Rq4State es = cur; if (cc[e] != C_NONE) rq4_refine(&es, cc[e]); if (es.bot) continue;
                Rq4State j = (hdr[sc[e]] || fn->bb[sc[e]].hdr) ? rq4_widen(&unc[sc[e]], &es, fn) : rq4_join(&unc[sc[e]], &es);
                if (!rq4_leq(&j, &unc[sc[e]])) { unc[sc[e]] = cl[sc[e]] = j; rq4_reduce(&cl[sc[e]]); ch = true; }
            }
        }
        if (!ch) { conv = true; break; }
    }
    if (!conv) { res.obl6_ok = res.obl7_ok = false; res.obl6_fails = res.obl7_fails = 1; return res; }
    for (int np = 0; np < 2; np++) {
        for (int i = 0; i < fn->n_bb; i++) nxt[i].bot = true;
        nxt[fn->entry] = *init; rq4_reduce(&nxt[fn->entry]);
        for (int b = 0; b < fn->n_bb; b++) if (!cl[b].bot) {
            Rq4State cur = cl[b];
            for (int k = 0; k < fn->bb[b].n_insns; k++) rq4_step(&cur, fn, &fn->bb[b].in[k], false, NULL, NULL);
            int sc[2] = {fn->bb[b].st, fn->bb[b].sf}; Rq4CC cc[2] = {fn->bb[b].cc, fn->bb[b].cc ? rcc_neg(fn->bb[b].cc) : C_NONE};
            for (int e = 0; e < 2; e++) if (sc[e] >= 0) { Rq4State es = cur; if (cc[e] != C_NONE) rq4_refine(&es, cc[e]); nxt[sc[e]] = rq4_join(&nxt[sc[e]], &es); }
        }
        for (int i = 0; i < fn->n_bb; i++) if (!nxt[i].bot) { rq4_reduce(&nxt[i]); cl[i] = nxt[i]; }
    }
    for (int i = 0; i < fn->n_bb; i++) rq4_last_inv[i] = cl[i];
    for (int b = 0; b < fn->n_bb; b++) if (!cl[b].bot) { Rq4State cur = cl[b]; for (int k = 0; k < fn->bb[b].n_insns; k++) rq4_step(&cur, fn, &fn->bb[b].in[k], true, &res.obl6_fails, NULL); }
    res.obl6_ok = (res.obl6_fails == 0);
    bool adj[RQ4_MAX_BB][RQ4_MAX_BB] = {0}, cut[RQ4_MAX_BB][RQ4_MAX_BB] = {0}, hasB[RQ4_MAX_BB] = {0}, dom[RQ4_MAX_BB][RQ4_MAX_BB];
    for (int b = 0; b < fn->n_bb; b++) if (!cl[b].bot) {
        for (int k = 0; k < fn->bb[b].n_insns; k++) if (fn->bb[b].in[k].is_blocking) hasB[b] = true;
        if (hasB[b]) continue;
        if (fn->bb[b].st >= 0 && !fn->bb[b].t_env && !cl[fn->bb[b].st].bot) adj[b][fn->bb[b].st] = true;
        if (fn->bb[b].sf >= 0 && !fn->bb[b].f_env && !cl[fn->bb[b].sf].bot) adj[b][fn->bb[b].sf] = true;
    }
    for (int b = 0; b < fn->n_bb; b++) for (int d = 0; d < fn->n_bb; d++) dom[b][d] = (b == fn->entry) ? (d == fn->entry) : rch[b];
    for (int it = 0; it < fn->n_bb; it++) for (int b = 0; b < fn->n_bb; b++) if (rch[b] && b != fn->entry) {
        bool nd[RQ4_MAX_BB], ap = false; for (int d = 0; d < fn->n_bb; d++) nd[d] = true;
        for (int p = 0; p < fn->n_bb; p++) if (rch[p] && (fn->bb[p].st == b || fn->bb[p].sf == b)) { ap = true; for (int d = 0; d < fn->n_bb; d++) nd[d] = nd[d] && dom[p][d]; }
        if (ap) { for (int d = 0; d < fn->n_bb; d++) dom[b][d] = nd[d]; dom[b][b] = true; }
    }
    bool ln[RQ4_MAX_BB][RQ4_MAX_BB] = {0}, dn[RQ4_MAX_BB] = {0}; int ls[RQ4_MAX_BB] = {0};
    for (int h = 0; h < fn->n_bb; h++) if (rch[h] && !cl[h].bot && !hasB[h]) {
        bool hb = false; for (int u = 0; u < fn->n_bb; u++) if (adj[u][h] && dom[u][h]) { hb = true; ln[h][u] = ln[h][h] = true; }
        if (!hb) continue;
        for (int it = 0; it < fn->n_bb; it++) for (int u = 0; u < fn->n_bb; u++) if (ln[h][u] && u != h)
            for (int p = 0; p < fn->n_bb; p++) if (adj[p][u] && dom[p][h]) ln[h][p] = true;
        for (int b = 0; b < fn->n_bb; b++) if (ln[h][b]) ls[h]++;
    }
    for (int st = 0; st < fn->n_bb; st++) {
        int best = -1; for (int h = 0; h < fn->n_bb; h++) if (!dn[h] && ls[h] > 0 && (best < 0 || ls[h] < ls[best])) best = h;
        if (best < 0) break;
        dn[best] = true;
        if (!rq4_loop_term(fn, cl, ln, dn, best, cut)) res.obl7_fails++;
        for (int u = 0; u < fn->n_bb; u++) if (adj[u][best] && dom[u][best]) cut[u][best] = true;
    }
    bool r[RQ4_MAX_BB][RQ4_MAX_BB];
    for (int i = 0; i < fn->n_bb; i++) for (int j = 0; j < fn->n_bb; j++) r[i][j] = adj[i][j] && !cut[i][j];
    for (int k = 0; k < fn->n_bb; k++) for (int i = 0; i < fn->n_bb; i++) for (int j = 0; j < fn->n_bb; j++) if (r[i][k] && r[k][j]) r[i][j] = true;
    for (int i = 0; i < fn->n_bb; i++) if (r[i][i]) res.obl7_fails++;
    res.obl7_ok = (res.obl7_fails == 0);
    return res;
}
