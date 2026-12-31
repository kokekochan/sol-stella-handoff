/* sealed_runtime.h — Zero-Trust Seal-Before-Verify x86-64 Native Execution Runtime
 * Lifecycle:
 *   untrusted bytes -> memfd_create(MFD_ALLOW_SEALING) -> write -> F_ADD_SEALS(0xf) ->
 *   mmap(PROT_READ) -> byte-decode + CFI bitmap + arf_verify_{prod|rq4}_hardened ->
 *   [if PROVED] mmap(PROT_READ|PROT_EXEC) -> immutable versioned CapDirectory ->
 *   guard-paged capability-confined native execution.
 */
#ifndef ARF_SEALED_RUNTIME_H
#define ARF_SEALED_RUNTIME_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "x86_byte_decoder.h"

#define RT_MAX_DIR_ENTRIES 128
#define RT_MAX_CAPS        6

typedef enum {
    RT_VERIFIER_PROD = 0,
    RT_VERIFIER_RQ4  = 1
} RtVerifierMode;

typedef enum {
    RT_ARG_UNUSED = 0,
    RT_ARG_SCALAR,
    RT_ARG_BUF_RO,
    RT_ARG_BUF_RW
} RtArgKind;

typedef struct {
    RtArgKind kind;
    int64_t   cap_bytes;  /* >0 for BUF_RO / BUF_RW */
    int64_t   lo, hi;     /* valid scalar range for RT_ARG_SCALAR */
    int       le_cap_of_arg; /* optional: -1 or arg index j whose cap_bytes bounds this scalar */
    int64_t   elem_size;  /* optional divisor for le_cap_of_arg (default 1) */
} RtArgSpec;

typedef struct {
    char      name[48];
    int       n_args;
    RtArgSpec args[RT_MAX_CAPS]; /* System V AMD64 order: rdi, rsi, rdx, rcx, r8, r9 */
    int64_t   thresholds[16];
    int       n_thresholds;
} RtContract;

typedef struct {
    bool     accepted;
    DecError decode_err;
    bool     obl6_ok;
    bool     obl7_ok;
    bool     ro_cap_ok;
    bool     abi_stack_ok;
    bool     rq4_conv_ok;
    int      obl6_fails;
    int      obl7_fails;
    int      ro_cap_fails;
    int      abi_stack_fails;
    int      rq4_conv_fails;
    int      seals_verified; /* expected 0xf */
    double   seal_ms;
    double   decode_ms;
    double   verify_ms;
    double   total_admit_ms;
    int      code_bytes;
    int      n_insns;
    int      n_blocks;
    uint64_t fnv64_digest;
    int      dir_slot;
    int      version;
    char     diag[256];
} RtAdmitResult;

typedef struct {
    bool     active;
    char     name[48];
    int      version;
    uint64_t digest;
    int      memfd;
    void    *rx_addr;
    size_t   map_len;
    size_t   code_len;
    RtContract contract;
    RtVerifierMode mode;
} RtDirEntry;

typedef struct {
    int        n_entries;
    RtDirEntry entries[RT_MAX_DIR_ENTRIES];
} RtCapDirectory;

/* Guard-paged capability buffer: [PROT_NONE guard][RW payload][PROT_NONE guard] */
typedef struct {
    void  *alloc_base;
    size_t alloc_len;
    void  *data;
    size_t cap_bytes;
    bool   readonly;
} RtGuardBuf;

void rt_dir_init(RtCapDirectory *dir);
void rt_dir_destroy(RtCapDirectory *dir);
RtAdmitResult rt_admit_bytes(RtCapDirectory *dir, const RtContract *contract,
                             const uint8_t *raw_bytes, size_t len, RtVerifierMode mode);
const RtDirEntry *rt_dir_lookup_latest(const RtCapDirectory *dir, const char *name);
const RtDirEntry *rt_dir_lookup_version(const RtCapDirectory *dir, const char *name, int version);

/* Guard-paged buffer helpers */
bool rt_guard_buf_alloc(RtGuardBuf *gb, size_t cap_bytes);
void rt_guard_buf_set_ro(RtGuardBuf *gb, bool ro);
void rt_guard_buf_free(RtGuardBuf *gb);

/* Typed execution trampoline (validates runtime args against sealed contract before calling RX entry) */
bool rt_exec_verified(const RtDirEntry *entry, const uint64_t args[6],
                      const RtGuardBuf *bufs[6], uint64_t *ret_out, double *exec_ns_out);

#endif
