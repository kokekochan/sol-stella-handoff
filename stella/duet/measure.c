/* Observe the fixed scalar models through Stella's public, typed contract.
 * All inputs are generated at build time. There is no code-loading interface here. */
#include "sealed_runtime.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { const uint8_t *data; size_t length; } Sample;
#include "samples.h"

enum { MODES = 2, GOOD = 6, TOTAL = 7 };
_Static_assert(sizeof samples / sizeof *samples == TOTAL, "wrong sample count");
static const char labels[] = "ABCDEFX";
static const char *names[] = {"prod", "rq4"};
static RtCapDirectory directory[MODES];
static const RtDirEntry *entry[MODES][TOTAL];

static void verify(int condition, const char *error) {
    if (!condition) {
        fprintf(stderr, "Stella: %s\n", error);
        exit(EXIT_FAILURE);
    }
}

static void cleanup(void) {
    for (unsigned m = 0; m < MODES; ++m)
        rt_dir_destroy(&directory[m]);
}

static void admit(void) {
    unsigned failures = 0;
    for (unsigned m = 0; m < MODES; ++m)
        rt_dir_init(&directory[m]);
    verify(atexit(cleanup) == 0, "could not register cleanup");
    for (unsigned m = 0; m < MODES; ++m) {
        for (unsigned i = 0; i < TOTAL; ++i) {
            RtContract ct = {.n_args = 2};
            strcpy(ct.name, i < GOOD ? "mute" : "always_write_control");
            for (int j = 0; j < 2; ++j)
                ct.args[j] = (RtArgSpec) {.kind=RT_ARG_SCALAR, .lo=0, .hi=j+1,
                                          .le_cap_of_arg=-1, .elem_size=1};
            const Sample ex = samples[i];
            const RtVerifierMode mode = m == 0 ? RT_VERIFIER_PROD : RT_VERIFIER_RQ4;
            RtAdmitResult r = rt_admit_bytes(&directory[m], &ct, ex.data, ex.length, mode);
            printf("admit %s %c %d %d %d %d %d %d %016" PRIx64 "\n",
                   names[m], labels[i], r.accepted, r.seals_verified,
                   r.code_bytes, r.n_insns, r.n_blocks, r.version, r.fnv64_digest);
            if (!r.accepted || r.seals_verified != 15) {
                fprintf(stderr, "%s %c: %s\n", names[m], labels[i], r.diag);
                ++failures;
                continue;
            }
            const RtDirEntry *e = rt_dir_lookup_version(&directory[m], ct.name, r.version);
            verify(e && e->active && e->mode == mode && e->digest == r.fnv64_digest &&
                   e->code_len == ex.length && (size_t)r.code_bytes == ex.length &&
                   r.version == (i < GOOD ? (int)i+1 : 1), "unexpected directory entry");
            entry[m][i] = e;
        }
    }
    verify(!failures, "incomplete admission, no calls made");
}

static unsigned call(unsigned m, unsigned i, unsigned state, unsigned command) {
    verify(m < MODES && i < TOTAL && state < 3 && command < 2, "outside scalar domain");
    const uint64_t args[6] = {command, state};
    uint64_t v = UINT64_MAX;
    verify(rt_exec_verified(entry[m][i], args, NULL, &v, NULL), "call refused");
    verify(v < 32 && ((v >> 1) & 3) < 3 && ((v & 8) || !(v & 16)), "invalid event");
    return (unsigned)v;
}

static void observe(void) {
    for (unsigned m = 0; m < MODES; ++m) {
        for (unsigned i = 0; i < TOTAL; ++i) {
            printf("table %s %c", names[m], labels[i]);
            for (unsigned s = 0; s < 3; ++s)
                for (unsigned x = 0; x < 2; ++x)
                    printf(" %u", call(m, i, s, x));
            putchar('\n');
        }
    }
}

#ifdef REPLAY
#include "replay.inc"
#endif

int main(void) {
    admit();
    observe();
#ifdef REPLAY
    replay();
#endif
    return 0;
}
