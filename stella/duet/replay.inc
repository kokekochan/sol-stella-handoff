/* This file is compiled only after measuring the tables and inferring the maps.
 * Lua generated every expected command trace in a separate reference process. */
#include "observations.h"

enum { ALPHABET = GOOD * 2 };

static unsigned decoded(unsigned version, unsigned packet) {
    return (packet & ~6U) | (decode_state[version][(packet >> 1) & 3] << 1);
}

static void pairs(unsigned m) {
    for (unsigned a = 0; a < GOOD; ++a) {
        for (unsigned b = 0; b < GOOD; ++b) {
            unsigned extra = 0, missing = 0;
            for (unsigned x = 0; x < 2; ++x) {
                for (unsigned y = 0; y < 2; ++y) {
                    const unsigned at = offset[2] + 2 * (2*x+y);
                    const unsigned first = call(m, a, encode_state[a][2], x);
                    verify(decoded(a, first) == expected[at], "wrong initial step");
                    const unsigned stored = (first >> 1) & 3;
                    const unsigned raw = decoded(b, call(m, b, stored, y));
                    const unsigned moved = transfer[a][b][stored];
                    const unsigned fixed = decoded(b, call(m, b, moved, y));
                    verify(fixed == expected[at+1], "recovered handoff failed");
                    verify((raw & 7) == (fixed & 7), "raw return or logical state changed");
                    if (raw != fixed) {
                        verify((raw ^ fixed) == (8 + 16*y), "unexpected raw event");
                        if (raw & 8) ++extra; else ++missing;
                    }
                }
            }
            printf("pair %s %c %c %u %u\n", names[m], labels[a], labels[b], extra, missing);
        }
    }
}

static void replay(void) {
    for (unsigned m = 0; m < MODES; ++m) {
        pairs(m);
        unsigned count = 1;
        for (unsigned n = 1; n <= LIMIT; ++n) {
            count *= ALPHABET;
            uint64_t calls = 0, writes = 0, changes = 0;
            for (unsigned rank = 0; rank < count; ++rank) {
                unsigned symbols[LIMIT] = {0};
                unsigned rest = rank, commands = 0;
                for (unsigned j = n; j > 0; --j) {
                    const unsigned sym = rest % ALPHABET;
                    symbols[j-1] = sym;
                    commands |= (sym & 1U) << (n-j);
                    rest /= ALPHABET;
                }
                const unsigned base = offset[n] + commands*n;
                verify(base+n <= sizeof expected, "missing reference history");
                unsigned prior = 0, stored = 0;
                for (unsigned j = 0; j < n; ++j) {
                    const unsigned version = symbols[j]/2, command = symbols[j]%2;
                    const unsigned incoming = j ? transfer[prior][version][stored]
                                                : encode_state[version][2];
                    const unsigned packet = call(m, version, incoming, command);
                    verify(decoded(version, packet) == expected[base+j],
                           "converted native observation differs from Lua");
                    stored = (packet >> 1) & 3;
                    changes += (j && version != prior);
                    prior = version;
                    writes += (packet >> 3) & 1U;
                    ++calls;
                }
            }
            printf("replay %s %u %u %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                   names[m], n, count, calls, changes, writes);
        }
    }
}
