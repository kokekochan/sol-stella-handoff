"""An observation includes a return, stored state and the ordered channel-0 writes."""

from dataclasses import dataclass
from itertools import product


STATES = range(3)  # 0 = off, 1 = on, 2 = reset in the reference
COMMANDS = range(2)
NAMES = "ABCDEF"
CONTROL = "X"
LABELS = NAMES + CONTROL
FUNCTIONS = tuple(product(STATES, repeat=3))


def check(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Step:
    value: int
    state: int
    writes: tuple

    def __post_init__(self):
        check(self.value in COMMANDS and self.state in STATES, "out-of-domain result")
        check(self.writes in ((), (0,), (1,)), "unexpected write history")

    def pack(self):
        return self.value + 2*self.state + (8 + 16*self.writes[0] if self.writes else 0)

    @classmethod
    def unpack(cls, x):
        out = cls(x & 1, (x >> 1) & 3, ((x >> 4) & 1,) if x & 8 else ())
        check(out.pack() == x, "noncanonical scalar observation")
        return out

    def mapped(self, mapping):
        return Step(self.value, mapping[self.state], self.writes)


def table(packets):
    check(len(packets) == 6, "incomplete step table")
    return {(s, x): Step.unpack(packets[2*s+x]) for s, x in product(STATES, COMMANDS)}


def packets(t):
    return [t[s, x].pack() for s, x in product(STATES, COMMANDS)]


def infer(lua, measured):
    """No layout labels are inputs. Do not assume a permutation during search."""
    rows = []
    for mapping in FUNCTIONS:
        observations = [(step.mapped(mapping), measured[mapping[s], x])
                        for (s, x), step in lua.items()]
        returns = all(a.value == b.value for a, b in observations)
        states = returns and all(a.state == b.state for a, b in observations)
        exact = states and all(a.writes == b.writes for a, b in observations)
        rows.append((mapping, returns, states, exact))
    matches = [list(m) for m, _, _, yes in rows if yes]
    return dict(returns=sum(r[1] for r in rows), next_state=sum(r[2] for r in rows),
                full=len(matches), matches=matches)


def select(counts):
    maps = {}
    for key, row in counts.items():
        found = row["matches"]
        if len(found) == 1 and sorted(found[0]) == list(STATES):
            maps[key] = found[0]
    return maps


def handoff(a, b):
    """Map old stored codes to new stored codes via the shared logical state."""
    check(sorted(a) == sorted(b) == list(STATES), "ambiguous handoff")
    return [b[a.index(s)] for s in STATES]


def pairwise(lua, measured, maps):
    results = []
    for old, new in product(maps, repeat=2):
        convert = handoff(maps[old], maps[new])
        extra = missing = 0
        for x, y in product(COMMANDS, repeat=2):
            first = measured[old][maps[old][2], x]
            ref = lua[2, x]
            check(first == ref.mapped(maps[old]), "first call differs")
            expected = lua[ref.state, y].mapped(maps[new])
            actual = measured[new][convert[first.state], y]
            check(actual == expected, "inferred conversion changed an observation")
            raw = measured[new][first.state, y]
            check((raw.value, raw.state) == (expected.value, expected.state), "unexpected raw result")
            if raw.writes != expected.writes:
                check({raw.writes, expected.writes} == {(), (y,)}, "unexpected event")
                extra += int(bool(raw.writes))
                missing += int(not raw.writes)
        results.append(dict(old=old, new=new, mapping=convert, extra=extra, missing=missing))
    return results
