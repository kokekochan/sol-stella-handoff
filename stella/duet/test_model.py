"""Check the inference independently of native code generation."""

from itertools import permutations, product
import json
from pathlib import Path
import unittest

from model import (COMMANDS, LABELS, NAMES, STATES, Step, handoff, infer,
                   packets, pairwise, select, table)


HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE / "results/observations.json").read_text())
LUA = table(DATA["lua_table"])
MEASURED = {k: table(row["table"]) for k, row in DATA["artifacts"].items()}


class Observations(unittest.TestCase):
    def test_wire(self):
        valid = set()
        for v, s, w in product(COMMANDS, STATES, ((), (0,), (1,))):
            obj = Step(v, s, w)
            self.assertEqual(Step.unpack(obj.pack()), obj)
            valid.add(obj.pack())
        self.assertEqual(len(valid), 18)
        for n in set(range(-1, 65)) - valid:
            with self.assertRaises(ValueError):
                Step.unpack(n)
        with self.assertRaises(ValueError):
            table([8]*5)

    def test_source(self):
        for s, x in product(STATES, COMMANDS):
            self.assertEqual(LUA[s, x], Step(x, x, () if s == x else (x,)))

    def test_receipts(self):
        self.assertEqual(len(set(row["sha256"] for row in DATA["artifacts"].values())), 7)
        for k in LABELS:
            row = DATA["artifacts"][k]
            self.assertEqual(packets(MEASURED[k]), row["table"])
            self.assertEqual(set(row["receipts"]), {"prod", "rq4"})
            self.assertEqual(row["receipts"]["prod"], row["receipts"]["rq4"])
            self.assertTrue(row["receipts"]["prod"]["accepted"])
            self.assertEqual(row["receipts"]["prod"]["seals"], 15)

    def test_recover(self):
        decisions = {k: infer(LUA, t) for k, t in MEASURED.items()}
        self.assertEqual(select(decisions), DATA["selected"])
        for k, r in decisions.items():
            self.assertEqual(r, DATA["artifacts"][k]["inference"])
            self.assertEqual((r["returns"], r["next_state"], r["full"]),
                             (27, 3, int(k != "X")))
        # Rename and reorder every version. Inference is allowed no version metadata.
        renamed = {str(i + 10): infer(LUA, MEASURED[k]) for i, k in enumerate(reversed(LABELS))}
        self.assertEqual(set(map(tuple, select(renamed).values())), set(permutations(STATES)))

    def test_control(self):
        for x, y in product(COMMANDS, repeat=2):
            first = MEASURED["X"][2, x]
            self.assertEqual(first, LUA[2, x])
            second = MEASURED["X"][first.state, y]
            ref = LUA[x, y]
            self.assertEqual((second.value, second.state), (ref.value, ref.state))
            self.assertEqual(second.writes != ref.writes, x == y)
        self.assertLess(DATA["artifacts"]["X"]["bytes"], min(DATA["artifacts"][k]["bytes"] for k in NAMES))

    def test_compose(self):
        maps = DATA["selected"]
        for a, b, c in product(maps.values(), repeat=3):
            ab, bc, ac = handoff(a, b), handoff(b, c), handoff(a, c)
            self.assertEqual([bc[ab[s]] for s in STATES], ac)
        with self.assertRaises(ValueError):
            handoff([0, 0, 1], [1, 2, 0])
        self.assertFalse(select({"?": dict(matches=[[0, 0, 1]])}))
        self.assertFalse(select({"?": dict(matches=[[0, 1, 2], [1, 2, 0]])}))

    def test_raw_cases(self):
        pairs = pairwise(LUA, MEASURED, DATA["selected"])
        self.assertEqual(pairs, DATA["edges"])
        self.assertEqual(sum(r["extra"] for r in pairs), 48)
        self.assertEqual(sum(r["missing"] for r in pairs), 24)
        for r in pairs:
            self.assertEqual(bool(r["extra"]+r["missing"]), r["old"] != r["new"])

    def test_independent_mutations(self):
        # Toggling any one write changes no returns or next states.
        # The exact relation must nevertheless reject the implementation.
        for k in NAMES:
            for pair, row in MEASURED[k].items():
                t = dict(MEASURED[k])
                t[pair] = Step(row.value, row.state, (row.value,) if not row.writes else ())
                scores = infer(LUA, t)
                self.assertEqual((scores["returns"], scores["next_state"], scores["full"]), (27, 3, 0))

    def test_counts(self):
        total = DATA["replay"]["per_mode"]
        self.assertEqual(total["traces"], sum(12**n for n in range(1, 7)))
        self.assertEqual(total["calls"], sum(n*12**n for n in range(1, 7)))
        self.assertEqual(total["writes"], sum((n+1)*12**n//2 for n in range(1, 7)))
        self.assertEqual(total["switches"], sum((n-1)*12**n*5//6 for n in range(1, 7)))


if __name__ == "__main__":
    unittest.main(verbosity=2)
