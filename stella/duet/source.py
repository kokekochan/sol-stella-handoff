"""Lower only Soleil's existing mute example and build an independent Lua oracle."""

import hashlib
import itertools
import json
import sys

from inputs import ROOT, SOL
from model import COMMANDS, LABELS, STATES, Step, check

STELLA = ROOT / "verified_native_ai"
BUILD = ROOT / ".build"
FIXTURE = SOL / "examples/search/mute.lua"
SOURCE_SHA = "0bccee20e95d17d51fd7baba23dc1395adcbd0e10fb658ef21af6e319e5022ab"
LIMIT = 6

sys.path[:0] = [str(SOL), str(STELLA / "compilers")]
from soleil.frontend import Lower
from soleil.ir import Branch, Done, Let, PARAMS, Write
from soleil.panel import row, run
from soleil.policy import Policy, optimize
from cap_ssa_compiler import CapParam, SSAModule, SSAOp, compile_cap_ssa


def sha(data):
    return hashlib.sha256(data).hexdigest()


def evaluate(block, s, x):
    """Evaluate the operations in the fixed Soleil IR on the finite input set."""
    args = dict(zip(PARAMS, (x, 0, 1.0, -1 if s == 2 else s), strict=True))
    events = []

    def step(body):
        for op in body:
            if isinstance(op, Let) and op.op == "EQ":
                a, b = op.args
                args[op.out] = args[a] == args[b]
            elif isinstance(op, Branch):
                return step(op.yes if args[op.test] else op.no)
            elif isinstance(op, Write):
                check(args[op.channel] == 0, "unexpected channel")
                events.append(args[op.value])
            elif isinstance(op, Done):
                return Step(args[op.result], args[op.state], tuple(events))
            else:
                raise ValueError("outside the mute fixture")
        raise ValueError("no return")
    return step(block)


def logical_ir():
    source = FIXTURE.read_bytes()
    check(sha(source) == SOURCE_SHA, "expected the pinned Soleil mute source")
    policy = json.loads((SOL / "results/beta.json").read_text())["twins"]["policy"]
    check(policy == 0xa5, "unexpected paired policy")
    tree = optimize(Lower(source).program(), Policy(policy))
    return {(s, x): evaluate(tree, s, x) for s, x in itertools.product(STATES, COMMANDS)}


def implementation(logical, layout, control):
    """Specialize the finite observation table using Stella's scalar CapSSA operations."""
    encoded = {}
    for (s, x), ref in logical.items():
        result = ref.mapped(layout)
        if control:
            result = Step(result.value, result.state, (x,))
        encoded[layout[s], x] = result.pack()

    def branch(x):
        values = [encoded[s, x] for s in STATES]
        common = next(v for v in values if values.count(v) >= 2)
        ops = []
        for s, v in enumerate(values):
            if v != common:
                ops.append(SSAOp("if_cmp", None, ("stored", "==", s, [SSAOp("ret", None, (v,))], [])))
        return ops + [SSAOp("ret", None, (common,))]

    body = [SSAOp("if_cmp", None, ("command", "==", 0, branch(0), [])), *branch(1)]
    params = [CapParam("command", "scalar"), CapParam("stored", "scalar")]
    binary, stats = compile_cap_ssa(SSAModule("mute", params, body))
    check(0 < len(binary) == stats.code_bytes < 256, "unexpected size")
    return binary


def generate():
    check(sha(FIXTURE.read_bytes()) == SOURCE_SHA, "fixture changed")
    logical = logical_ir()
    # Enumerate all layouts. Their labels never enter the recovery procedure.
    layouts = [(0, 1, 2), (1, 0, 2), (0, 2, 1), (2, 0, 1), (1, 2, 0), (2, 1, 0)]
    check(set(layouts) == set(itertools.permutations(STATES)), "missing layout")
    builds = [implementation(logical, order, False) for order in layouts]
    builds.append(implementation(logical, layouts[0], True))
    check(len(set(builds)) == len(LABELS), "expected independent artifacts")
    lines = ["/* Only the seven fixed scalar examples. No file or network inputs. */"]
    for i, data in enumerate(builds):
        lines.append(f"static const uint8_t sample{i}[] = {{" + ",".join(map(str, data)) + "};")
    lines.append("static const Sample samples[] = {")
    for i in range(len(builds)):
        lines.append(f"    {{sample{i}, sizeof sample{i}}},")
    lines.append("};")
    (BUILD / "samples.h").write_text("\n".join(lines)+"\n")
    return {k: dict(sha256=sha(data), bytes=len(data)) for k, data in zip(LABELS, builds, strict=True)}


def reference():
    """One Lua process. Histories use genuine previous Lua outputs, with no mid-trace reset."""
    rows = [row(0, 0, 0, x, 0, 1., s if s < 2 else -1)
            for s, x in itertools.product(STATES, COMMANDS)]
    for n in range(1, LIMIT+1):
        for xs in itertools.product(COMMANDS, repeat=n):
            rows.extend(row(0, 0, int(j != 0), x, 0, 1., -1) for j, x in enumerate(xs))
    wire = "".join(rows).encode()
    cmd = [SOL / ".build/reference", SOL / "tools/oracle.lua", FIXTURE]
    result = run(cmd, wire)
    check(result == run(cmd, wire) and len(rows) == len(result.splitlines()), "Lua replay drift")

    def observation(line):
        ret, state, *events = line.split()
        check(ret.startswith("i:") and len(events) <= 1, "wrong return or write count")
        check(all(int(v.split("=")[0], 16) == 0 for v in events), "wrong channel")
        return Step(int(ret[2:], 16), int(state, 16), tuple(int(v.split("=")[1], 16) for v in events))

    steps = [observation(line) for line in result.decode().splitlines()]
    lua = dict(zip(itertools.product(STATES, COMMANDS), steps[:6], strict=True))
    check(lua == logical_ir(), "Soleil frontend disagrees with Lua")
    lengths = [2**n*n for n in range(1, LIMIT+1)]
    histories = []
    start = 6
    for size in lengths:
        histories.append([s.pack() for s in steps[start:start+size]])
        start += size
    check(start == len(steps), "missing history")
    return lua, histories, sha(result)
