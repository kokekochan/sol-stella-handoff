"""Emit portable C11 from closed typed blocks. No source identifiers reach C."""

import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

from . import ROOT, require
from .ir import MASK, Block, Branch, Done, Let, Scalar, Write
from .policy import Policy, optimize, work

FLAGS = ("-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-unused-parameter",
         "-Wno-unused-variable", "-ffp-contract=off", "-fno-fast-math")
NATIVE = ROOT / "native"
TYPES = {"i": "U", "f": "double", "b": "int"}
BINARY = {"ADD": "+", "SUB": "-", "MUL": "*", "BXOR": "^", "BOR": "|", "BAND": "&", "EQ": "=="}
SIGNED = {"LT": "<", "LE": "<=", "GT": ">", "GE": ">="}


def expr(v: Scalar):
    return f"UINT64_C({v.integer() & MASK})" if v.integer() is not None else v.token


def operation(n: Let, p: Policy):
    op = n.op
    x, *rest = map(expr, n.args)
    if op == "CAST":
        return f"(double)signed64({x})"
    if op == "UNM":
        return f"-({x})"
    if op == "BNOT":
        return f"~{x}"
    y, = rest
    if op in BINARY:
        return f"{x} {BINARY[op]} {y}"
    if op in SIGNED:
        return f"signed64({x}) {SIGNED[op]} signed64({y})"
    if op in {"SHL", "SHR"}:
        return f"lshift({x}, {y})" if op == "SHL" else f"lshift({x}, 0 - {y})"
    fn = {"IDIV": "adjust_div" if "adjust" in p else "floordiv",
          "MOD": "adjust_mod" if "adjust" in p else "modulo", "DIVPOW": "divpow"}[op]
    return f"{fn}({x}, {y})"


def function(block: Block, name: str, p: Policy, inverted=False):
    require(re.fullmatch(r"[a-z][a-z0-9_]*", name), "bad kernel name")
    lines = [f"void {name}(Out *out, U x, U y, double gain, U state) {{"]
    if inverted:
        lines.append("    state = convert(state, 1);")

    def render(path, indent):
        def line(s):
            lines.append("    " * indent + s)

        for n in path:
            if isinstance(n, Let):
                line(f"{TYPES[n.out.kind]} {n.out.token} = {operation(n, p)};")
            elif isinstance(n, Write):
                line(f"out->writes[out->n++] = (Write){{{expr(n.channel)}, {expr(n.value)}}};")
            elif isinstance(n, Done):
                val = expr(n.result)
                if n.result.kind == "f":
                    val = f"bits({val})"
                line(f"out->tag = '{n.result.kind}';")
                line(f"out->result = {val};")
                next_state = f"convert({expr(n.state)}, 1)" if inverted else expr(n.state)
                line(f"out->state = {next_state};")
                line("return;")
            elif isinstance(n, Branch):
                swap = "invert" in p
                line(f"if ({'!' if swap else ''}{expr(n.test)}) {{")
                render(n.no if swap else n.yes, indent + 1)
                line("} else {")
                render(n.yes if swap else n.no, indent + 1)
                line("}")
    render(block, 1)
    return "\n".join([*lines, "}", ""])


@dataclass(frozen=True)
class Built:
    path: Path
    cost: tuple[int, int]
    per_program: dict


def build(blocks: dict[str, Block], policy: Policy, dest: Path, *, sanitize=False) -> Built:
    require(len(blocks) > 0, "empty panel")
    dest = dest.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    kernels, dispatch, entries, counts = ['#include "step.h"'], [], [], {}
    for i, (name, block) in enumerate(blocks.items()):
        tree = optimize(block, policy)
        counts[name] = work(tree)
        a, b = f"sun{i}a", f"sun{i}b"
        for symbol, inverted in ((a, False), (b, True)):
            kernels.append(function(tree, symbol, policy, inverted))
            dispatch.append(f"void {symbol}(Out *, U, U, double, U);")
        entries.append(f"    {{{a}, {b}}},")
    dispatch += ["static const Step programs[][2] = {", *entries, "};"]
    (dest / "kernels.c").write_text("\n\n".join(kernels))
    (dest / "dispatch.h").write_text("\n".join(dispatch) + "\n")
    cc = ["cc", *FLAGS, "-Os" if "compact" in policy else "-O2", "-I", str(NATIVE), "-I."]
    if sanitize:
        cc += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]

    def run(argv):
        return subprocess.run(argv, cwd=dest, check=True, stdout=subprocess.PIPE,
                              text=True, timeout=30).stdout

    run([*cc, "-c", "kernels.c", "-o", "kernels.o"])
    undefined = run(["nm", "-u", "kernels.o"]).strip()
    if not sanitize:
        require(not undefined, f"kernel has an external dependency {undefined}")
    run([*cc, str(NATIVE / "worker.c"), "kernels.o", "-o", "worker"])
    sections = run(["size", "-A", "kernels.o"])
    size = sum(int(s.split()[1]) for s in sections.splitlines() if s.startswith(".text"))
    require(size > 0, "missing native text")
    return Built(dest / "worker", (size, sum(counts.values())), counts)
