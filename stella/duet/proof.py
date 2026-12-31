"""Generate a standalone Lean file from observations, without a compiler or runtime axiom."""

import argparse
import json
from pathlib import Path

from model import LABELS, NAMES, check


def literal(xs):
    if type(xs) is int:
        check(0 <= xs < 256, "invalid observation")
        return str(xs)
    check(type(xs) is list, "expected a list of observations")
    return "[" + ", ".join(literal(x) for x in xs) + "]"


def generate(out):
    data = json.loads((out / "observations.json").read_text())
    lines = (out / "native.log").read_text().splitlines()
    for k in LABELS:
        values = data["artifacts"][k]["table"]
        for mode in ("prod", "rq4"):
            row = f"table {mode} {k} " + " ".join(map(str, values))
            check(lines.count(row) == 1, "table differs from native record")
    src = Path(__file__).with_name("Handoff.lean.in").read_text()
    for name, value in {
        "LUA": data["lua_table"],
        "OBSERVED": [data["artifacts"][k]["table"] for k in LABELS],
        "MAPPINGS": [data["selected"][k] for k in NAMES],
        "SIZES": [data["artifacts"][k]["bytes"] for k in LABELS]
    }.items():
        src = src.replace("__" + name + "__", literal(value))
    (out / "Handoff.lean").write_text(src)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("out", type=Path)
    generate(cli.parse_args().out)
