"""Run the pinned scalar experiment through both of Stella's native verifier modes."""

import argparse
import json
from pathlib import Path
import platform
import subprocess

from inputs import LOCK, verify
from model import (CONTROL, LABELS, NAMES, STATES, check, handoff, infer, packets,
                   pairwise, select, table)
from source import (BUILD, LIMIT, ROOT, SOURCE_SHA, STELLA, generate, reference, sha)

MODES = ("prod", "rq4")
HERE = Path(__file__).resolve().parent
RUNTIME = STELLA / "runtime"


def cc(*args):
    subprocess.run(["cc", "-std=c11", "-O2", "-I", RUNTIME, "-I", BUILD, *args],
                   cwd=ROOT, timeout=90, check=True)


def build(replay=False):
    name = "replay" if replay else "observe"
    if not replay:
        for unit in ("sealed_runtime", "x86_byte_decoder"):
            cc("-c", RUNTIME / f"{unit}.c", "-o", BUILD / f"{unit}.o")
    cc("-Wall", "-Wextra", "-Werror", *(["-DREPLAY"] if replay else []),
       HERE / "measure.c", BUILD / "sealed_runtime.o", BUILD / "x86_byte_decoder.o",
       "-o", BUILD / name)
    proc = subprocess.run([BUILD / name], stdout=subprocess.PIPE, text=True, timeout=120)
    if proc.returncode:
        print(proc.stdout)
        raise ValueError(f"{name} stopped with {proc.returncode}")
    return proc.stdout.splitlines()


def records(lines, builds):
    admissions = {k: {} for k in LABELS}
    captures = {m: {} for m in MODES}
    for line in lines:
        kind, mode, label, *values = line.split()
        check(mode in MODES and label in LABELS, "unexpected artifact")
        if kind == "admit":
            ok, seals, size, ops, blocks, version = map(int, values[:-1])
            check(ok == 1 and seals == 15 and size == builds[label]["bytes"], "admission failed")
            check(mode not in admissions[label], "duplicate verdict")
            admissions[label][mode] = dict(accepted=True, seals=seals, instructions=ops,
                                            blocks=blocks, version=version, runtime_digest=values[-1])
        elif kind == "table":
            check(label not in captures[mode], "duplicate transition table")
            captures[mode][label] = table(list(map(int, values)))
        else:
            raise ValueError("unexpected record")
    check(captures["prod"] == captures["rq4"] and set(captures["prod"]) == set(LABELS),
          "native observations differ by verifier mode or are incomplete")
    for item in admissions.values():
        check(set(item) == set(MODES) and item["prod"] == item["rq4"], "different artifact receipt")
    return admissions, captures["prod"]


def array(values):
    if isinstance(values, int):
        return str(values)
    return "{" + ",".join(array(x) for x in values) + "}"


def header(maps, histories):
    check("".join(maps) == NAMES and len(histories) == LIMIT, "unexpected selected domain")
    offsets, values = [0], []
    for n, rows in enumerate(histories, 1):
        check(len(rows) == 2**n*n, "missing reference command sequence")
        offsets.append(len(values))
        values += rows
    encode = list(maps.values())
    decode = [[m.index(s) for s in STATES] for m in encode]
    moves = [[handoff(a, b) for b in encode] for a in encode]
    (BUILD / "observations.h").write_text(
        f"enum {{ LIMIT = {LIMIT} }};\n"
        f"static const uint8_t encode_state[GOOD][3] = {array(encode)};\n"
        f"static const uint8_t decode_state[GOOD][3] = {array(decode)};\n"
        f"static const uint8_t transfer[GOOD][GOOD][3] = {array(moves)};\n"
        f"static const unsigned offset[LIMIT+1] = {array(offsets)};\n"
        f"static const uint8_t expected[] = {array(values)};\n")


def check_replays(lines, edges):
    compared = {m: {} for m in MODES}
    counts = {m: [] for m in MODES}
    expected_pairs = {(r["old"], r["new"]): (r["extra"], r["missing"]) for r in edges}
    for line in lines:
        kind, mode, *values = line.split()
        check(mode in MODES, "unexpected mode")
        if kind == "pair":
            a, b, extra, missing = values
            check((a, b) not in compared[mode], "duplicate pair")
            compared[mode][a, b] = (int(extra), int(missing))
        elif kind == "replay":
            length, histories, calls, changes, writes = map(int, values)
            check(length == len(counts[mode])+1 and histories == 12**length and
                  calls == histories*length, "incomplete native trace run")
            # After the first call, 5/6 of neighboring versions differ. The first
            # command writes from reset, then half of adjacent commands change.
            check(6*changes == 5*(length-1)*histories and
                  2*writes == (length+1)*histories, "switch or event count disagrees")
            counts[mode].append(dict(length=length, traces=histories, calls=calls,
                                     switches=changes, writes=writes))
        else:
            raise ValueError("unexpected replay record")
    for m in MODES:
        check(compared[m] == expected_pairs and len(counts[m]) == LIMIT, "incomplete replay")
    check(counts["prod"] == counts["rq4"], "different replay counts")
    v = counts["prod"]
    total = {k: sum(row[k] for row in v) for k in ("traces", "calls", "switches", "writes")}
    return dict(by_length=v, per_mode=total, mismatches=0)


def run(out):
    check(platform.system() == "Linux" and platform.machine() == "x86_64", "requires Linux x86-64")
    verify()
    BUILD.mkdir(exist_ok=True)
    lua, histories, oracle_sha = reference()
    builds = generate()
    first = build()
    admission, captured = records(first, builds)
    # This boundary intentionally contains only the observed transitions and the oracle.
    counts = {k: infer(lua, captured[k]) for k in LABELS}
    maps = select(counts)
    check(set(maps) == set(NAMES) and counts[CONTROL]["full"] == 0, "unexpected match set")
    check(len({tuple(m) for m in maps.values()}) == 6, "duplicate representation")
    for k in LABELS:
        builds[k].update(receipts=admission[k], table=packets(captured[k]), inference=counts[k])
        print(k, f"{builds[k]['bytes']:2} bytes  prod + rq4",
              "  ".join(str(counts[k][s]) for s in ("returns", "next_state", "full")),
              "  ", maps.get(k, "excluded"), flush=True)
    edges = pairwise(lua, captured, maps)
    header(maps, histories)
    second = build(True)
    check(first == second[:len(first)], "artifacts or observations changed before replay")
    replay = check_replays(second[len(first):], edges)
    raw = dict(pairs=len(edges), traces=4*len(edges),
               changed_pairs_with_error=sum(bool(r["extra"]+r["missing"]) for r in edges),
               extra=sum(r["extra"] for r in edges), missing=sum(r["missing"] for r in edges))
    print("Raw two-call cases", raw)
    print("Converted, per mode", replay["per_mode"])
    paths = [RUNTIME / f for f in ("sealed_runtime.c", "sealed_runtime.h",
                                    "x86_byte_decoder.c", "x86_byte_decoder.h")]
    paths += [STELLA / "src" / f"arf_verify_{m}_hardened.c" for m in MODES]
    paths += [STELLA / "compilers" / f for f in ("cap_ssa_compiler.py", "x86_emitter.py")]
    report = dict(soleil=LOCK["soleil"]["revision"],
                  stella_base=LOCK["stella"]["revision"],
                  stella_sources={str(p.relative_to(STELLA)): sha(p.read_bytes()) for p in paths},
                  lua_source_sha256=SOURCE_SHA, paired_policy=165, lua_version="5.5.1",
                  lua_output_sha256=oracle_sha, lua_table=packets(lua),
                  arguments=dict(command=[0, 1], stored=[0, 2]), modes=MODES,
                  artifacts=builds, selected=maps, edges=edges, raw=raw, replay=replay)
    out.mkdir(parents=True, exist_ok=True)
    (out / "observations.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    (out / "native.log").write_text("\n".join(second) + "\n")
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--out", type=Path, default=BUILD / "repeat")
    run(cli.parse_args().out)
