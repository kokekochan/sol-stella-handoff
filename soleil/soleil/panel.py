"""Exact observations on a fixed corpus of trusted programs, with no live DSP."""

import hashlib
import itertools
import random
import struct
import subprocess
from dataclasses import dataclass
from pathlib import Path

from . import BUILD, LUA, ROOT, Rejected, require
from .emit import Built, build
from .frontend import Lower
from .ir import MASK
from .policy import Policy


def digest(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def probe() -> dict:
    fixtures = ROOT / "fixtures"
    ref = (fixtures / "lua_probe.reference.txt").read_bytes()
    header, data = ref.split(b"\n", 1)
    require(header.startswith(b"# lua_probe output recorded"), "missing reference metadata")
    for interpreter in [LUA, BUILD / "reference"]:
        got = subprocess.check_output([interpreter, "lua_probe.lua"], cwd=fixtures, timeout=5)
        require(got == data, f"Lua probe differs in {interpreter.name}")
    return {"lines": len(data.splitlines()), "output_sha256": digest(data),
            "source_sha256": digest((fixtures / "lua_probe.lua").read_bytes())}


def row(i, version, mode, x, y, gain, state):
    bits = struct.pack(">d", gain).hex()
    return f"{i} {version} {mode} {x & MASK:016x} {y & MASK:016x} {bits} {state & MASK:016x}\n"


def panel_text(n: int, split: str) -> bytes:
    rng = random.Random({"search": 20261220, "holdout": 20261221, "validation": 20261222}[split])
    edge = [0, 1, -1, 2, -2, 3, -3, 7, -8, 24, 25, -24, -25, 63, 64, -64, 65, -65,
            1 << 53, (1 << 53) + 1, -(1 << 63), (1 << 63) - 1]
    gains = [0.0, -0.0, 0.1, -0.25, 0.5, 1.0, -1.0, 1.25, 2.0**(-1074), 2.0**1023]
    rows = []
    for i in range(n):
        if split != "validation":
            for j, (x, y) in enumerate(itertools.product(edge, repeat=2)):
                rows.append(row(i, j % 2, 0, x, y, gains[j % len(gains)], edge[j % len(edge)]))
        for _ in range(128 if split == "search" else 512):
            # Four-call sequences. Every worker must carry the previous state.
            for at in range(4):
                x, y, state = (rng.getrandbits(64) for _ in range(3))
                gain = rng.uniform(-1024, 1024)
                rows.append(row(i, rng.getrandbits(1), int(at != 0), x, y, gain, state))
    return "".join(rows).encode()


def switches(index, through=6, raw=False):
    """Enumerate every Boolean version/command sequence of lengths 1..through."""
    cases = []
    for n in range(1, through + 1):
        for pairs in itertools.product(((0, 0), (0, 1), (1, 0), (1, 1)), repeat=n):
            lines = [row(index, version, 0 if j == 0 else (2 if raw else 1),
                         command, 0, 1.0, -1)
                     for j, (version, command) in enumerate(pairs)]
            cases.append((pairs, lines))
    return cases


def run(cmd, data):
    return subprocess.run(cmd, input=data, capture_output=True, check=True, timeout=15).stdout


def compare(inputs, expected, actual):
    require(bool(inputs) and len(inputs.splitlines()) == len(expected.splitlines()),
            "empty panel or missing reference rows")
    if actual != expected:
        triples = itertools.zip_longest(inputs.splitlines(), expected.splitlines(), actual.splitlines())
        for at, (given, src, dst) in enumerate(triples, 1):
            if src != dst:
                raise Rejected(f"row {at}, input {given!r}, Lua {src!r}, native {dst!r}")
        raise Rejected("output framing mismatch")


@dataclass(frozen=True)
class Panel:
    paths: tuple[Path, ...]
    blocks: dict
    inputs: bytes
    expected: bytes

    @classmethod
    def load(cls, split="search", *, check_twice=True):
        folder = "search" if split == "validation" else split
        paths = tuple(sorted((ROOT / "examples" / folder).glob("*.lua")))
        expected_n = 10 if folder == "search" else 4
        require(len(paths) == expected_n, "incomplete panel")
        blocks = {p.stem: Lower(p.read_bytes()).program() for p in paths}
        data = panel_text(len(paths), split)
        reference = [BUILD / "reference", ROOT / "tools/oracle.lua", *paths]
        output = run(reference, data)
        if check_twice:
            compare(data, output, run(reference, data))
        return cls(paths, blocks, data, output)

    def evaluate(self, mask: int, dest: Path, *, sanitize=False) -> Built:
        b = build(self.blocks, Policy(mask), dest, sanitize=sanitize)
        compare(self.inputs, self.expected, run([b.path], self.inputs))
        return b

    def summary(self):
        return {"sources": {p.name: digest(p.read_bytes()) for p in self.paths},
                "calls": self.inputs.count(b"\n"), "inputs_sha256": digest(self.inputs),
                "reference_sha256": digest(self.expected)}

    def check_switches(self, worker, through=6):
        i = list(self.blocks).index("mute")
        cases = switches(i, through)
        data = "".join(line for _, lines in cases for line in lines).encode()
        ref = [BUILD / "reference", ROOT / "tools/oracle.lua", *self.paths]
        expected = run(ref, data)
        compare(data, expected, run([worker], data))
        raw_cases = [(p, rows) for p, rows in switches(i, 2, raw=True) if len(p) == 2]
        raw_data = "".join(line for _, lines in raw_cases for line in lines).encode()
        src = run(ref, raw_data).decode().splitlines()
        dst = run([worker], raw_data).decode().splitlines()
        require(len(src) == len(dst) == 32, "incomplete switch traces")
        records = []
        for j, (p, _) in enumerate(raw_cases):
            versions = "".join("AB"[v] for v, _ in p)
            commands = [c for _, c in p]
            obs, raw = src[2*j:2*j+2], dst[2*j:2*j+2]
            require(obs[0] == raw[0] and obs[1].split()[:2] == raw[1].split()[:2],
                    "return or logical state changed in raw control")
            require((obs == raw) == (versions[0] == versions[1]), "unexpected raw control")
            records.append(dict(versions=versions, commands=commands, lua=obs, raw=raw))
        return {"max_length": through, "sequences": len(cases), "calls": data.count(b"\n"),
                "logical_mismatches": 0, "oracle_sha256": digest(expected), "raw": records}
