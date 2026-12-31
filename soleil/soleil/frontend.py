"""Specialize the PUC-Rio instruction stream by type, table identity and loop index."""

import math
import subprocess
from dataclasses import dataclass, field
from typing import NamedTuple

from . import BUILD, Rejected, require
from .ir import PARAMS, Block, Branch, Done, Let, Scalar, Write, integer, real


class Ins(NamedTuple):
    op: str
    line: int
    a: int
    b: int
    c: int
    k: int
    bx: int
    sbx: int
    sj: int
    sb: int
    sc: int
    vb: int
    vc: int


@dataclass(frozen=True)
class Ref:
    slot: int


@dataclass(frozen=True)
class Writer:
    pass


Value = Ref | Scalar | Writer
Key = bytes | int
ARITH = {"ADD", "SUB", "MUL", "IDIV", "MOD", "BAND", "BOR", "BXOR", "SHL", "SHR"}
COMPARE = {"EQ", "LT", "LE", "EQK", "EQI", "LTI", "LEI", "GTI", "GEI"}
MAX_WRITES = 16


def parse(source: bytes) -> tuple[list[Scalar | bytes], list[Ins]]:
    require(len(source) <= 16384, "source exceeds 16 KiB")
    r = subprocess.run([BUILD / "read_proto"], input=source, capture_output=True, timeout=5)
    require(r.returncode == 0, r.stderr.decode(errors="replace").strip())
    head, *body = r.stdout.decode("ascii").splitlines()
    tag, numk, numops = head.split()
    require(tag == "P" and len(body) == int(numk) + int(numops), "incomplete prototype")
    pool = []
    for line in body[:int(numk)]:
        kind, token = line.split()
        if kind == "I":
            pool.append(integer(int(token)))
        elif kind == "F":
            f = float.fromhex(token)
            require(math.isfinite(f), "nonfinite literal")
            pool.append(real(f))
        else:
            require(kind == "S", "unknown constant type")
            pool.append(bytes.fromhex(token))
    code = []
    for line in body[int(numk):]:
        op, *fields = line.split()
        code.append(Ins(op, *map(int, fields)))
    return pool, code


def scalar(v: Value | bytes, kinds: str = "if") -> Scalar:
    require(isinstance(v, Scalar) and v.kind in kinds, f"expected scalar of kind {kinds}")
    return v


def static_int(v: Value) -> int:
    n = scalar(v, "i").integer()
    require(n is not None, "index, divisor or loop bound must be a static integer")
    return n


@dataclass
class Frame:
    reg: dict[int, Value] = field(default_factory=lambda: dict(enumerate((*PARAMS, Writer()))))
    heap: list[dict[Key, Value]] = field(default_factory=list)
    writes: int = 0

    def fork(self):
        # All values are immutable. Copy each table once, preserving shared references.
        return Frame(self.reg.copy(), [t.copy() for t in self.heap], self.writes)

    def table(self, reg: int) -> dict[Key, Value]:
        ref = self.reg[reg]
        require(isinstance(ref, Ref), "expected table")
        return self.heap[ref.slot]

    def put(self, reg: int, key: Key, value: Value):
        t = self.table(reg)
        require(not isinstance(value, Writer), "writer cannot escape")
        require(not t or type(next(iter(t))) is type(key), "mixed record and array")
        if type(key) is int:
            require(1 <= key <= len(t) + 1 and key <= 64, "array hole or oversized array")
        if key in t:
            old = t[key]
            require(type(old) is type(value) and
                    (not isinstance(old, Scalar) or old.kind == value.kind), "field changed type")
        require(len(t) < 64 or key in t, "too many fields")
        t[key] = value


class Lower:
    def __init__(self, source: bytes):
        self.pool, self.code = parse(source)
        self.serial = self.steps = self.branches = 0
        self.line = 0

    def program(self) -> Block:
        try:
            return self.path(0, Frame())
        except Rejected as e:
            raise Rejected(f"line {self.line} · {e}") from e
        except KeyError as e:
            raise Rejected(f"line {self.line} · absent register or key {e}") from e

    def path(self, pc: int, f: Frame) -> Block:
        r = f.reg
        out = []

        def let(kind: str, op: str, *args: Scalar) -> Scalar:
            self.serial += 1
            v = Scalar(kind, f"v{self.serial}")
            out.append(Let(v, op, args))
            return v

        def numeric(op: str, left: Value, right: Value) -> Scalar:
            x, y = scalar(left), scalar(right)
            if op in {"IDIV", "MOD"}:
                require(static_int(y) != 0, "integer division by zero")
            if x.kind == y.kind == "i":
                return let("i", op, x, y)
            require(op in {"ADD", "SUB", "MUL"}, "unsupported float operation")
            def as_double(v):
                return v if v.kind == "f" else let("f", "CAST", v)
            return let("f", op, as_double(x), as_double(y))

        def field(i: int):
            name = self.pool[i]
            require(isinstance(name, bytes), "expected field name")
            return name

        while pc < len(self.code):
            ins = self.code[pc]
            self.line = ins.line
            self.steps += 1
            require(self.steps <= 4096, "expansion limit")
            op, a, b, c = ins.op, ins.a, ins.b, ins.c
            pc += 1
            if op == "MOVE":
                r[a] = r[b]
            elif op == "LOADI":
                r[a] = integer(ins.sbx)
            elif op == "LOADF":
                r[a] = real(float(ins.sbx))
            elif op == "LOADK":
                r[a] = scalar(self.pool[ins.bx])
            elif op == "NEWTABLE":
                require(len(f.heap) < 64 and not ins.k, "too many or oversized tables")
                require(self.code[pc].op == "EXTRAARG", "expected table size extension")
                pc += 1
                r[a] = Ref(len(f.heap))
                f.heap.append({})
            elif op == "SETLIST":
                require(ins.vb and not ins.k, "open or oversized array")
                for j in range(1, ins.vb + 1):
                    f.put(a, ins.vc + j, r[a + j])
            elif op in {"SETFIELD", "SETI", "SETTABLE"}:
                key = field(b) if op == "SETFIELD" else b if op == "SETI" else static_int(r[b])
                f.put(a, key, scalar(self.pool[c]) if ins.k else r[c])
            elif op in {"GETFIELD", "GETI", "GETTABLE"}:
                key = field(c) if op == "GETFIELD" else c if op == "GETI" else static_int(r[c])
                r[a] = f.table(b)[key]
            elif op == "LEN":
                t = f.table(b)
                require(all(type(k) is int for k in t), "length is only defined on dense arrays")
                r[a] = integer(len(t))
            elif op in {"UNM", "BNOT"}:
                x = scalar(r[b], "i" if op == "BNOT" else "if")
                r[a] = let(x.kind, op, x)
            elif op in ARITH or (op.endswith("K") and op[:-1] in ARITH) or op in {"ADDI", "SHRI", "SHLI"}:
                require(pc < len(self.code) and self.code[pc].op in {"MMBIN", "MMBINI", "MMBINK"},
                        "expected PUC-Rio arithmetic pair")
                pc += 1  # typed numeric operation never enters a metamethod
                if op in ARITH:
                    r[a] = numeric(op, r[b], r[c])
                elif op.endswith("K"):
                    r[a] = numeric(op[:-1], r[b], scalar(self.pool[c]))
                elif op == "SHLI":
                    r[a] = numeric("SHL", integer(ins.sc), r[b])
                else:
                    r[a] = numeric(op[:-1], r[b], integer(ins.sc))
            elif op == "FORPREP":
                lo, hi, step = (static_int(r[a + i]) for i in range(3))
                require(step != 0, "zero loop step")
                count = max(0, (hi - lo) // step + 1)
                require(count <= 64, "more than 64 loop iterations")
                if count == 0:
                    pc += ins.bx + 1
                else:
                    r[a], r[a + 1], r[a + 2] = integer(count - 1), integer(step), integer(lo)
            elif op == "FORLOOP":
                count = static_int(r[a])
                if count:
                    r[a] = integer(count - 1)
                    r[a + 2] = integer(static_int(r[a + 2]) + static_int(r[a + 1]))
                    pc -= ins.bx
            elif op in COMPARE:
                x = scalar(r[a], "i")
                if op == "EQK":
                    y = scalar(self.pool[b], "i")
                elif op.endswith("I"):
                    require(not ins.c, "mixed integer and float comparison")
                    y = integer(ins.sb)
                else:
                    y = scalar(r[b], "i")
                self.branches += 1
                require(self.branches <= 32, "branch expansion limit")
                cond = let("b", op[:2], x, y)
                require(self.code[pc].op == "JMP", "expected conditional jump")
                yes, no = (pc, pc + 1) if ins.k else (pc + 1, pc)
                out.append(Branch(cond, self.path(yes, f.fork()), self.path(no, f.fork())))
                return tuple(out)
            elif op == "JMP":
                require(ins.sj >= 0, "unbounded jump")
                pc += ins.sj
            elif op == "CALL":
                require(isinstance(r[a], Writer) and b == 3 and c == 1, "expected write(channel, value)")
                f.writes += 1
                require(f.writes <= MAX_WRITES, "write budget exceeded")
                out.append(Write(scalar(r[a + 1], "i"), scalar(r[a + 2], "i")))
            elif op == "RETURN" and b == 3:
                out.append(Done(scalar(r[a]), scalar(r[a + 1], "i")))
                return tuple(out)
            else:
                raise Rejected(f"unsupported instruction {op} or return arity")
        raise Rejected("no two-value return")
