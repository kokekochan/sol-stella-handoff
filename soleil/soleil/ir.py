"""Typed, acyclic, unboxed IR. A branch owns both continuations."""

from dataclasses import dataclass

MASK = (1 << 64) - 1


@dataclass(frozen=True)
class Scalar:
    kind: str  # i = wrapping signed integer, f = binary64, b = predicate
    token: str  # compiler-generated symbol, decimal integer or hex float
    literal: bool = False

    def integer(self) -> int | None:
        return int(self.token) if self.literal and self.kind == "i" else None


def integer(n: int) -> Scalar:
    return Scalar("i", str(((n + (1 << 63)) & MASK) - (1 << 63)), True)


def real(f: float) -> Scalar:
    return Scalar("f", f.hex(), True)


@dataclass(frozen=True)
class Let:
    out: Scalar
    op: str
    args: tuple[Scalar, ...]


@dataclass(frozen=True)
class Write:
    channel: Scalar
    value: Scalar


@dataclass(frozen=True)
class Done:
    result: Scalar
    state: Scalar


@dataclass(frozen=True)
class Branch:
    test: Scalar
    yes: "Block"
    no: "Block"


Block = tuple[Let | Write | Branch | Done, ...]
PARAMS = (Scalar("i", "x"), Scalar("i", "y"), Scalar("f", "gain"), Scalar("i", "state"))
