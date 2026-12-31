"""Soleil · a revolutive system. This experiment lowers a bounded Lua 5.5.1 profile."""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".build"
LUA = BUILD / "lua-5.5.1" / "src" / "lua"


class Rejected(ValueError):
    """This program, policy or observation is outside the experiment."""


def require(ok: bool, why: str) -> None:
    if not ok:
        raise Rejected(why)
