"""Fixed optimization vocabulary. Candidates supply one byte, never executable code."""

from dataclasses import dataclass

from . import require
from .ir import MASK, Block, Branch, Done, Let, Scalar, Write, integer

BITS = ("reuse", "commute", "linear", "identities", "power2", "adjust", "invert", "compact")


@dataclass(frozen=True)
class Policy:
    mask: int = 0

    def __post_init__(self):
        require(type(self.mask) is int and 0 <= self.mask < 256, "expected a policy byte")

    @property
    def names(self):
        return [name for i, name in enumerate(BITS) if self.mask & (1 << i)]

    def __contains__(self, name):
        return bool(self.mask & (1 << BITS.index(name)))


def _trim(block: Block) -> tuple[Block, set[Scalar]]:
    """Remove unused total arithmetic. Writes, branches and returns are retained."""
    need, kept = set(), []
    for node in reversed(block):
        if isinstance(node, Done):
            need.update((node.result, node.state))
        elif isinstance(node, Write):
            need.update((node.channel, node.value))
        elif isinstance(node, Let):
            if node.out not in need:
                continue
            need.remove(node.out)
            need.update(node.args)
        else:
            yes, y = _trim(node.yes)
            no, n = _trim(node.no)
            need.update(y | n | {node.test})
            node = Branch(node.test, yes, no)
        kept.append(node)
    return tuple(reversed(kept)), need


# Every affine expression has a constant (the None key) and coefficients of
# independent scalar symbols. All coefficients are reduced modulo 2^64.
def _form(op, args, forms):
    def lookup(x):
        if x.integer() is not None:
            return {None: x.integer()}
        return forms.get(x, {x: 1})

    if op == "UNM":
        return {k: -v & MASK for k, v in lookup(args[0]).items()}
    if op not in {"ADD", "SUB", "MUL"}:
        return None
    x, y = args
    if op == "MUL":
        if x.literal:
            x, y = y, x
        if not y.literal:
            return None
        return {k: v * y.integer() & MASK for k, v in lookup(x).items()}
    merged = lookup(x).copy()
    for k, v in lookup(y).items():
        merged[k] = (merged.get(k, 0) + (v if op == "ADD" else -v)) & MASK
    return merged


def _simple(op, args):
    if len(args) != 2:
        return None
    x, y = args
    if x == y:
        if op in {"SUB", "BXOR"}:
            return integer(0)
        if op in {"BAND", "BOR"}:
            return x
    if y.integer() == 0 and op in {"ADD", "SUB", "BOR", "BXOR", "SHL", "SHR"}:
        return x
    if x.integer() == 0 and op in {"ADD", "BOR", "BXOR"}:
        return y
    if op == "MUL":
        if x.integer() == 0 or y.integer() == 0:
            return integer(0)
        if x.integer() == 1:
            return y
        if y.integer() == 1:
            return x
    return None


def optimize(block: Block, policy: Policy) -> Block:
    if policy.mask == 0:
        return block
    serial = 0

    def visit(path, aliases, seen, forms):
        nonlocal serial
        out = []

        def bind(op, args, kind="i"):
            nonlocal serial
            if kind == "i" and "commute" in policy and op in {"ADD", "MUL", "BAND", "BOR", "BXOR"}:
                args = tuple(sorted(args, key=lambda x: (x.literal, x.token)))
            if kind == "i" and "identities" in policy:
                same = _simple(op, args)
                if same is not None:
                    return same
            if op in {"IDIV", "MOD"} and "power2" in policy:
                d = args[1].integer()
                if d is not None and d > 0 and d & (d - 1) == 0:
                    if op == "IDIV":
                        op, args = "DIVPOW", (args[0], integer(d.bit_length() - 1))
                    else:
                        op, args = "BAND", (args[0], integer(d - 1))
            key = (kind, op, args)
            if "reuse" in policy and key in seen:
                return seen[key]
            serial += 1
            v = Scalar(kind, f"t{serial}")
            seen[key] = v
            out.append(Let(v, op, args))
            return v

        def expand(form):
            acc = None
            for symbol, coeff in form.items():
                if symbol is None or coeff == 0:
                    continue
                term = symbol if coeff == 1 else bind("MUL", (symbol, integer(coeff)))
                acc = term if acc is None else bind("ADD", (acc, term))
            c = form.get(None, 0)
            if acc is None:
                return integer(c)
            return bind("ADD", (acc, integer(c))) if c else acc

        def use(v):
            return aliases.get(v, v)

        for node in path:
            if isinstance(node, Let):
                args = tuple(map(use, node.args))
                form = None
                if node.out.kind == "i" and "linear" in policy:
                    form = _form(node.op, args, forms)
                if form is not None and len(form) <= 16:
                    new = expand(form)
                    if not new.literal:
                        forms[new] = form
                else:
                    new = bind(node.op, args, node.out.kind)
                aliases[node.out] = new
            elif isinstance(node, Done):
                out.append(Done(use(node.result), use(node.state)))
            elif isinstance(node, Write):
                out.append(Write(use(node.channel), use(node.value)))
            else:
                def branch(p):
                    return visit(p, aliases.copy(), seen.copy(), forms.copy())
                out.append(Branch(use(node.test), branch(node.yes), branch(node.no)))
        return tuple(out)

    return _trim(visit(block, {}, {}, {}))[0]


def work(path: Block) -> int:
    """Longest expanded IR path. Count each let, write and return once."""
    return sum(max(work(n.yes), work(n.no)) if isinstance(n, Branch) else 1 for n in path)
