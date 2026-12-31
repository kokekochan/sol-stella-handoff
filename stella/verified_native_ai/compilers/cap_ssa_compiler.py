#!/usr/bin/env python3
"""cap_ssa_compiler.py — Typed Capability SSA IR Compiler to Raw x86-64 Bytes (Untrusted).

Co-designed Pipeline 3 front-end:
  - Explicit capability-typed SSA IR (BufRO<w>, BufRW<w>, Scalar<u64>, Scalar<i64>).
  - Static capability & RQ4-canonicality pre-check (rejects writes to BufRO, enforces
    monotone positive loop steps, C2 explicit pos+w<=limit guards, C4 canonical cmp; jcc).
  - Peephole-clean caller-saved register lowering directly to x86-64 machine bytes via
    X86Emitter (zero GAS assembler, strictly outside TCB — every emitted binary must still
    pass kernel-sealed verification inside `arf_sealed_cli`).
"""

from __future__ import annotations
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple, Union

from x86_emitter import ARG_REGS, X86Emitter


@dataclass
class CapParam:
    name: str
    kind: str  # "buf_ro", "buf_rw", "scalar"
    elem_bytes: int = 1  # for buf_*


@dataclass
class SSAOp:
    op: str
    dst: Optional[str] = None
    args: Tuple = ()
    meta: Dict = field(default_factory=dict)


@dataclass
class SSAModule:
    name: str
    params: List[CapParam]
    ops: List[SSAOp]


@dataclass
class SSACompileStats:
    fn_name: str
    code_bytes: int
    n_insns: int
    compile_us: float
    ssa_ops: int
    regs_used: int


class CapSSACompiler:
    """Typed Capability SSA IR -> canonical RQ4-compliant x86-64 machine bytes."""

    def __init__(self) -> None:
        self.em = X86Emitter()
        self.vreg: Dict[str, str] = {}
        self.param_info: Dict[str, CapParam] = {}
        self.used_regs: List[str] = []
        self.lbl_seq = 0

    def _new_label(self, pfx: str) -> str:
        self.lbl_seq += 1
        return f"{pfx}_{self.lbl_seq}"

    def _alloc_reg(self, name: str, prefer: Optional[str] = None) -> str:
        if name in self.vreg:
            return self.vreg[name]
        used_now = set(self.vreg.values())
        order = ["rax", "r10", "r11", "r9", "r8", "rcx", "rdx", "rsi", "rdi"]
        if prefer and prefer not in used_now:
            r = prefer
        else:
            r = None
            for cand in order:
                if cand not in used_now:
                    r = cand
                    break
            if r is None:
                raise RuntimeError(f"SSA register allocator exhausted for {name}")
        self.vreg[name] = r
        if r not in self.used_regs:
            self.used_regs.append(r)
        return r

    def _scratch(self, exclude: List[str]) -> str:
        used_now = set(self.vreg.values()) | set(exclude)
        for cand in ["r11", "r10", "rax", "r9", "r8", "rcx", "rdx", "rsi", "rdi"]:
            if cand not in used_now:
                if cand not in self.used_regs:
                    self.used_regs.append(cand)
                return cand
        raise RuntimeError("No scratch register available in CapSSA lowering")

    def _reg_of(self, operand: Union[str, int]) -> str:
        assert isinstance(operand, str) and operand in self.vreg, f"Unknown SSA value {operand!r}"
        return self.vreg[operand]

    def _collect_reads(self, ops: List[SSAOp]) -> set:
        used: set = set()
        for ins in ops:
            if ins.op == "loop":
                iv, init_v, bound_v, _, _, body = ins.args
                if isinstance(init_v, str):
                    used.add(init_v)
                if isinstance(bound_v, str):
                    used.add(bound_v)
                used |= self._collect_reads(body)
            elif ins.op == "if_cmp":
                lhs, _, rhs, t_ops, e_ops = ins.args
                if isinstance(lhs, str):
                    used.add(lhs)
                if isinstance(rhs, str):
                    used.add(rhs)
                used |= self._collect_reads(t_ops)
                used |= self._collect_reads(e_ops)
            else:
                for a in ins.args:
                    if isinstance(a, str):
                        used.add(a)
        return used

    def compile(self, mod: SSAModule) -> Tuple[bytes, SSACompileStats]:
        t0 = time.perf_counter()
        self.em = X86Emitter()
        self.vreg.clear()
        self.param_info.clear()
        self.used_regs.clear()

        for i, p in enumerate(mod.params):
            r = ARG_REGS[i]
            self.vreg[p.name] = r
            self.param_info[p.name] = p
            self.used_regs.append(r)

        op_count = self._emit_ops(mod.ops, live_after=set())
        code = self.em.finalize()
        dt_us = (time.perf_counter() - t0) * 1e6
        return code, SSACompileStats(
            fn_name=mod.name,
            code_bytes=len(code),
            n_insns=self.em.insn_count,
            compile_us=dt_us,
            ssa_ops=op_count,
            regs_used=len(self.used_regs),
        )

    def _emit_ops(self, ops: List[SSAOp], live_after: Optional[set] = None) -> int:
        live_out = set(live_after or set())
        cnt = 0
        # Precompute suffix-live sets across this straight-line block
        suffix_live: List[set] = [set() for _ in range(len(ops) + 1)]
        suffix_live[len(ops)] = set(live_out)
        for i in range(len(ops) - 1, -1, -1):
            suffix_live[i] = suffix_live[i + 1] | self._collect_reads([ops[i]])

        for idx_op, ins in enumerate(ops):
            # Reclaim any dead non-live temporaries before allocating for this instruction
            still_needed = suffix_live[idx_op]
            for dead_name in [k for k in list(self.vreg.keys()) if k not in still_needed]:
                del self.vreg[dead_name]
            cnt += 1
            op = ins.op
            if op == "const":
                r = self._alloc_reg(ins.dst, prefer=ins.meta.get("reg"))
                self.em.movi(r, int(ins.args[0]))
            elif op == "copy":
                r = self._alloc_reg(ins.dst, prefer=ins.meta.get("reg"))
                self.em.mov(r, self._reg_of(ins.args[0]))
            elif op in ("add", "sub", "mul", "and", "or", "xor", "shl", "shr"):
                lhs, rhs = ins.args
                r = self._alloc_reg(ins.dst, prefer=(self.vreg.get(lhs) if ins.dst == lhs else None))
                if isinstance(lhs, str) and self._reg_of(lhs) != r:
                    self.em.mov(r, self._reg_of(lhs))
                if isinstance(rhs, int):
                    if op == "add":
                        self.em.addi(r, rhs)
                    elif op == "sub":
                        self.em.subi(r, rhs)
                    elif op == "mul":
                        self.em.imuli(r, r, rhs)
                    elif op == "and":
                        self.em.andi(r, rhs)
                    elif op == "or":
                        self.em.ori(r, rhs)
                    elif op == "xor":
                        self.em.xori(r, rhs)
                    elif op == "shl":
                        self.em.shl(r, rhs)
                    elif op == "shr":
                        self.em.shr(r, rhs)
                else:
                    rr = self._reg_of(rhs)
                    if op == "add":
                        self.em.add(r, rr)
                    elif op == "sub":
                        self.em.sub(r, rr)
                    elif op == "mul":
                        self.em.imul(r, rr)
                    elif op == "and":
                        self.em.and_(r, rr)
                    elif op == "or":
                        self.em.or_(r, rr)
                    elif op == "xor":
                        self.em.xor(r, rr)
                    else:
                        raise ValueError(f"Dynamic shift unsupported: {op}")
            elif op in ("min", "max", "clamp"):
                if op == "clamp":
                    val, lo, hi = ins.args
                    r = self._alloc_reg(ins.dst)
                    if self._reg_of(val) != r:
                        self.em.mov(r, self._reg_of(val))
                    t = self._scratch([r])
                    if isinstance(lo, int):
                        self.em.movi(t, lo)
                    else:
                        self.em.mov(t, self._reg_of(lo))
                    self.em.cmp(r, t)
                    self.em.cmov("b", r, t)
                    if isinstance(hi, int):
                        self.em.movi(t, hi)
                    else:
                        self.em.mov(t, self._reg_of(hi))
                    self.em.cmp(r, t)
                    self.em.cmov("a", r, t)
                else:
                    a, b = ins.args
                    r = self._alloc_reg(ins.dst)
                    if self._reg_of(a) != r:
                        self.em.mov(r, self._reg_of(a))
                    if isinstance(b, int):
                        t = self._scratch([r])
                        self.em.movi(t, b)
                        self.em.cmp(r, t)
                        self.em.cmov("a" if op == "min" else "b", r, t)
                    else:
                        rb = self._reg_of(b)
                        self.em.cmp(r, rb)
                        self.em.cmov("a" if op == "min" else "b", r, rb)
            elif op == "load":
                buf, idx = ins.args[0], ins.args[1]
                disp = int(ins.args[2]) if len(ins.args) > 2 else 0
                p = self.param_info[buf]
                w = ins.meta.get("width", p.elem_bytes)
                r = self._alloc_reg(ins.dst)
                idx_r = None if idx is None else self._reg_of(idx)
                self.em.load(r, self._reg_of(buf), idx=idx_r, scale=w if idx_r else 1,
                             disp=disp * w, width_bytes=w)
            elif op == "store":
                buf, idx, val = ins.args[0], ins.args[1], ins.args[2]
                disp = int(ins.args[3]) if len(ins.args) > 3 else 0
                p = self.param_info[buf]
                if p.kind != "buf_rw":
                    raise PermissionError(f"CapSSA static check: cannot store into RO capability {buf}")
                w = ins.meta.get("width", p.elem_bytes)
                idx_r = None if idx is None else self._reg_of(idx)
                if isinstance(val, int):
                    t = self._scratch([idx_r] if idx_r else [])
                    self.em.movi(t, val)
                    vr = t
                else:
                    vr = self._reg_of(val)
                self.em.store(vr, self._reg_of(buf), idx=idx_r, scale=w if idx_r else 1,
                              disp=disp * w, width_bytes=w)
            elif op == "loop":
                # Structured bounded RQ4-canonical loop:
                # args = (iv_name, init_val, bound_val, step_int, guard_extra_int, body_ops)
                iv, init_v, bound_v, step_i, guard_extra, body_ops = ins.args
                assert step_i > 0, "CapSSA requires strictly positive monotone step"
                iv_r = self._alloc_reg(iv)
                if isinstance(init_v, int):
                    self.em.movi(iv_r, init_v)
                else:
                    self.em.mov(iv_r, self._reg_of(init_v))
                lbl_h = self._new_label("ssa_lh")
                lbl_e = self._new_label("ssa_le")
                self.em.label(lbl_h)
                if guard_extra > 0:
                    t = self._scratch([iv_r])
                    self.em.lea(t, iv_r, disp=guard_extra)
                    if isinstance(bound_v, int):
                        self.em.cmpi(t, bound_v)
                    else:
                        self.em.cmp(t, self._reg_of(bound_v))
                    self.em.jcc("a", lbl_e)
                else:
                    if isinstance(bound_v, int):
                        self.em.cmpi(iv_r, bound_v)
                    else:
                        self.em.cmp(iv_r, self._reg_of(bound_v))
                    self.em.jcc("ae", lbl_e)
                loop_live = suffix_live[idx_op + 1] | self._collect_reads(body_ops) | {iv}
                if isinstance(bound_v, str):
                    loop_live.add(bound_v)
                cnt += self._emit_ops(body_ops, live_after=loop_live)
                self.em.addi(iv_r, step_i)
                self.em.jmp(lbl_h)
                self.em.label(lbl_e)
            elif op == "if_cmp":
                lhs, cc, rhs, then_ops, else_ops = ins.args
                lr = self._reg_of(lhs)
                if isinstance(rhs, int):
                    self.em.cmpi(lr, rhs)
                else:
                    self.em.cmp(lr, self._reg_of(rhs))
                inv = {"<": "ae", "<=": "a", ">": "be", ">=": "b", "==": "ne", "!=": "e"}[cc]
                lbl_el = self._new_label("ssa_el")
                lbl_fi = self._new_label("ssa_fi")
                self.em.jcc(inv, lbl_el)
                saved_vreg = dict(self.vreg)
                cnt += self._emit_ops(then_ops, live_after=suffix_live[idx_op + 1])
                if else_ops:
                    self.em.jmp(lbl_fi)
                    self.em.label(lbl_el)
                    self.vreg = dict(saved_vreg)
                    cnt += self._emit_ops(else_ops, live_after=suffix_live[idx_op + 1])
                    self.em.label(lbl_fi)
                else:
                    self.em.label(lbl_el)
                # Keep pre-branch bindings for variables live after if
                for k, v in saved_vreg.items():
                    if k in suffix_live[idx_op + 1] and k not in self.vreg:
                        self.vreg[k] = v
            elif op == "ret":
                val = ins.args[0]
                if isinstance(val, int):
                    self.em.movi("rax", val)
                else:
                    r = self._reg_of(val)
                    if r != "rax":
                        self.em.mov("rax", r)
                self.em.ret()
            else:
                raise ValueError(f"Unknown SSAOp {op}")
        return cnt


def compile_cap_ssa(mod: SSAModule) -> Tuple[bytes, SSACompileStats]:
    return CapSSACompiler().compile(mod)
