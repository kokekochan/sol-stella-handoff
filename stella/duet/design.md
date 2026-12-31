# How the handoff is recovered

[Back to Stella](../README.md) · [Design fixed before measurement](protocol.md)

## Two checks, two questions

Stella’s host contract permits a scalar command of 0 or 1 and a stored state of 0, 1 or 2. The result is a scalar. The application interprets it as a return bit, two bits for the outgoing stored code, a write flag and a write value. A write targets the fixed mock channel 0. No write means the value bit must be clear. Every measurement must have this canonical form before inference.

[The driver](measure.c) accepts no byte files, command-line inputs or external buffers. Its build step embeds only the seven fixed scalar examples. It calls Stella’s normal admission API and checks the sealed entry for each mode and version. The control has a separate name. No call occurs unless all verdicts meet the test conditions. The first run captures all six one-step transitions for each artifact and mode. The second run repeats admission and capture, then executes the inferred handoffs. The two sets of admission records and observations must match.

[The source adapter](source.py) reads the original Soleil mute script at its recorded digest. It specializes the paired policy’s typed operations to one channel and three logical states. The generator assigns six permutations to storage, then passes the resulting finite decisions to the existing Stella backend. The seventh example deliberately reports a write on every command. This tests the application’s acceptance rule. The harness has no arbitrary program input.

## Infer a relation before ranking by size

Write the Lua transition as `L(s,x) = (return, writes, next)`. A matching implementation `T` must have a function `e` that satisfies this equality at every state and command.

```text
T(e(s), x) = (return, writes, e(next))
```

[The solver](model.py) gets only the six measured transitions of each candidate and the six corresponding Lua transitions. It tries all 3³ total functions, including noninvertible ones. It requires a unique invertible result. It never uses the assignment chosen by the generator. Once a pair of builds has passed, converting a stored code means decoding it with the first build’s inverse and encoding the resulting logical state with the second build’s map.

```text
handoff(A, B, p) = e_B(inverse(e_A)(p))
```

This works because the two commands distinguish the three logical states by the writes they produce. The return is the command in every case.

| Previous state | Ask for off | Ask for on |
| --- | --- | --- |
| Off | No write | Write on |
| On | Write off | No write |
| Reset | Write off | Write on |

A function that preserves these observations is forced to map each distinguishable state to its counterpart. In particular, intermediate encodings cancel. The [Lean development](results/Handoff.lean) checks that fact against the recorded data and then uses induction on the sequence of calls.

## Counting the replay

For length `n`, there are `12^n` histories, one of six builds and one of two commands per step. The [native replay](replay.inc) starts each history at the inferred reset code. Every next call receives a conversion of the actual previous result. Lua runs independently on all 126 nonempty command histories through length six. No build label enters the Lua semantics, so each Lua recording can be reused for all version choices of that command sequence.

[The result checks](run.py) compare the tagged observations step by step and additionally require both of the following counts to hold for each length and mode.

* The first command always writes. At each subsequent position half the commands change. The write count is `(n + 1) × 12^n / 2`.
* Each neighboring pair changes builds in five of six cases. The change count is `(n − 1) × 5 × 12^n / 6`.

A two-call run of raw reuse is the negative control. Its second input is the first call’s stored code exactly as returned. Switching between A and B changes every two-command case. A and C, by contrast, share the off code and disagree on the on code. Only one of their four raw cases fails. The demo can load a witness for any of the 30 changed pairs.

## Limits

Recovered encodings need not be unique in a larger system. Hidden history, nondeterminism, different numbers of reachable states or two states with identical observations may require another relation or more probes. The method here deliberately rejects ambiguous matches. The Lean proof quantifies over arbitrary finite traces of these tables. It cannot establish that a real binary always matches a finite measurement or that a native runtime is sound.
