# Sol & Stella

**Can a verified native build take over where the previous one stopped?**
We tested a mute controller with mock mixer writes. With raw state copying, all 30 directed changes between distinct builds had a failing two-call example. With state conversion, each verifier mode matched Lua across 13,325,880 build changes.

The Lean theorem covers all finite call sequences for the captured transition tables. Native replay covers sequences through length six. The proof assumes the tables are accurate.


[Open the interactive story](stella/duet/results/sol-stella.html) · [Full Stella report](stella/README.md) · [Inspect the Lean 4 proof](stella/duet/results/Handoff.lean) · [Experiment protocol](stella/duet/protocol.md) · [Kit guide](START.md)

**Soleil (Sol)** is a revolutive system that changes how a program runs while keeping its behavior fixed. **Stella** (the ArF-27a hardened native verifier and sealed runtime, formerly `awsmsrc`) checks whether a specific native x86-64 build satisfies a declared host contract before it can run. Together they test **verified state handoff across native builds** without sharing the encoding key.

## The experiment

Take a mute controller that suppresses duplicate mixer writes. Send **On**, switch native builds, then send **On** again. Build A stores “on” as `1`; Build B stores “on” as `0`. Both pass Stella’s two hardened native verifiers (`prod` and `RQ4`), yet copying raw state across the switch triggers a spurious write (or drops a required write when switching to **Off**).

Sol infers the state conversion directly from behavior by testing all 27 mappings from `{off, on, reset}` to three storage codes:

| Native build | Text bytes | Stella prod + RQ4 | Match return | Also match next state | Also match writes |
| --- | ---: | --- | ---: | ---: | ---: |
| A | 51 | Both admitted | 27 | 3 | 1 |
| B | 54 | Both admitted | 27 | 3 | 1 |
| C | 51 | Both admitted | 27 | 3 | 1 |
| D | 54 | Both admitted | 27 | 3 | 1 |
| E | 54 | Both admitted | 27 | 3 | 1 |
| F | 54 | Both admitted | 27 | 3 | 1 |
| X (always-write control) | 22 | Both admitted | 27 | 3 | **0** |

* **Raw transfer fails everywhere:** Every one of the 30 ordered transitions between distinct builds fails on a two-call sequence (48 extra writes and 24 missing writes across 144 pairs).
* **Inferred handoffs match Lua natively:** **3,257,436 histories and 19,248,492 native calls per mode** (including 13,325,880 build changes through length six) matched uninterrupted Lua through Stella’s typed entry point.
* **Adversarial control caught:** Stella admitted the 22-byte always-write build `X` under the scalar contract, and Sol rejected it because no state relabeling preserves the write semantics.
* **Lean 4 proof:** [Handoff.lean](stella/duet/results/Handoff.lean) proves unique transfer, composition of transfers, agreement on arbitrary finite schedules, and the impossibility of repairing `X` by relabeling its state.

## Interactive offline demo

Open [stella/duet/results/sol-stella.html](stella/duet/results/sol-stella.html) locally in any browser (no server, native execution, or audio device needed). Try **A → B** with **On** twice, change the second call to **Off**, then select **X**.

## Reproduce & verify

Replay files are pinned in [CHECKSUMS.sha256](CHECKSUMS.sha256) and [stella/duet/inputs.json](stella/duet/inputs.json).

```sh
sha256sum --check CHECKSUMS.sha256
cd stella
make test          # Nine model checks with Python's standard library
make reproduce     # Build, admit, execute and compare four files byte for byte
make lean          # Check the proof and both negative controls with Lean 4.19.0
make check         # All three targets above
```

See [START.md](START.md), [stella/README.md](stella/README.md), [stella/duet/design.md](stella/duet/design.md), [observations.json](stella/duet/results/observations.json), and [native.log](stella/duet/results/native.log) for full details, proof boundaries.
