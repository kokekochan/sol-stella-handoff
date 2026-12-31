# <img src="duet/stella.svg" width="32" height="32" alt=""> Stella

Stella checks native code against a declared host contract before it can run. This is the new project name for `awsmsrc`. The original ArF-27a sources, symbols and research names remain intact.

## Sol & Stella

[Open the offline demo](duet/results/sol-stella.html) · [Read the experiment design](duet/protocol.md) · [Check the proof](duet/results/Handoff.lean)

Soleil, or Sol, is a revolutive system. It can change a program’s implementation while keeping the behavior fixed. Stella checks whether a particular build may run. Together they pose a second question. **Can this build take over where the last one stopped?**

Take a controller that suppresses duplicate mixer writes. Send **on**, switch builds, then send **on** again. Build A stores “on” as 1. Build B stores “on” as 0. Both pass Stella’s two native checks. Copy A’s stored 1 into B and the second command triggers an extra write.

Sol can infer the conversion without the encoding key. It compares all 27 ways of assigning off, on and reset to three storage codes. The return value permits all 27. Adding the relation between the next states leaves three. Adding the writes picks one for each of the six valid builds.

| Native build | Text bytes | Stella prod + RQ4 | Match return | Also match next state | Also match writes |
| --- | ---: | --- | ---: | ---: | ---: |
| A | 51 | Both admitted | 27 | 3 | 1 |
| B | 54 | Both admitted | 27 | 3 | 1 |
| C | 51 | Both admitted | 27 | 3 | 1 |
| D | 54 | Both admitted | 27 | 3 | 1 |
| E | 54 | Both admitted | 27 | 3 | 1 |
| F | 54 | Both admitted | 27 | 3 | 1 |
| X, always-write control | 22 | Both admitted | 27 | 3 | **0** |

The 22-byte control agrees with Lua on every first call from reset. A repeated command is the shortest way to expose the difference. Native admission checks the scalar contract. It has no requirement about suppressing a duplicate write. Sol excludes X from the six-way replay.

## What ran

* Each build is a new scalar realization of a single mute example. Soleil supplies the bounded Lua representation. Stella’s CapSSA backend generates the native artifacts. X deliberately changes one behavioral rule. Both verifier modes must admit every recorded artifact before the driver makes any calls.
* Every one of the 30 ordered changes between distinct builds has a failing two-command example under raw transfer. In 144 tests including unchanged pairs, the raw path gave 48 extra writes and 24 missing writes.
* With inferred handoffs, **3,257,436 histories and 19,248,492 calls per mode** matched uninterrupted Lua through length six. These include 13,325,880 changes of build. Both modes ran the same histories. The counts come from native execution through Stella’s typed entry point.
* For the captured tables, Lean proves the unique transfer, composition of transfers, agreement on arbitrary finite schedules and the impossibility of repairing X by relabeling its state. The proof takes measurements as inputs. It does not certify the verifier, code generator, hardware or general Lua equivalence.

The [machine-readable record](duet/results/observations.json) contains the artifacts’ hashes, verdicts, tables, inferred assignments and pair counts. The [native log](duet/results/native.log) gives separate reports for both modes. The offline HTML recomputes the assignments and replays the measurements in JavaScript. No server, native execution or audio device is required to view it.

## Reproduce

On x86-64 Linux, use Python 3.12, GCC, GNU Make, binutils and the Lua bootstrap prerequisites. Put the matching Soleil checkout next to this directory or set `SOLEIL_REPO`. The [input manifest](duet/inputs.json) pins both snapshots. The standalone kit includes the needed files and original Lua archive. The ordinary bootstrap uses curl if the archive is absent.

```sh
make test          # Nine model checks with Python's standard library
make reproduce     # Build, admit, execute and compare four files byte for byte
make lean          # Check the proof and both negative controls with Lean 4.19.0
make check         # All three targets above
make page-test     # Optional Playwright and Chromium checks
```

Set `CHROMIUM` to an explicit executable if needed. The native run needs a Linux system that supports Stella’s normal sealed runtime. A rejected build or unavailable runtime stops the experiment. No fallback is scored. New measurements go under `.build/repeat/`. The only portability change in Stella’s runtime replaces two absolute include paths with relative paths. The original verifier rules are unchanged.

This is a bounded, single-channel experiment with mock events. The results apply to the seven exact artifacts in the record. Earlier Soleil kernel objects, other scripts, live audio and the separate rozamystica preregistration are outside the claim.

[Implementation notes](duet/design.md)
