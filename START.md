# Sol & Stella

Replay kit · 21 December 2026

[Open the interactive story](stella/duet/results/sol-stella.html) · [See the results](stella/README.md) · [Inspect the Lean proof](stella/duet/results/Handoff.lean)

Extract the kit first. The HTML works offline. Try **A → B** with **On** twice. Change the second call to **Off**. Then choose **X**. Stella admitted the 22-byte control under the native contract, but Sol could find no assignment of its storage codes that preserved the required writes.

This is a minimal snapshot of the two projects for the experiment. The additional file under `soleil/.build/` is the original Lua 5.5.1 source archive. The source inputs are listed in [inputs.json](stella/duet/inputs.json).

## Check the evidence

On Linux x86-64 with Python 3.12, GCC, GNU Make, binutils and the usual C development headers, the native run works offline. Use a host that supports Stella’s sealed runtime. The standard library tests can also run without the native build.

```sh
sha256sum --check CHECKSUMS.sha256
cd stella
make test
make reproduce
```

With Lean 4.19.0 on PATH, `make lean` checks the proof and both negative controls. With Python Playwright and Chromium installed, `make page-test` tests the interactive replay. The combined command `make check` runs the model tests, native reproduction and proof checks. It leaves the original recorded files in place.

