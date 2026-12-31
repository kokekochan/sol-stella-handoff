"""Check the replay theorem, then require rejection of two independent recording errors."""

from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
SOURCE = HERE / "results/Handoff.lean"


def main():
    report = subprocess.run(["lean", "-DwarningAsError=true", SOURCE], text=True,
                            check=True, timeout=90, stdout=subprocess.PIPE)
    print(report.stdout, end="")
    if "sorryAx" in report.stdout:
        raise RuntimeError("unproved statement")
    original = SOURCE.read_text()
    changes = [
        ("extra write", "rows", "[0, 27, 8, 3, 8, 27]", "[8, 27, 8, 3, 8, 27]"),
        ("wrong mapping", "maps", "[1, 0, 2]", "[0, 1, 2]"),
    ]
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "Changed.lean"
        for name, field, before, after in changes:
            line, = [s for s in original.splitlines() if s.startswith("def "+field+" ")]
            if line.count(before) != 1:
                raise RuntimeError("control does not identify a unique row")
            path.write_text(original.replace(line, line.replace(before, after)))
            r = subprocess.run(["lean", path], capture_output=True, timeout=90, text=True)
            if r.returncode == 0 or "decide" not in r.stdout or "is false" not in r.stdout or "step v (encode v s)" not in r.stdout:
                raise RuntimeError(f"unexpected control verdict for {name}: {(r.stdout+r.stderr)[:500]}")
            print(f"Intentional {name} rejected")


if __name__ == "__main__":
    main()
