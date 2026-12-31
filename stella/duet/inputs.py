"""Reproduce the two component snapshots even from a source-only archive."""
import hashlib
import json
import os
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SOL = Path(os.environ.get("SOLEIL_REPO", ROOT.parent / "soleil")).resolve()
LOCK = json.loads(Path(__file__).with_name("inputs.json").read_text())


def verify():
    count = 0
    for component, path in (("soleil", SOL), ("stella", ROOT)):
        for name, digest in LOCK[component]["sources"].items():
            file = path / name
            if not file.is_file() or hashlib.sha256(file.read_bytes()).hexdigest() != digest:
                raise ValueError(f"{file} differs from the specified {component} snapshot")
            count += 1
    return count


if __name__ == "__main__":
    print(f"Matched {verify()} component files")
