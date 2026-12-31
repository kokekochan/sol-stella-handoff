"""Bundle the lab as a portable document with no external requests."""
import argparse
import base64
import html
import json
from pathlib import Path

from model import check
from source import FIXTURE, SOL, reference

HERE = Path(__file__).resolve().parent


def b64(p):
    return base64.b64encode(p.read_bytes()).decode()


def bundle(out):
    data = json.loads((out / "observations.json").read_text())
    _, histories, digest = reference()
    check(digest == data["lua_output_sha256"], "reference observations changed")
    data["histories"] = histories
    fonts = SOL / "assets/fonts"
    text = (HERE / "index.html.in").read_text()
    for name, value in {
        "CSS": (HERE / "style.css").read_text(),
        "SCRIPT": (HERE / "app.js").read_text(),
        "FAVICON": b64(SOL / "assets/sun.svg"),
        "NEWS": b64(fonts / "newsreader.woff2"),
        "ITALIC": b64(fonts / "newsreader-it.woff2"),
        "DM": b64(fonts / "dm-sans.woff2"),
        "DATA": json.dumps(data, separators=(",", ":")).replace("<", "\\u003c"),
        "LUA": html.escape(FIXTURE.read_text()),
        "NATIVE": html.escape((out / "native.log").read_text()),
        "LEAN": html.escape((out / "Handoff.lean").read_text()),
        "LICENSE": html.escape("\n\n".join("\n".join(x.rstrip() for x in p.read_text().splitlines())
                                        for p in sorted(fonts.glob("*OFL.txt")))),
    }.items():
        key = "{{" + name + "}}"
        check(text.count(key) == 1, "template drift at " + name)
        text = text.replace(key, value)
    (out / "sol-stella.html").write_text(text)
    print("Bundled", len(text.encode()), "bytes")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("out", type=Path)
    bundle(cli.parse_args().out)
