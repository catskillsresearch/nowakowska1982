#!/usr/bin/env python3
"""Check that the Lean listings in the Hexagon package match the registered Lean source.

Registered source: Palomar PALOMAR-2026-11-15-000006 pins commit
dc5a32bf960fbd23e74fbdfae9e7cb288f1cd59b of catskillsresearch/nowakowska1982.

For every lstlisting in the generated nowakowska1982.tex this script checks that

  * a module listing equals the registered .lean file verbatim, except that the
    leading ``/- Copyright ... -/`` header is dropped by the generator; long
    modules may be split into consecutive chunks;
  * an excerpt listing has every line verbatim in some registered .lean file,
    in order; a narrative sketch that is not part of the library must instead be
    verbatim from the note that quotes it, and is reported as such;
  * every non-ASCII character in every listing has a ``literate`` mapping in the
    leanbox style, so pdfLaTeX prints it.

Usage: python3 scripts/check_hexagon_listings.py [path/to/nowakowska1982.tex | zip]
Default: nowakowska1982-hexagon.zip at the repo root.
"""
from __future__ import annotations

import re
import subprocess
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REGISTERED = "dc5a32bf960fbd23e74fbdfae9e7cb288f1cd59b"
MAIN = "nowakowska1982.tex"
NOTE = "Actions/Attainability/Conflicts_decide_note.txt"

LISTING_RE = re.compile(
    r"\\begin\{lstlisting\}(?:\[[^\]]*\])?\n(.*?)\n\\end\{lstlisting\}", re.S
)


def git_show(path: str) -> str:
    return subprocess.check_output(["git", "show", f"{REGISTERED}:{path}"], cwd=ROOT).decode("utf-8")


def registered_lean_files() -> dict[str, str]:
    names = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", REGISTERED], cwd=ROOT, text=True
    ).split()
    return {p: git_show(p) for p in names if p.endswith(".lean")}


def strip_copyright(code: str) -> str:
    text = code.lstrip("\n")
    if not text.startswith("/-"):
        return code
    end = text.find("-/")
    if end == -1 or "Copyright" not in text[: end + 2]:
        return code
    return text[end + 2 :].lstrip("\n")


def lines_of(text: str) -> list[str]:
    ls = text.split("\n")
    if ls and ls[-1] == "":
        ls = ls[:-1]
    return ls


def literate_chars(tex: str) -> set[str]:
    start = tex.find("\\lstdefinestyle{leanbox}")
    end = tex.find("\\lstset{style=leanbox}", start)
    if start < 0 or end < 0:
        sys.exit("leanbox style not found in tex")
    chars: set[str] = set()
    for key in re.findall(r"\{([^}]+)\}\{\{", tex[start:end]):
        chars.update(key)
    return chars


def load_tex(arg: str | None) -> str:
    path = Path(arg) if arg else ROOT / "nowakowska1982-hexagon.zip"
    if path.suffix == ".zip":
        with zipfile.ZipFile(path) as z:
            return z.read(MAIN).decode("utf-8")
    return path.read_text(encoding="utf-8")


def is_subsequence(small: list[str], big: list[str]) -> bool:
    it = iter(big)
    return all(any(x == y for y in it) for x in small)


def main() -> int:
    tex = load_tex(sys.argv[1] if len(sys.argv) > 1 else None)
    listings = LISTING_RE.findall(tex)
    files = registered_lean_files()
    expected = {p: lines_of(strip_copyright(t).rstrip("\n")) for p, t in files.items()}
    note = git_show(NOTE)
    note_fences = [
        lines_of(b) for b in re.findall(r"^```lean\n(.*?)\n```", note, re.M | re.S)
    ]

    errors: list[str] = []
    modules = excerpts = narrative = 0
    covered: set[str] = set()
    pending: tuple[str, int] | None = None

    for i, body in enumerate(listings, 1):
        ls = lines_of(body)
        if pending is not None:
            p, k = pending
            exp = expected[p]
            if exp[k : k + len(ls)] == ls:
                print(f"listing {i}: continuation of {p} (lines {k + 1}-{k + len(ls)})")
                pending = (p, k + len(ls)) if k + len(ls) < len(exp) else None
                modules += 1
                continue
            errors.append(f"listing {i}: expected continuation of {p}")
            pending = None
        hit = [p for p, exp in expected.items() if exp == ls]
        if hit:
            modules += 1
            covered.update(hit)
            print(f"listing {i}: verbatim {hit[0]} ({len(ls)} lines)")
            continue
        prefix = [p for p, exp in expected.items() if len(ls) < len(exp) and exp[: len(ls)] == ls]
        if prefix:
            modules += 1
            covered.update(prefix)
            pending = (prefix[0], len(ls))
            print(f"listing {i}: first chunk of {prefix[0]} (lines 1-{len(ls)})")
            continue
        sub = [p for p, t in files.items() if is_subsequence(ls, lines_of(t))]
        if sub:
            excerpts += 1
            print(f"listing {i}: excerpt, every line verbatim and in order in {sub[0]}")
            continue
        if ls in note_fences:
            narrative += 1
            in_lib = sum(1 for l in ls if any(l in lines_of(t) for t in files.values()))
            print(
                f"listing {i}: narrative sketch quoted verbatim from {NOTE}; "
                f"{in_lib}/{len(ls)} of its lines occur in the registered library"
            )
            continue
        errors.append(f"listing {i}: does not match the registered Lean source")

    if pending is not None:
        errors.append(f"unterminated chunk of {pending[0]}")

    allowed = literate_chars(tex)
    unmapped: dict[str, int] = {}
    for body in listings:
        for ch in body:
            if ord(ch) > 127 and ch not in allowed:
                unmapped[ch] = unmapped.get(ch, 0) + 1
    if unmapped:
        errors.append(
            "unmapped non-ASCII characters in listings: "
            + ", ".join(f"{c!r} U+{ord(c):04X} x{n}" for c, n in sorted(unmapped.items()))
        )
    nonascii = sorted({ch for b in listings for ch in b if ord(ch) > 127})
    print(f"non-ASCII characters in listings ({len(nonascii)}): {''.join(nonascii)}")
    for sym in "\u2260\u2209\u03c0\u211d\u00ac":
        n = sum(b.count(sym) for b in listings)
        print(f"  {sym} U+{ord(sym):04X}: {n} occurrences in listings")

    lib = sorted(p for p in files if p.startswith("Actions/"))
    missing = [p for p in lib if p not in covered]
    print(
        f"{len(listings)} listings: {modules} module listings/chunks covering "
        f"{len(covered)} registered files, {excerpts} excerpts, {narrative} narrative sketches"
    )
    if missing:
        print(f"registered Actions/*.lean files not printed as module listings: {missing}")
    if errors:
        print("FAIL")
        for e in errors:
            print("  " + e)
        return 1
    print("OK: every listing matches the registered Lean source and every character is mapped")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
