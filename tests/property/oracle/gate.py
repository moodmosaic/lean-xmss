"""scripts/check.py on a copy of the repository with one change."""

#     files                           `<path>:<bytes>` each, under formal, evm and scripts
#     check                           `ok` or the error output of scripts/check.py
#     replace <path> <old> <new>      `caught` or `same`: scripts/check.py after replacing text.
#     replace <path> <old> <new> <count>
#     flip <path> <position> <bit>    `caught` or `same`: scripts/check.py after flipping a bit.
#     pythonopt                       `ok` or the error output of scripts/check.py under -O.
#     mutationnames                   `<kind>:<name>` of each change below.
#     mutate <name>                   `caught` or `same`, after that change.
#     absent                          The changes that find no text, or `-`.
#     figurenames                     `<kind>:<name>` of each figure below.
#     figure <name>                   `<figure> <bytes>`: what a README says
#                                     and how long the file is.
#
# The copy is made once, in a temporary directory, and every change is undone
# after the check is run.

import atexit
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
SKIP = {".git", ".lake", "out", "cache", "__pycache__", "tests", ".venv"}
COPY = tempfile.mkdtemp(prefix="leanxmss-gate-")
atexit.register(shutil.rmtree, COPY, ignore_errors=True)
for name in ("formal", "scripts", "evm"):
    shutil.copytree(os.path.join(ROOT, name), os.path.join(COPY, name),
                    ignore=lambda _, names: SKIP & set(names), symlinks=True)
for name in ("README.md",):
    shutil.copy2(os.path.join(ROOT, name), os.path.join(COPY, name))


# A figure is a path, a pattern whose group is a number of bytes, and the
# file of hex digits that it counts.
FIGURES = {
    "held": {
        "runtime length in README.md": (
            "README.md", r"EVM runtime +\| ([0-9,]+) B", "leanxmss.hex"),
        "initcode length in README.md": (
            "README.md", r"\(([0-9,]+) B initcode", "leanxmss_initcode.hex"),
        "runtime length in evm/README.md": (
            "evm/README.md", r"runtime bytecode \(`([0-9,]+)` bytes",
            "leanxmss.hex"),
    },
    "stale": {
        "initcode length in evm/README.md": (
            "evm/README.md", r"Creation bytecode \(`([0-9,]+)` bytes",
            "leanxmss_initcode.hex"),
    },
}


def figure_of(path, pattern, name):
    """The figure that a README gives and the bytes of the file, or none."""
    found = re.search(pattern, open(os.path.join(COPY, path)).read())
    code = open(os.path.join(COPY, "evm", "bytecode", name)).read().strip()
    if found is None:
        return None
    return found.group(1).replace(",", ""), str(len(bytes.fromhex(code)))


def bump(match):
    """The matched text with its last digit changed."""
    text = match.group(0)
    return text[:-1] + ("1" if text[-1] == "0" else "0")


# A change is a path, a pattern and what replaces its first match.  The
# patterns name what is changed and not its value, so a new bytecode or a new
# figure needs no edit here.
ADDRESS_TYPES = ("CHAIN, WOTS_PK, TREE, WOTS_PRF, SURROGATE, KEYS = "
                 "0, 1, 2, 5, ")
REPLACEMENTS = {
    "caught": {
        "context in Spec": ("formal/Scheme/Spec.lean", r'"leanXMSS:160-v1"',
                            '"leanXMSS:160-v2"'),
        "message length in xmss.py": ("evm/xmss.py", r"MSG_LEN = 40",
                                      "MSG_LEN = 41"),
        "N in scheme.py": ("scripts/scheme.py", r"N = 20", "N = 21"),
        "N in asm": ("evm/asm/main.eas", r"#define N = 20", "#define N = 21"),
        "FRAME_WORD in asm": ("evm/asm/main.eas", r"2d7631", "2d7632"),
        "PUBLIC_KEY_BYTES in wrapper": (
            "evm/src/LeanXmss.sol", r"PUBLIC_KEY_BYTES = 40;",
            "PUBLIC_KEY_BYTES = 41;"),
        "RUNTIME_CODEHASH in wrapper": (
            "evm/src/LeanXmss.sol", r"RUNTIME_CODEHASH = 0x[0-9a-f]", bump),
        "bytecode": ("evm/bytecode/leanxmss.hex", r"^[0-9a-f]{2}", bump),
        "initcode": ("evm/bytecode/leanxmss_initcode.hex", r"^[0-9a-f]{2}",
                     bump),
        "StatementsCheck.lean": ("formal/StatementsCheck.lean",
                                 r"\(266 \* 2 \^", "(267 * 2 ^"),
        "verify in xmss.py": (
            "evm/xmss.py", r"def verify\(pk, m, sig\):\n    if len\(pk\)",
            "def verify(pk, m, sig):\n    return False\n    if len(pk)"),
        "theorem names in comparator.json": (
            "formal/comparator.json", r'"leanXMSS\.correctness"',
            '"leanXMSS.correctnesses"'),
        "headline theorem in AxiomsCheck.lean": (
            "formal/AxiomsCheck.lean", r"#print axioms leanXMSS\.signingCost",
            "#print axioms leanXMSS.signingCosts"),
        "theorem in Challenge.lean": (
            "formal/Challenge.lean", r"^theorem correctness\b",
            "theorem correctnesses"),
        "skipKernelTC in lakefile.toml": (
            "formal/lakefile.toml", r"\A", "# skipKernelTC\n"),
        "skipKernelTC in a Lean file": (
            "formal/Scheme/Keccak.lean", r"\Z", "\n-- skipKernelTC\n"),
    },
    "gap": {
        "TAG in xmss.py": ("evm/xmss.py", r'TAG = b"leanXMSS"',
                           'TAG = b"leanXmsS"'),
        "KEYS address type in xmss.py": (
            "evm/xmss.py", re.escape(ADDRESS_TYPES + "8, 9"),
            ADDRESS_TYPES + "8, 10"),
        "SURROGATE address type in xmss.py": (
            "evm/xmss.py", re.escape(ADDRESS_TYPES + "8, 9"),
            ADDRESS_TYPES + "7, 9"),
        "WOTS_PRF address type in xmss.py": (
            "evm/xmss.py", re.escape(ADDRESS_TYPES + "8, 9"),
            ADDRESS_TYPES.replace("5, ", "6, ") + "8, 9"),
        "the input of R0 in xmss.py": (
            "evm/xmss.py", re.escape("keccak256(prf + P + FRAME"),
            "keccak256(P + prf + FRAME"),
        "runtime bytes in README": (
            "README.md", r"EVM runtime +\| [0-9,]+[0-9]", bump),
    },
}


def run_check(extra=None):
    cmd = [sys.executable] + (extra or []) + ["-B", "-I", os.path.join("scripts", "check.py")]
    proc = subprocess.run(cmd, cwd=COPY, capture_output=True, text=True)
    out = (proc.stdout + proc.stderr).strip()
    if proc.returncode == 0:
        return "ok"
    return "caught " + " ".join(out.splitlines()[:2])


def change_of(path, pattern, new):
    """The bytes of a file and those with the first match replaced, or none."""
    data = open(os.path.join(COPY, path), "rb").read()
    text = data.decode()
    out, count = re.subn(pattern, new, text, count=1, flags=re.M)
    return data, (out.encode() if count and out != text else None)


def mutate_replace(path, pattern, new):
    data, out = change_of(path, pattern, new)
    if out is None:
        return "error text absent"
    path = os.path.join(COPY, path)
    open(path, "wb").write(out)
    try:
        return "same" if run_check() == "ok" else "caught"
    finally:
        open(path, "wb").write(data)


def answer(words):
    match words:
        case ["files"]:
            out = []
            for folder in ("formal", "evm", "scripts"):
                for root, _, names in os.walk(os.path.join(COPY, folder)):
                    for name in sorted(names):
                        path = os.path.join(root, name)
                        out.append(f"{os.path.relpath(path, COPY)}:{os.path.getsize(path)}")
            return "\t".join(sorted(out))
        case ["check"]:
            return run_check()
        case ["pythonopt"]:
            return run_check(["-O"])
        case ["mutationnames"]:
            return "\t".join(f"{kind}:{name}" for kind, items in REPLACEMENTS.items() for name in items)
        case ["absent"]:
            # The changes whose pattern this tree no longer holds.
            names = [name for items in REPLACEMENTS.values()
                     for name, change in items.items()
                     if change_of(*change)[1] is None]
            names += [name for items in FIGURES.values()
                      for name, figure in items.items()
                      if figure_of(*figure) is None]
            return ", ".join(names) or "-"
        case ["figurenames"]:
            return "\t".join(f"{kind}:{name}"
                             for kind, items in FIGURES.items()
                             for name in items)
        case ["figure", name]:
            for items in FIGURES.values():
                if name in items:
                    return "\t".join(figure_of(*items[name]))
            return "error unknown figure"
        case ["mutate", name]:
            for kind, items in REPLACEMENTS.items():
                if name in items:
                    path, old, new = items[name]
                    return mutate_replace(path, old, new)
            return "error unknown mutation"
        case ["replace", path, old, new]:
            path = os.path.join(COPY, path)
            data = open(path, "rb").read()
            old_b, new_b = old.encode(), new.encode()
            if bytes(old_b) not in data:
                return "error text absent"
            changed = data.replace(old_b, new_b, 1)
            open(path, "wb").write(changed)
            try:
                return "same" if run_check() == "ok" else "caught"
            finally:
                open(path, "wb").write(data)
        case ["flip", path, position, bit]:
            path = os.path.join(COPY, path)
            data = bytearray(open(path, "rb").read())
            other = bytearray(data)
            other[int(position)] ^= 1 << int(bit)
            open(path, "wb").write(other)
            try:
                return "same" if run_check() == "ok" else "caught"
            finally:
                open(path, "wb").write(data)
    return "error unknown command"


if __name__ == "__main__":
    common = None
    for line in sys.stdin:
        try:
            out = answer(line.rstrip("\n").split("\t"))
        except Exception as error:
            out = f"error {type(error).__name__} {error}".replace("\n", " ").replace("\t", " ")
        sys.stdout.write(out + "\n")
        sys.stdout.flush()
