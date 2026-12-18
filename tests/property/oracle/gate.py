"""scripts/check.py on a copy of the repository with one change."""

#     files                           `<path>:<bytes>` each, under formal, evm and scripts
#     check                           `ok` or the error output of scripts/check.py
#     replace <path> <old> <new>      `caught` or `same`: scripts/check.py after replacing text.
#     replace <path> <old> <new> <count>
#     flip <path> <position> <bit>    `caught` or `same`: scripts/check.py after flipping a bit.
#     pythonopt                       `ok` or the error output of scripts/check.py under -O.
#
# The copy is made once, in a temporary directory, and every change is undone
# after the check is run.

import atexit
import os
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

REPLACEMENTS = {
    "caught": {
        "context in Spec": ("formal/Scheme/Spec.lean", '"leanXMSS:160-v1"', '"leanXMSS:160-v2"'),
        "message length in xmss.py": ("evm/xmss.py", "MSG_LEN = 40", "MSG_LEN = 41"),
        "N in scheme.py": ("scripts/scheme.py", "N = 20", "N = 21"),
        "N in asm": ("evm/asm/main.eas", "#define N = 20", "#define N = 21"),
        "FRAME_WORD in asm": ("evm/asm/main.eas", "2d7631", "2d7632"),
        "PUBLIC_KEY_BYTES in wrapper": ("evm/src/LeanXmss.sol", "PUBLIC_KEY_BYTES = 40;",
                                         "PUBLIC_KEY_BYTES = 41;"),
        "RUNTIME_CODEHASH in wrapper": ("evm/src/LeanXmss.sol", "RUNTIME_CODEHASH = 0x692c",
                                         "RUNTIME_CODEHASH = 0x693c"),
        "bytecode": ("evm/bytecode/leanxmss.hex", "3461038557", "3461038558"),
        "StatementsCheck.lean": ("formal/StatementsCheck.lean", "1142461300736", "1142461300737"),
        "verify in xmss.py": ("evm/xmss.py", "def verify(pk, m, sig):\n    if len(pk)",
                              "def verify(pk, m, sig):\n    return False\n    if len(pk)"),
    },
    "gap": {
        "TAG in xmss.py": ("evm/xmss.py", 'TAG = b"leanXMSS"', 'TAG = b"leanXmsS"'),
        "KEYS address type in xmss.py": ("evm/xmss.py",
            "CHAIN, WOTS_PK, TREE, WOTS_PRF, SURROGATE, KEYS = 0, 1, 2, 5, 8, 9",
            "CHAIN, WOTS_PK, TREE, WOTS_PRF, SURROGATE, KEYS = 0, 1, 2, 5, 8, 10"),
        "SURROGATE address type in xmss.py": ("evm/xmss.py",
            "CHAIN, WOTS_PK, TREE, WOTS_PRF, SURROGATE, KEYS = 0, 1, 2, 5, 8, 9",
            "CHAIN, WOTS_PK, TREE, WOTS_PRF, SURROGATE, KEYS = 0, 1, 2, 5, 7, 9"),
        "runtime bytes in README": ("README.md", "905 B", "906 B"),
    },
}


def run_check(extra=None):
    cmd = [sys.executable] + (extra or []) + ["-B", "-I", os.path.join("scripts", "check.py")]
    proc = subprocess.run(cmd, cwd=COPY, capture_output=True, text=True)
    out = (proc.stdout + proc.stderr).strip()
    if proc.returncode == 0:
        return "ok"
    return "caught " + " ".join(out.splitlines()[:2])


def mutate_replace(path, old, new):
    path = os.path.join(COPY, path)
    data = open(path, "rb").read()
    if old.encode() not in data:
        return "error text absent"
    changed = data.replace(old.encode(), new.encode(), 1)
    open(path, "wb").write(changed)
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
