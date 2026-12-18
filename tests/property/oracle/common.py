"""What the oracles share: the line protocol, native hashes, and a trace."""

import hashlib
import os
import sys

from Crypto.Hash import keccak

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
# The interpreter runs isolated, so the repository's modules are put here.
sys.path[:0] = [HERE, os.path.join(ROOT, "evm"), os.path.join(ROOT, "scripts")]

import scheme  # noqa: E402
import xmss  # noqa: E402

# The pure Python sponge of xmss.py as it wrote it.
PURE_KECCAK256 = xmss.keccak256
PURE_SHAKE256 = xmss.shake256
PURE_SPONGE = xmss.sponge
PURE_KECCAK_F = xmss.keccak_f

N, V, W, T, H = xmss.N, xmss.V, xmss.W, xmss.T, xmss.H
CACHED = scheme.CACHED
MSG_LEN, SIG = xmss.MSG_LEN, xmss.SIG
FRAME = xmss.FRAME


def keccak256(data):
    h = keccak.new(digest_bits=256)
    h.update(bytes(data))
    return h.digest()


def shake256(data, length):
    return hashlib.shake_256(bytes(data)).digest(length)


# xmss.py looks up these names at every call; its scheme runs on native hashes.
xmss.keccak256 = keccak256
xmss.shake256 = shake256


def unhex(word):
    return b"" if word == "-" else bytes.fromhex(word)


def tohex(data):
    return bytes(data).hex() if data else "-"


def adrs(typ, keypair=0, word2=0, word3=0):
    return (bytes(1) + bytes(8) + bytes([typ]) + keypair.to_bytes(4, "big")
            + word2.to_bytes(4, "big") + word3.to_bytes(4, "big"))


def ref_verify(pk, m, sig):
    """The verifier of Scheme/Spec.lean over Keccak-256, with its hash inputs."""
    hashes = []
    if len(pk) != 2 * N or len(m) != MSG_LEN or len(sig) != SIG:
        return False, hashes
    P, root = pk[:N], pk[N:]
    leaf_index = int.from_bytes(sig[:4], "big")
    R = sig[4:4 + N]
    hashes.append(R + P + root + FRAME + m + sig[:4])
    d = keccak256(hashes[-1])
    x = [d[i // 4] >> (6 - 2 * (i % 4)) & 3 for i in range(V)]
    if sum(x) != T:
        return False, hashes
    ends = []
    for i in range(V):
        value = sig[4 + N + i * N:4 + N + (i + 1) * N]
        for j in range(x[i], W - 1):
            hashes.append(P + adrs(0, leaf_index, i, j) + value)
            value = keccak256(hashes[-1])[:N]
        ends.append(value)
    hashes.append(P + adrs(1, leaf_index) + b"".join(ends))
    value = keccak256(hashes[-1])[:N]
    for z in range(H):
        sibling = sig[4 + N + V * N + z * N:4 + N + V * N + (z + 1) * N]
        if (leaf_index >> z) & 1 == 0:
            payload = value + sibling
        else:
            payload = sibling + value
        hashes.append(P + adrs(2, 0, z + 1, leaf_index >> (z + 1)) + payload)
        value = keccak256(hashes[-1])[:N]
    return value == root, hashes


def ref_hash_inputs(pk, m, sig):
    return ref_verify(pk, m, sig)[1]


def serve(answer):
    """Answer each line of the input with one line."""
    for line in sys.stdin:
        words = line.rstrip("\n").split("\t")
        try:
            out = answer(words)
        except Exception as error:  # A reference that refuses says so.
            text = f"{type(error).__name__} {error}".replace("\n", " ").replace("\t", " ")
            out = "error " + text
        sys.stdout.write(out + "\n")
        sys.stdout.flush()
