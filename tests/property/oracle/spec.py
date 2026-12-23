"""evm/xmss.py function by function, and the numbers of scripts/scheme.py."""

#     parameters                     name=value for each constant of xmss.py and scheme.py
#     costs                          name=value for each figure of scripts/scheme.py
#     be <width> <x>                 big-endian bytes
#     adrs <typ> <keypair> <word2> <word3>
#     th <P> <address> <x>
#     secrets <P> <S> <count> <address>
#     chunks <x> <size>
#     merkle <P> <first> <height> <leaves>   levels, `;` between, bytes by `,`
#     climb <P> <value> <e> <path>
#     chain <P> <e> <i> <value> <start> <stop>
#     digits <P> <root> <e> <m> <R>          Comma-separated digits.
#     wotssecrets <P> <S> <e>
#     wotspk <P> <S> <e>
#     wotspkfromsig <P> <root> <e> <m> <R> <values>
#     tree <P> <z> <j> <x>
#     keys <S> <first> <last>
#     randomizer <P> <root> <e> <m> <R0> <attempts>
#     prunedpath <seed> <first> <last> <e>   `<pk> <path>` of a pruned key
#     speckey <seed> <b>             `<P> <prf> <root> <levels>` of keygen at b
#     rangekey <seed> <first> <last>  `<P> <prf> <root>` of keygen_range
#     surrogatetree <P> <S> <b> <leaves>
#                                    The levels 0 to H above 2^b leaves, as
#                                    the specification keeps them.
#     spineclimb <P> <S> <z> <leaf> <lower>
#                                    The levels z to H above the node that
#                                    the leaf climbs to by z siblings.
#     keygencost <b>                 `<permutations> <hash calls>` of keygen
#     shortmessage <seed> <first> <last> <e> <limit> <nonce>
#                                    `<m> <attempts>`, a search within limit
#     signref <seed> <first> <last> <e> <m>  `<pk> <sig>` from xmss.sign
#     sign <seed> <first> <last> <e> <m>     `<pk> <sig>`; `none` when the search ends
#     signnaive <seed> <first> <last> <e> <m>  `<error type>` or `<pk> <sig>`
#     verify <pk> <m> <sig>          `<xmss bool> <reference bool>`
#     verifycalls <pk> <m> <sig>     `<bool> <keccak calls>`
#     vectors                        `<kind> <label> <pk> <m> <sig>` of formal/Tests/Spec.lean
#
# Bytes are in hexadecimal, `-` for none.  A list is joined by `,`, `.` is empty.

import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common  # noqa: E402
from common import scheme, xmss, tohex, unhex  # noqa: E402

N, V, W, T, H = xmss.N, xmss.V, xmss.W, xmss.T, xmss.H
MSG_LEN, SIG = xmss.MSG_LEN, xmss.SIG
CACHED = scheme.CACHED

TABLE = [sum((b >> (6 - 2 * j)) & 3 for j in range(4)) for b in range(256)]


def numbers(values):
    return ",".join(str(v) for v in values) or "."


def unnumbers(word):
    return [] if word == "." else [int(v) for v in word.split(",")]


def strings(values):
    return ",".join(tohex(v) for v in values) or "."


def levels_text(levels):
    return ";".join(strings(level) for level in levels)


def levels_of(word):
    if word == ".":
        return []
    out = []
    for level in word.split(";"):
        out.append([] if level == "." else [unhex(x) for x in level.split(",")])
    return out


KEYS = {}


def key_of(seed, first, last):
    name = (seed, first, last)
    if name not in KEYS:
        if len(KEYS) >= 64:
            KEYS.clear()
        KEYS[name] = xmss.keygen_range(seed, first, last)
    return KEYS[name]


def fast_sign(sk, e, m, skip=0, after=None):
    """xmss.sign, or the signature at the (skip+1)-th randomizer that fits:
    counted from R0, or from the one after the randomizer `after`."""
    S, P, prf, root, first, last, levels, surrogate = sk
    if len(m) != MSG_LEN or not (first <= e <= last):
        raise ValueError("sign arguments out of range")
    e4 = xmss.be32(e)
    R0 = int.from_bytes(common.keccak256(prf + P + common.FRAME + m + e4)[:N], "big")
    if after is not None:
        R0 = int.from_bytes(after, "big") + 1
    prefix = P + root + common.FRAME + m + e4
    R = None
    d = None
    hits = 0
    for c in range(xmss.ATTEMPTS):
        R = ((R0 + c) % 2 ** (8 * N)).to_bytes(N, "big")
        d = common.keccak256(R + prefix)
        if sum(TABLE[b] for b in d[:N]) == T:
            hits += 1
            if hits > skip:
                break
    else:
        return None
    x = [d[i // 4] >> (6 - 2 * (i % 4)) & 3 for i in range(V)]
    starts = xmss.wots_secrets(P, S, e)
    values = [xmss.chain(P, e, i, starts[i], 0, x[i]) for i in range(V)]
    path = []
    for z in range(H):
        at = (e >> z ^ 1) - (first >> z)
        if 0 <= at < len(levels[z]):
            path.append(levels[z][at])
        else:
            path.append(surrogate(z, e >> z ^ 1))
    return e.to_bytes(4, "big") + R + b"".join(values) + b"".join(path)


def spec_levels(sk, b):
    """The levels that the specification's key of `b` keeps: those from
    min(CACHED, b) up, a node and its surrogate from level b on, and the root
    alone at H."""
    S, P, prf, root, first, last, levels, surrogate = sk
    upper = [levels[z] if z < b else [levels[z][0], surrogate(z, 1)]
             for z in range(min(CACHED, b), H)]
    return upper + [[root]]


def surrogate_of(P, S):
    """The surrogate of a node, as the function inside xmss.keygen_range."""
    return lambda z, j: xmss.secrets(
        P, S, 1, xmss.adrs(xmss.SURROGATE, 0, z, j))[0]


def surrogate_tree(P, S, b, leaves):
    """xmss.merkle above 2^b leaves, to the root, the subtrees beside them
    surrogates: its levels in the form of the specification, which from level
    b on has the node at 0 and the surrogate at 1."""
    surrogate = surrogate_of(P, S)
    levels = xmss.merkle(P, 0, leaves, H, surrogate)
    return [levels[z] if z < b else [levels[z][0], surrogate(z, 1)]
            for z in range(H)] + [levels[H]]


def spine_climb(P, S, z, leaf, lower):
    """The levels z to H that xmss.climb gives above leaf 0: `lower` are its z
    siblings up to the node at 0 of level z, and the siblings from there on
    are the surrogates.  The node of a level is the climb by the siblings
    below it."""
    surrogate = surrogate_of(P, S)
    upper = [surrogate(k, 1) for k in range(z, H)]
    nodes = [xmss.climb(P, leaf, 0, (lower + upper)[:k])
             for k in range(z, H + 1)]
    return [[n, s] for n, s in zip(nodes, upper)] + [[nodes[-1]]]


def short_message(sk, e, limit, nonce):
    """A message whose search for a randomizer ends within `limit` attempts,
    and the attempts it takes.  A search takes 84,000 attempts on average,
    which the specification over Keccak-f[1600] runs in ten seconds."""
    S, P, prf, root, first, last, levels, surrogate = sk
    e4 = xmss.be32(e)
    for k in range(nonce, nonce + 2 ** 24):
        tail = k.to_bytes(8, "big")
        m = common.keccak256(tail) + tail
        R0 = int.from_bytes(
            common.keccak256(prf + P + common.FRAME + m + e4)[:N], "big")
        prefix = P + root + common.FRAME + m + e4
        for c in range(limit):
            R = ((R0 + c) % 2 ** (8 * N)).to_bytes(N, "big")
            d = common.keccak256(R + prefix)
            if sum(TABLE[b] for b in d[:N]) == T:
                return m, c + 1
    raise ValueError("no message has a short search")


def parameters():
    out = []
    for name in ["N", "V", "W", "T", "H", "CACHED", "MSG_LEN", "SIG", "ATTEMPTS"]:
        out.append((name, getattr(scheme, {"V": "CHAINS", "W": "CHAIN_LENGTH", "T": "TARGET_SUM",
                                           "MSG_LEN": "MESSAGE", "H": "H", "N": "N", "CACHED": "CACHED",
                                           "SIG": "SIZE", "ATTEMPTS": "ATTEMPTS"}[name])))
    out.append(("TAG", tohex(xmss.TAG)))
    out.append(("CONTEXT", tohex(xmss.CONTEXT)))
    out.append(("FRAME", tohex(xmss.FRAME)))
    out.append(("BITS", scheme.BITS))
    for name in ["CHAIN", "WOTS_PK", "TREE", "WOTS_PRF", "SURROGATE", "KEYS"]:
        out.append((name, getattr(xmss, name)))
    return "\t".join(f"{k}={tohex(v) if isinstance(v, bytes) else v}" for k, v in out)


def costs():
    vals = [
        ("BITS", scheme.BITS), ("KEYGEN", scheme.keygen()), ("KEYGEN_CALLS", scheme.keygen_calls()),
        ("VERIFY", scheme.VERIFY), ("VERIFY_CALLS", scheme.VERIFY_CALLS),
        ("SIGN_FIXED", scheme.SIGN_FIXED), ("SIGN_WITHIN", scheme.sign_within(160)),
        ("SIGN_WORST", scheme.sign_worst()), ("CALLDATA", scheme.CALLDATA),
        ("PUBLIC_KEY", scheme.PUBLIC_KEY), ("SIZE", scheme.SIZE), ("FRAME", scheme.FRAME),
        ("WOTS_KEY", scheme.WOTS_KEY), ("SECRETS", scheme.SECRETS), ("STEP", scheme.STEP),
        ("LEAF", scheme.LEAF), ("NODE", scheme.NODE), ("DIGEST", scheme.DIGEST),
        ("RANDOMIZER", scheme.RANDOMIZER), ("VERIFY_STEPS", scheme.VERIFY_STEPS),
    ]
    return "\t".join(f"{k}={v}" for k, v in vals)


def vectors():
    text = open(os.path.join(common.ROOT, "formal", "Tests", "Spec.lean")).read()
    out = []
    msg = bytes(range(0x21, 0x21 + 40))
    for name in ["low", "high", "mid"]:
        pk_m = re.search(rf'def {name}PublicKey : Bytes := hex "([0-9a-f]+)"', text)
        sig_m = re.search(rf'def {name}Signature : Bytes := hex \((.*?)\)\n', text, re.S)
        if not pk_m or not sig_m:
            continue
        pk = bytes.fromhex(pk_m.group(1))
        sig = bytes.fromhex("".join(re.findall(r'"([0-9a-f]+)"', sig_m.group(1))))
        out.append(("vector", name, pk, msg, sig))
    return out


def codeword_search(P, root, e, m, R0, attempts):
    e4 = xmss.be32(e)
    prefix = P + root + common.FRAME + m + e4
    for c in range(attempts):
        R = ((R0 + c) % 2 ** (8 * N)).to_bytes(N, "big")
        d = common.keccak256(R + prefix)
        if sum(TABLE[b] for b in d[:N]) == T:
            x = [d[i // 4] >> (6 - 2 * (i % 4)) & 3 for i in range(V)]
            return tohex(R) + "\t" + numbers(x)
    return "none"


def answer(words):
    match words:
        case ["parameters"]:
            return parameters()
        case ["costs"]:
            return costs()
        case ["vectorcount"]:
            return str(len(vectors()))
        case ["vector", i]:
            kind, name, pk, m, sig = vectors()[int(i)]
            return "\t".join([kind, name, tohex(pk), tohex(m), tohex(sig)])
        case ["optimized"]:
            code = """import sys, hashlib
sys.path[:0] = [@ROOT@]
from Crypto.Hash import keccak
import xmss
def K(b):
    h = keccak.new(digest_bits=256); h.update(bytes(b)); return h.digest()
xmss.keccak256 = K
xmss.shake256 = lambda b, n: hashlib.shake_256(bytes(b)).digest(n)
bad = []
try:
    xmss.keygen_range(bytes(31), 0, 0)
    bad.append('a 31-byte seed')
except Exception:
    pass
pk, sk = xmss.keygen_range(bytes(32), 0, 0)
try:
    sig = xmss.sign(sk, 0, bytes(39))
    bad.append('a 39-byte message (verify gives %s)' % xmss.verify(pk, bytes(39), sig))
except Exception:
    pass
try:
    sig = xmss.sign(sk, 5, bytes(40))
    bad.append('leaf 5 of a one-leaf key (verify gives %s)' % xmss.verify(pk, bytes(40), sig))
except Exception:
    pass
print('refused' if not bad else 'accepted ' + ', '.join(bad))
""".replace("@ROOT@", repr(os.path.join(common.ROOT, "evm")))
            proc = subprocess.run([sys.executable, "-O", "-I", "-c", code],
                                  capture_output=True, text=True)
            return (proc.stdout or proc.stderr).strip().replace("\n", " ")
        case ["signchunkszero", x]:
            # `chunks` with size 0, which the specification accepts.
            try:
                return strings(xmss.chunks(unhex(x), 0))
            except Exception as error:
                return "error " + type(error).__name__
        case ["adrsout", typ, keypair, word2, word3]:
            try:
                return tohex(xmss.adrs(int(typ), int(keypair), int(word2), int(word3)))
            except Exception as error:
                return "error " + type(error).__name__
        case ["be", width, x]:
            width, x = int(width), int(x)
            if x >= 256 ** width:
                return "error OverflowError"
            return tohex(x.to_bytes(width, "big"))
        case ["adrs", typ, keypair, word2, word3]:
            return tohex(xmss.adrs(int(typ), int(keypair), int(word2), int(word3)))
        case ["th", P, address, x]:
            return tohex(xmss.th(unhex(P), unhex(address), unhex(x)))
        case ["secrets", P, S, count, address]:
            return strings(xmss.secrets(unhex(P), unhex(S), int(count), unhex(address)))
        case ["chunks", x, size]:
            return strings(xmss.chunks(unhex(x), int(size)))
        case ["merkle", P, first, height, leaves]:
            P, first, height = unhex(P), int(first), int(height)
            leaves = unhexList_strict(leaves)
            levels = xmss.merkle(P, first, leaves, height, lambda z, j: b"")
            return levels_text(levels)
        case ["climb", P, value, e, path]:
            path = unhexList_strict(path)
            return tohex(xmss.climb(unhex(P), unhex(value), int(e), path))
        case ["chain", P, e, i, value, start, stop]:
            return tohex(xmss.chain(unhex(P), int(e), int(i), unhex(value), int(start), int(stop)))
        case ["digits", P, root, e, m, R]:
            return numbers(xmss.digits(unhex(P), unhex(root), int(e), unhex(m), unhex(R)))
        case ["wotssecrets", P, S, e]:
            return strings(xmss.wots_secrets(unhex(P), unhex(S), int(e)))
        case ["wotspk", P, S, e]:
            return tohex(xmss.wots_pk(unhex(P), unhex(S), int(e)))
        case ["wotspkfromsig", P, root, e, m, R, values]:
            vals = xmss.chunks(unhex(values), N)
            out = xmss.wots_pk_from_sig(unhex(P), unhex(root), int(e), unhex(m), unhex(R), vals)
            return "none" if out is None else tohex(out)
        case ["tree", P, z, j, x]:
            return tohex(xmss.node(unhex(P), int(z), int(j), unhex(x)))
        case ["keys", S, first, last]:
            P, prf = xmss.keys(unhex(S), int(first), int(last))
            return tohex(P) + "\t" + tohex(prf)
        case ["randomizer", P, root, e, m, R0, attempts]:
            return codeword_search(unhex(P), unhex(root), int(e), unhex(m), int(R0), int(attempts))
        case ["prunedpath", seed, first, last, e]:
            pk, sk = key_of(unhex(seed), int(first), int(last))
            S, P, prf, root, first, last, levels, surrogate = sk
            e = int(e)
            path = []
            for z in range(H):
                at = (e >> z ^ 1) - (first >> z)
                if 0 <= at < len(levels[z]):
                    path.append(levels[z][at])
                else:
                    path.append(surrogate(z, e >> z ^ 1))
            return tohex(pk) + "\t" + strings(path)
        case ["speckey", seed, b]:
            b = int(b)
            pk, sk = key_of(unhex(seed), 0, 2 ** b - 1)
            S, P, prf, root = sk[:4]
            return "\t".join([tohex(P), tohex(prf), tohex(root),
                              levels_text(spec_levels(sk, b))])
        case ["rangekey", seed, first, last]:
            pk, sk = key_of(unhex(seed), int(first), int(last))
            return "\t".join(map(tohex, sk[1:4]))
        case ["surrogatetree", P, S, b, leaves]:
            return levels_text(surrogate_tree(
                unhex(P), unhex(S), int(b), unhexList_strict(leaves)))
        case ["spineclimb", P, S, z, leaf, lower]:
            return levels_text(spine_climb(
                unhex(P), unhex(S), int(z), unhex(leaf),
                unhexList_strict(lower)))
        case ["keygencost", b]:
            return f"{scheme.keygen(int(b))}\t{scheme.keygen_calls(int(b))}"
        case ["shortmessage", seed, first, last, e, limit, nonce]:
            pk, sk = key_of(unhex(seed), int(first), int(last))
            m, attempts = short_message(sk, int(e), int(limit), int(nonce))
            return tohex(m) + "\t" + str(attempts)
        case ["signref", seed, first, last, e, m]:
            pk, sk = key_of(unhex(seed), int(first), int(last))
            sig = xmss.sign(sk, int(e), unhex(m))
            return "none" if sig is None else tohex(pk) + "\t" + tohex(sig)
        case ["sign", seed, first, last, e, m]:
            pk, sk = key_of(unhex(seed), int(first), int(last))
            sig = fast_sign(sk, int(e), unhex(m))
            return "none" if sig is None else tohex(pk) + "\t" + tohex(sig)
        case ["resign", seed, first, last, e, m, skip]:
            pk, sk = key_of(unhex(seed), int(first), int(last))
            sig = fast_sign(sk, int(e), unhex(m), int(skip))
            return "none" if sig is None else tohex(pk) + "\t" + tohex(sig)
        case ["rootsign", seed, first, last, e, m, bit]:
            pk, sk = key_of(unhex(seed), int(first), int(last))
            S, P, prf, root, first, last, levels, surrogate = sk
            other = bytearray(root)
            bit = int(bit)
            other[bit // 8] ^= 1 << (bit % 8)
            other = bytes(other)
            sig = fast_sign((S, P, prf, other, first, last, levels, surrogate), int(e), unhex(m))
            return "none" if sig is None else tohex(P + other) + "\t" + tohex(sig)
        case ["signnaive", seed, e, m]:
            pk, sk = key_of(unhex(seed), int(e), int(e))
            try:
                sig = xmss.sign(sk, int(e), unhex(m))
                return "none" if sig is None else tohex(pk) + "\t" + tohex(sig)
            except Exception as error:
                return "error " + type(error).__name__
        case ["verify", pk, m, sig]:
            pk, m, sig = unhex(pk), unhex(m), unhex(sig)
            a = xmss.verify(pk, m, sig)
            b = common.ref_verify(pk, m, sig)[0]
            return f"{str(a).lower()}\t{str(b).lower()}"
        case ["verifycalls", pk, m, sig]:
            pk, m, sig = unhex(pk), unhex(m), unhex(sig)
            a, hashes = common.ref_verify(pk, m, sig)
            return f"{str(a).lower()}\t{len(hashes)}"
    return "error unknown command"


def unhexList_strict(word):
    if word == ".":
        return []
    return [unhex(x) for x in word.split(",")]


if __name__ == "__main__":
    common.serve(answer)
