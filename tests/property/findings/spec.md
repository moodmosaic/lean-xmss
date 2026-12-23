# What the specification driver found

`spec-property` holds each function of `formal/Scheme/Spec.lean`, run over
`Keccak.keccakF1600`, to `evm/xmss.py` on native hashes, and to the numbers of
`scripts/scheme.py`.

At 100 cases per property it also checks:

- `be` and `toNat` at widths 0 to 40, including numbers past their width;
- `adrs` at each field, within and past its bytes;
- `th`, `treeNode`, `secrets`, `wotsSecrets`, `wotsPk`, `chain`, `digits`;
- `merkle` at heights 0 to 8 on aligned forests, at the first leaf indices
  and at the last ones below `2^32`, and `climb` on paths of up to 34
  siblings;
- key derivation (`keys`) at any 32-bit range and seed length 0 to 64;
- the first call of `keygen` at any `b`, 0, 31 and 32 among them, against
  `keys(S, 0, 2^b - 1)`;
- `merkle` above `2^b` drawn leaves and `spine` from its top, to the root,
  for `b` from 0 to 8, against `xmss.merkle` with the surrogates;
- `spine` from any level, 0, 31 and 32 among them, against `xmss.climb`;
- `keygen` at `b` from 0 to 6 against `keygen_range(S, 0, 2^b - 1)`, with its
  surrogates, its permutations and its hash calls, and `sign` with that key
  at its first leaf, its last or any other against `xmss.sign`, byte for
  byte;
- the randomizer search from any start and 0 to 20 attempts, including the
  wrap at `2^160 - 5` with a message whose digest at `R = 0` is a codeword;
- the three vectors of `formal/Tests/Spec.lean`, every mutation field, and
  wrong lengths of a key, message and signature;
- `wotsPkFromSig` on exact and arbitrary value strings;
- that `sign` refuses a wrong message length, or a leaf index from `2^b` on,
  before hashing, for every `b`;
- the permutation calls of each function against `scripts/scheme.py`.

All of these agree on every valid domain.  Four edges of the Python reference
and two gaps of the consistency check do not.

The six findings were first recorded against upstream `82b7ec6`.  Each was
checked again on `85ea0cc`, 21 commits later: none is fixed, and the line
numbers below are those of `85ea0cc`.  A seventh, a stale figure of
`evm/README.md`, is in `gate.md`.

## 1. `evm/xmss.py`: argument checks are `assert`s, removed by `python3 -O`

`evm/xmss.py` validates `keygen_range` (line 175) and `sign` (line 190) with
`assert`.  Python removes `assert` under `-O`:

```sh
python3 -O -c 'import sys; sys.path.insert(0, "evm"); import xmss; \
  pk, sk = xmss.keygen_range(bytes(32), 0, 0); \
  print(xmss.verify(pk, bytes(39), xmss.sign(sk, 0, bytes(39)))); \
  print(xmss.verify(pk, bytes(40), xmss.sign(sk, 5, bytes(40))))'
```

The script returns a signature for a 39-byte message and for leaf 5 of a
one-leaf key, and `xmss.verify` returns `False` for both.  `keygen_range` also
accepts a 31-byte seed, while the specification's seed is 32 bytes and the
Python reference documents 32.  In normal mode the same calls raise
`AssertionError`; the specification's `sign` returns `none`.  The CI workflow
runs `python3 -O scripts/check.py`, which never calls `keygen_range` or `sign`.

Property: `the Python signer refuses bad arguments under -O` and
`the Python signer refuses a bad length by raising`, in
`Property/Spec.lean`, findings group.  To see either fail alone:

```sh
HEDGEHOG_ONLY='-O' lake exe spec-property 1
HEDGEHOG_ONLY='bad length' lake exe spec-property 1
```

Suggested fix: replace both `assert`s with explicit `ValueError` checks and
exercise the invalid arguments under `-O`.

## 2. `wots_pk_from_sig` on more than `V` chain values raises `IndexError`

The specification's `wotsPkFromSig` (line 145 of
`formal/Scheme/Spec.lean`) chunks `values` and hashes every chunk, using
`x.getD i 0` (digit 0) past the `V = 80` digits.  The Python reference
`wots_pk_from_sig` (line 136 of `evm/xmss.py`) iterates
`enumerate(values)` and indexes `x[i]`, so a longer value string raises
`IndexError list index out of range`.

Not reachable through `verify`, which passes exactly one chunk per chain, but
the public helper differs from the specification.

Property: `a longer value string in wotsPkFromSig agrees`, in
`Property/Spec.lean`, findings group.

## 3. `chunks(x, 0)`: the specification returns one chunk, Python raises

`formal/Scheme/Spec.lean` line 92 defines `chunks` as `x.toChunks size`.
Lean's `List.toChunks` with size 0 returns `[x]`.  `evm/xmss.py` line 101
defines `range(0, len(x), 0)`, which raises `ValueError: range() arg 3 must
not be zero`.  Both are total at the scheme's `size = N = 20`; the helper
differs at zero.

Property: `chunks with size zero agrees`, in `Property/Spec.lean`, findings
group.

## 4. `adrs`: the specification truncates a field past its width, Python raises

`be width x` writes `x` modulo `256^width`, so `adrs 256 0 0 0` and
`adrs 0 (2^32) 0 0` return 22 bytes in the specification.  `evm/xmss.py`'s
`adrs` (line 86) builds each field with `bytes([typ])` and `be32`, so it raises
`ValueError` or `OverflowError` on the same values.  The scheme always passes
fields in range; this is a public helper boundary.

Property: `an address field past its width agrees`, in `Property/Spec.lean`,
findings group.

## 5. `scripts/check.py` does not pin the Python signer's key-derivation inputs

`scripts/check.py` pins `N`, `V`, `W`, `T`, `H`, `MSG_LEN`, `SIG`, `ATTEMPTS`
and `FRAME` of `evm/xmss.py` against `scripts/scheme.py`, and the context
against `formal/Scheme/Spec.lean`, but not `TAG`, `KEYS` or `SURROGATE` of
`xmss.py`.  Each of these one-line changes leaves `python3 scripts/check.py`,
`python3 -O scripts/check.py` and `make -C evm test` passing:

- `TAG = b"leanXMSS"` to `TAG = b"leanXmsS"`;
- `KEYS = 9` to `KEYS = 10`;
- `SURROGATE = 8` to `SURROGATE = 7`.

So do two more, tried on `85ea0cc`, and with them the self-test
`python3 evm/xmss.py` passes too:

- `WOTS_PRF = 5` to `WOTS_PRF = 6`, the address type of the one-time
  secrets;
- `keccak256(prf + P + FRAME + m + be32(e))` to
  `keccak256(P + prf + FRAME + m + be32(e))`, the input of `R0` in `sign`.

The five have one cause.  The checks of the repository hold `verify` to a
vector and nothing to what only the signer computes: there is no vector of
`keygen_range` or of `sign`.  Upstream pull request #74, open at `85ea0cc`,
pins the tag and the six address types in `scripts/check.py` and holds
`keygen_range(seed, 0, 0)` to a vector.  At its head `13b2945` the script
fails on the first four changes and passes on the fifth: the input of `R0`
needs a vector of `sign`.

The Python signer then derives a different `P || SK.prf` (or different
surrogates and paths) from the specification and the vectors, and no check
compares the signer's key generation with `formal/Tests/Spec.lean`'s key
vectors.  A check that hashes the keys of one seed at range `0..=1023` and
compares them with the vector would close it; pinning the three constants
to `scheme.py` closes it directly.

`spec-property` sees each of the five.  Its parameters property compares the
tag and the address types of `xmss.py` with those of the specification, its
key properties compare the keys they derive, and the signature of a pruned
key is held to `xmss.sign`, which alone sees the input of `R0`.

Property: the findings group of `Property/Gate.lean`, one property per
mutation.

## 6. `scripts/check.py` does not check the README figures

Changing the runtime figure of `README.md`, `780 B`, to `781 B` leaves
`scripts/check.py` passing.  At `82b7ec6` the figure was `905 B`.
The commit that added a README check was superseded by the Geas rewrite; the
script now checks the runtime length and codehash in the wrapper and bytecode,
but not the prose figures.

Property: `the check catches a change of runtime bytes in README` in the
findings group of `Property/Gate.lean`.

## Clean checks

No disagreement was found between the specification and `evm/xmss.py` on:

- Keccak-256 and SHAKE256 at every message length and output length drawn,
  including the empty input, exact block multiples and one-byte-short blocks;
- `randomizer` from any start, including the wrap at the top of the 160-bit
  field and the off-by-one between `attempts = 5` and `attempts = 6`;
- `sign` at leaves 0, 235 and 1023 of the pruned key over `0..=1023`, against
  the Python signer and the repository vector (`slow-property`);
- `sign` at a leaf from 1024 on of the key over `0..=2047`, where the block
  of one-time keys that the signer rebuilds does not start at leaf 0, against
  the Python signer (`slow-property`);
- `sign` at the first, the last or any other leaf of one of the last four
  blocks of 1,024 below `2^b`, for `b` from 12 to 32, against the Python
  signer with a key over that block, and its refusal at `2^b`
  (`slow-property`);
- `keygen` whole at `b = 10` and `b = 11`, against `keygen_range`
  (`slow-property`);
- the verifier on the repository vectors, random mutations, digit sums off by
  one and a root one bit away;
- the permutation costs of verification (126 permutations, 114 Keccak-256
  calls), key generation (266 * 2^32, and `266 * 2^b + 2 * (32 - b)` run for
  `b` from 0 to 6, 10 and 11), signing fixed cost (272,556) and the search
  bound (9,627,535).
