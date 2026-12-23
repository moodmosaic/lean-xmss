# Property tests

Property tests of leanXMSS, written with
[lean-hedgehog](https://github.com/hedgehogqa/lean-hedgehog).  A driver
generates inputs, runs the Lean specification over Keccak-f[1600], and requires
the same answer of the Python reference signer, the EVM verifier or the
repository's own checks.

## Drivers

| Driver | Holds | To |
| --- | --- | --- |
| `hash-property` | `Scheme/Keccak.lean`, `Scheme/Shake.lean` | hashlib, pycryptodome, FIPS 202 |
| `spec-property` | each function of `Scheme/Spec.lean`, its search and its costs | `evm/xmss.py`; `scripts/scheme.py` |
| `evm-property` | the answer or the revert, every KECCAK256 input and the gas of `evm/bytecode/leanxmss.hex`, with any gas, through each call kind and at each fork from Shanghai on; the creation bytecode; the library of `evm/src/LeanXmss.sol` | `Spec.verify`, `evm/xmss.py`, a decoder model, the statements of upstream's pull request 64 |
| `gate-property` | `scripts/check.py` on this tree and on one-change copies; the bytecode lengths in the READMEs | a change of one file; the bytecode files |
| `slow-property` | whole signatures of the 1,024-leaf pruned key at leaves 0, 235, 1023, of a 2,048-leaf key at a leaf from 1024 on, and at the last leaves below `2^b` for `b` up to 32; `keygen` whole at `b = 10` and `11` | `evm/xmss.py`, the repository vector |

The EVM driver also runs the stateful scenario of
`Property/Evm/Game.lean` (a key over leaves `0..=15` signs fresh leaves, signs
again at later randomizers, signs a second message at a used leaf, has its
signatures presented to other keys and at other lengths, is asked for
signatures that the signer refuses, and has bits flipped; the model says which
bytes are valid signatures).  `MADHOUSE=1` runs it as random sequences.

The verifier reverts, with no data, on any call that is not the canonical
encoding of a 40-byte key, a 40-byte message and a 2,264-byte signature.  The
specification and `evm/xmss.py` answer false for another length, so the driver
holds a revert to that false.

## Start here

| Task | Read |
| --- | --- |
| See what was tested and what found | [findings/](findings/) |
| Read a property | [Property/](Property/) |
| See how a key, signature or call is drawn | [Property/Evm/Call.lean](Property/Evm/Call.lean) |
| See where an answer comes from | [oracle/](oracle/) |

This is a Lake package of its own.  Nothing under `formal/`, `evm/` or
`scripts/` is changed.

## Run

```sh
(cd formal && lake exe cache get && lake build Scheme.Spec)  # once
(cd evm && make build)                                      # once: geas, for check.py
cd tests/property
python3 -m venv .venv
.venv/bin/pip install -r oracle/requirements.txt
.venv/bin/pip install --no-deps ethereum-execution==2.20.0
lake exe hash-property      # 100 cases of each property
lake exe spec-property
lake exe evm-property
lake exe gate-property
lake exe slow-property      # 1 case of each, minutes
```

The EVM oracle reads the two files of `evm/bytecode/`.  One property, of the
library, compiles `oracle/Wrapper.sol` beside a copy of `evm/src`: it runs
`forge build` in a temporary directory, with `forge` from the `PATH` or from
`~/.foundry/bin`.  Nothing else needs forge.
`gate-property` runs `scripts/check.py`, which runs `make -C evm check`; that
needs the pinned geas binary from `make build` (or Go to install it).

| Variable | Effect |
| --- | --- |
| `HEDGEHOG_ONLY` | run the properties whose names hold one of these parts |
| `HEDGEHOG_RECHECK` | run again the one case that a failure report names |
| `HEDGEHOG_SHRINK_TRIES` | the shrinks a failing property may try, 0 for none |
| `MADHOUSE=1` | run the EVM scenario as random sequences |
| `LEANXMSS_ORACLE_PYTHON` | the interpreter for the oracle processes |
| `LEANXMSS_SEED` | the number a run draws its cases from, as its first line prints it |

A report gives the share of each kind of case.  Minimums are asked from 300
cases (100 sequences of the scenario); a shorter run says from which count
they are asked.

## Findings

| # | Finding | Where |
| --- | --- | --- |
| 1 | `xmss.py` uses `assert`: under `python3 -O` it accepts a 31-byte seed and signs a wrong message length or out-of-range leaf, producing invalid signatures | [spec.md](findings/spec.md) |
| 2 | `wots_pk_from_sig` on more than `V` values raises `IndexError`; the specification hashes the extra chunks with digit 0 | [spec.md](findings/spec.md) |
| 3 | `chunks(x, 0)` returns one chunk in Lean and raises in Python | [spec.md](findings/spec.md) |
| 4 | `adrs` fields past their width truncate in Lean and raise in Python | [spec.md](findings/spec.md) |
| 5 | `scripts/check.py` does not pin `xmss.py`'s `TAG`, `KEYS`, `SURROGATE`, `WOTS_PRF` or the input of `R0`; changing them leaves its checks green | [gate.md](findings/gate.md) |
| 6 | `scripts/check.py` does not check the README runtime figure | [gate.md](findings/gate.md) |
| 7 | `evm/README.md` gives the creation bytecode as 923 bytes; the file is 798 | [gate.md](findings/gate.md) |

Findings 1 to 4, 6 and 7 are properties in groups that must fail; finding 5 is
one property per mutation there.  The first six were recorded on `82b7ec6` and
stand on upstream `85ea0cc`; the seventh came with the 780-byte runtime.  The
EVM driver found no disagreement, on the vectors, on generated signatures and
mutations, on every KECCAK256 input, on the ABI decoder model, or on gas.
Nor did the execution specs contradict a statement that upstream's pull
request 64 proves on the EVM model of EthLib: the answer and the gas bound of
a call, the calls that decode, the creation, the gas that a caller forwards,
and the forks from Shanghai on.
[evm.md](findings/evm.md) lists what it holds; [sweeps.md](findings/sweeps.md)
lists the mutation controls.

## Not covered

- `keygen` run whole above `b = 11`.  It runs for `b` from 0 to 6, and in
  `slow-property` at 10 and 11.  Above that its parts are held apart: its
  first call at any `b` up to 32, `merkle` on drawn leaves up to height 8,
  and `spine` from any level.
- `sign` above `b = 11` with levels that `keygen` made.  `slow-property`
  signs in the last four blocks of 1,024 leaves below `2^b`, for `b` from 12
  to 32, with the siblings above the block taken from the reference's path.
  `sign` reads `b` for its refusal and for `min CACHED b` alone, so in the
  first block it computes what it does with the key of 1,024 leaves.  The
  blocks between the second and the last four are not signed in.  The Python
  signer and the verifier are tested at any leaf.
- `merkle` heights above 8.
- Glamsterdam: the execution specs at 2.20.0 hold no fork after BPO2.
- A whole transaction around a call or a creation, and the full `lake build`
  of `formal/`.
- The residual proof and security questions of `audit/audit-scope.md`.
