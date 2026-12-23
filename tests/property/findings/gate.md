# What the gate driver found

`gate-property` runs `python3 scripts/check.py` on this tree, with and without
`-O`, and then on a copy of `formal/`, `scripts/`, `evm/` and `README.md` with
one change (`oracle/gate.py`).  It also holds the four lengths that the
READMEs give of the bytecode to the files.

Sixteen changes that `scripts/check.py` claims to catch are caught:

- the message context in `formal/Scheme/Spec.lean`;
- `MSG_LEN` in `evm/xmss.py`;
- `N` in `scripts/scheme.py`;
- `N` and `FRAME_WORD` in `evm/asm/main.eas`;
- `PUBLIC_KEY_BYTES` and `RUNTIME_CODEHASH` in `evm/src/LeanXmss.sol`;
- the first byte of `evm/bytecode/leanxmss.hex` and of
  `evm/bytecode/leanxmss_initcode.hex` (through `make -C evm check`);
- the key generation figure of `formal/StatementsCheck.lean`;
- `verify` in `evm/xmss.py` (through the KAT check);
- a theorem name in `formal/comparator.json`, in `formal/AxiomsCheck.lean` and
  in `formal/Challenge.lean`;
- `skipKernelTC` in `formal/lakefile.toml` and in a Lean file.

Six changes are not caught, and are kept as properties in the findings group:

1. `TAG = b"leanXMSS"` changed to `TAG = b"leanXmsS"`;
2. `KEYS = 9` changed to `KEYS = 10`;
3. `SURROGATE = 8` changed to `SURROGATE = 7`;
4. `WOTS_PRF = 5` changed to `WOTS_PRF = 6`;
5. `prf + P` changed to `P + prf` in the input of `R0` in `sign`;
6. the runtime figure of `README.md`, `780 B`, changed to `781 B`.

The first five silently change the key derivation, the pruned-key path, the
one-time secrets or the randomizer of the Python reference signer while
leaving its verifier, the KAT vector, the Foundry tests and
`scripts/check.py` green.  The sixth leaves the runtime length in the README
stale against the bytecode.

The driver uses `-B` when it runs `check.py` in its scratch copy, so a stale
`__pycache__` of a mutated `xmss.py` does not survive the restore.

A change is a pattern and its replacement, so that it names what it changes
and not its value: the first digit of the codehash, the first byte of the
bytecode.  The property `every change finds its text` fails when a pattern
matches nothing.  Before it, four changes found no text after the runtime went
from 905 to 780 bytes, and the README one, which is in the group that must
fail, failed for that alone.

## 7. `evm/README.md` gives the creation bytecode as 923 bytes; it is 798

`scripts/check.py` reads no README, and on upstream `85ea0cc` one figure is
stale.  Line 23 of `evm/README.md` says of `bytecode/leanxmss_initcode.hex`:

    Creation bytecode (`923` bytes = constructor + runtime, ...

```sh
python3 -c 'print(len(bytes.fromhex(
  open("evm/bytecode/leanxmss_initcode.hex").read())))'
```

prints 798, the 18 bytes of the constructor and the 780 of the runtime.  923
was the length with the 905-byte runtime.  Commit `0dae538` (#78) made the
runtime 780 bytes and changed line 22 of that file and the two figures of the
top `README.md`, which says 798; line 23 was left.  Upstream pull request #84
corrects the figure and is open at `85ea0cc`; when it is merged this property
passes and moves to the group that must pass.

Property: `the initcode length in evm/README.md is that of the file`, in
`Property/Gate.lean`, findings group.  The other three figures are properties
that must pass.

```sh
HEDGEHOG_ONLY='length in' lake exe gate-property 1
```
