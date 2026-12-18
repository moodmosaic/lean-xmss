# What the gate driver found

`gate-property` runs `python3 scripts/check.py` on this tree, with and without
`-O`, and then on a copy of `formal/`, `scripts/`, `evm/` and `README.md` with
one change (`oracle/gate.py`).

Ten changes that `scripts/check.py` claims to catch are caught:

- the message context in `formal/Scheme/Spec.lean`;
- `MSG_LEN` in `evm/xmss.py`;
- `N` in `scripts/scheme.py`;
- `N` and `FRAME_WORD` in `evm/asm/main.eas`;
- `PUBLIC_KEY_BYTES` and `RUNTIME_CODEHASH` in `evm/src/LeanXmss.sol`;
- a nibble of `evm/bytecode/leanxmss.hex` (through `make -C evm check`);
- `formal/StatementsCheck.lean`;
- `verify` in `evm/xmss.py` (through the KAT check).

Four changes are not caught, and are kept as properties in the findings group:

1. `TAG = b"leanXMSS"` changed to `TAG = b"leanXmsS"`;
2. `KEYS = 9` changed to `KEYS = 10`;
3. `SURROGATE = 8` changed to `SURROGATE = 7`;
4. `905 B` changed to `906 B` in `README.md`.

The first three silently change the key derivation or the pruned-key path of
the Python reference signer while leaving its verifier, the KAT vector, the
Foundry tests and `scripts/check.py` green.  The fourth leaves the runtime
length in the README stale against the bytecode.

The driver uses `-B` when it runs `check.py` in its scratch copy, so a stale
`__pycache__` of a mutated `xmss.py` does not survive the restore.
