# What the EVM driver found

`evm-property` runs the deployed runtime bytecode `evm/bytecode/leanxmss.hex`
in the Python execution specs (EELS, fork Prague), compares its answer and
every `KECCAK256` input with `formal/Scheme/Spec.lean` run over
`Keccak.keccakF1600`, and compares its gas with the 20,200 warm-call bound of
`evm/test/LeanXmss.t.sol`.

No disagreement was found.

## What it holds

- The five accepted Foundry vectors and the three vectors of
  `formal/Tests/Spec.lean`: accepted, 114 hashes each, every hash input equal
  to the specification's, gas under the bound.
- Generated signatures for keys at the edge leaf indices
  `0, 1, 2, 3, 0x00ff00ff, 0x01000000, 0x7fffffff, 0x80000000, 0xffffff00,
  0xfffffffe, 0xffffffff, 0x04030201, 0x04030200` and random 32-bit indices:
  unchanged, signed again at a later randomizer, signed under a root one bit
  away, a bit flipped in the key, message, signature leaf index, randomizer,
  chain value or sibling, two parts swapped, cut or extended.
- A root one bit from the key's: the verifier runs all 32 nodes and refuses
  only at the root comparison, on every bit of the 160-bit root.
- Call data in the canonical `abi.encodeCall` encoding and mutations of it:
  single-bit and single-byte changes anywhere, bytes after the call data,
  tail truncation, an offset or length word changed, a byte that must be zero
  set, a gap inserted with offsets moved, other valid-ABI lengths, a changed
  selector, and a non-zero call value.  Each is held to an independent decoder
  model in `oracle/evm.py` (`model_abi`).
- The stateful scenario of `Property/Evm/Game.lean`: a key over leaves
  `0..=15` signs fresh leaves, signs the same message again at later
  randomizers, and has bits flipped; after each command the specification,
  the Python reference and the EVM verifier answer as the model of which bytes
  were signed.  `MADHOUSE=1` runs the same commands as random sequences.

## Gas

The verifier's callee gas in EELS fits the exact linear model

    19843 - 21 * n0 + n1

for `n0` and `n1` the numbers of zero and one digits in the 80-digit codeword.
The largest codeword sum gives `n0 = 0, n1 = 40, n2 = 0, n3 = 40`, which the
driver never needs to draw to check the bound: every accepted, refused and
reverting call is held under 20,200 warm-call gas.  The observed range at 300
cases is below that bound.

## Not covered

- The constructor, CREATE2 and the Solidity wrapper, which `forge test`
  checks.
- Glamsterdam gas changes (see `README.md` on EIP-8038).
- Another bytecode in the verifier's place; unlike the leanSPHINCS driver,
  there is no `LEANXMSS_VERIFIER_RUNTIME` override yet.
