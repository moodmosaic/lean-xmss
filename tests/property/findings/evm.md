# What the EVM driver found

`evm-property` runs the deployed runtime bytecode `evm/bytecode/leanxmss.hex`
in the Python execution specs (EELS, fork Prague), compares its answer and
every `KECCAK256` input with `formal/Scheme/Spec.lean` run over
`Keccak.keccakF1600`, and compares its gas with the 20,200 warm-call bound of
`evm/test/LeanXmss.t.sol`.  It also runs the creation bytecode, the library
of `evm/src/LeanXmss.sol` and a caller that forwards its gas, and the
verifier at every fork that the specs hold from Shanghai on.

No disagreement was found.

The verifier takes one call: the canonical `abi.encodeCall` of a 40-byte key, a
40-byte message and a 2,264-byte signature, 2,596 bytes.  It reverts on any
other, with no data.  The specification and `evm/xmss.py` answer false for a
key, message or signature of another length.  This difference is upstream's
choice (#78), and the driver holds each revert to that false.

## What it holds

- The five accepted Foundry vectors and the three vectors of
  `formal/Tests/Spec.lean`: accepted, 114 hashes each, every hash input equal
  to the specification's, gas under the bound.
- Generated signatures for keys at the edge leaf indices
  `0, 1, 2, 3, 0x00ff00ff, 0x01000000, 0x7fffffff, 0x80000000, 0xffffff00,
  0xfffffffe, 0xffffffff, 0x04030201, 0x04030200` and random 32-bit indices:
  unchanged, signed again at a later randomizer, signed under a root one bit
  away, a bit flipped in the key, message, signature leaf index, randomizer,
  chain value or sibling, two parts swapped, cut or extended.  A signature cut
  or extended makes the verifier revert.
- A root one bit from the key's: the verifier runs all 32 nodes and refuses
  only at the root comparison, on every bit of the 160-bit root.
- Call data in the canonical `abi.encodeCall` encoding and mutations of it:
  single-bit and single-byte changes anywhere, bytes after the call data,
  tail truncation, an offset or length word changed, a byte that must be zero
  set, a gap inserted with offsets moved, other valid-ABI lengths, a changed
  selector, and a non-zero call value.  Each is held to an independent decoder
  model in `oracle/evm.py` (`model_abi`): the canonical call is answered and
  every other reverts.  Lengths whose encoding keeps the 2,596 bytes (a key of
  33 to 64 bytes, a signature of 2,241 to 2,272) are drawn on purpose, since
  only the length words tell them from the canonical call.
- Every revert returns no data, runs no KECCAK256 and uses 188 gas: the
  verifier checks its call data in one chain with one exit.
- A call with any gas: the gas that it uses with gas to spare, up to 200
  less or more, a share of it, and 0, 1, 187, 188 and 189.  With the gas it
  uses, or more, the answer, the gas and every KECCAK256 input are those of
  the call with gas to spare.  With less it is out of gas: it returns
  nothing, uses up what it was given, and the hashes it made are the first
  of the call's.  One gas short, a call that reaches the root has made its
  114 hashes and fails at the return.  At no gas does the verifier answer
  otherwise.
- A call through CALL, STATICCALL, DELEGATECALL and CALLCODE, made by a
  forwarder (`forwarder` of `oracle/frames.py`) that asks an amount of gas for
  it.  The verifier's frame is that of the direct call, for the answer, the
  gas and every KECCAK256 input, and with less gas than that it is out of
  gas.  The forwarder reads the flag and the return data of that frame.  A
  value makes the frame revert as every revert does: one sent by CALL or
  CALLCODE, or under DELEGATECALL the value of the forwarder's own call.
- A frame entered in any of these ways, with any of these amounts of gas,
  changes nothing.  The verifier and the forwarder hold one slot each in
  storage and in transient storage, and hold the same after; no log is made,
  no storage key is read, and the verifier's balance stays zero.  Every
  instruction that the frame ran is one that reads its operands, the memory,
  the code, and the data and the value of the call: none reads the state,
  the block, the caller or the gas left.  The verifier runs 36 instructions
  by name.  `evm/src/ILeanXmss.sol` declares `verify` as `pure`; this holds
  the bytecode to it.
- The stateful scenario of `Property/Evm/Game.lean`: a key over leaves
  `0..=15` signs fresh leaves, signs the same message again at later
  randomizers, and has bits flipped; after each command the specification,
  the Python reference and the EVM verifier answer as the model of which bytes
  were signed.  `MADHOUSE=1` runs the same commands as random sequences.
- In the scenario a key also signs a second message at a leaf it has used.
  Nothing refuses it, since the state is the signer's caller's.  Both
  signatures verify in all three, neither verifies for the message of the
  other, and they are of one one-time key: each chain value of one, walked
  by `Spec.chain` to the digit of the other, is the other's.
- A signature made under one key is presented to another: a key of the same
  seed over `0..=7`, `0..=31`, `4..=11`, `8..=23` or `16..=31`, or a key of
  another seed.  All three refuse it.  The key of the same seed then signs
  the same message, at the same leaf when it holds it: the two keys have
  another `P` and another root, the two signatures share no chain value, and
  neither verifies with the path of the other.  Only `0..=7` and `0..=31` of
  these are leanXMSS keys (`b = 3` and `b = 5`), and upstream says a seed
  makes one key; the others, and the second key itself, are test keys.
- The key, the message or the signature of a signature made is given another
  length: bytes dropped from either end, or bytes added.  The specification
  and the Python reference answer false and the verifier reverts.  Zero bytes
  added are drawn most: up to 24 after a key or a message and 8 after a
  signature fall in the padding of the canonical call, so the call data is
  that of the signature made but for one length word.
- A key is asked for a signature that the signer refuses: at the leaf after
  its last, at leaf `2^32 - 1` or `2^32`, or of a message one byte short, one
  byte long or empty.  `Spec.sign` answers none before any hash and
  `xmss.sign` raises.  The same request goes to `xmss.py` compiled without
  its `assert`s, as `python3 -O` runs it (finding 1 of `spec.md`): it signs
  all but leaf `2^32`, and all three verifiers refuse what it signs.  After
  the refusal the last signature made still verifies.

## The statements of upstream's pull request 64

Pull request 64 (`evm/formal/` of the branch `formal-evm-verifier`, read at
`f030358`) proves what the two bytecode files do on the EVM model of EthLib.
The driver runs the same bytes in EELS and holds each statement there.  It
reads nothing of that branch: the numbers are written in `Property/Evm/`.  On
every case drawn, EELS says what the statements say.

| Statement | Held in EELS |
| --- | --- |
| `answers`: 1, 0 or a revert with no output, the state and the substate kept | the answer, the call kinds and the frame, above |
| `answers`: with 19,847 gas or more, all but 19,847 is left | [Gas](#gas) |
| `answers_of_runFrame`: with any gas, a run that ends with no error answers the same | a call with any gas, above |
| `processMessage_answers`, `meets_answers`: a whole message call, and a callee under the call rules | the direct call and the call kinds, above |
| `keccak256_eq`: the Keccak-256 of EthLib is that of `formal/` | every KECCAK256 input of a call, above; `hash-property` holds that of `formal/` to hashlib |
| `decode_eq_some` | [Call data](#call-data) |
| `initcode_returns_code`, `initcode_reverts_of_value` | [Creation](#creation) |
| 20,262 and 22,762 gas before a call forward the bound | [The gas a caller forwards](#the-gas-a-caller-forwards) |
| from Shanghai on | [Forks](#forks) |
| `meets_answers_meter`: the state gas meter of EIP-8037 | not run: the specs hold no fork with it |

## Creation

`evm/bytecode/leanxmss_initcode.hex` is 18 bytes of constructor and then the
runtime.  Upstream's pull request 64 proves, on the EVM model of EthLib, that
with no value it returns the runtime for 182 gas, that with value it reverts
with no output for 20 gas, and that both keep the state and the substate.

- The files agree: the creation bytecode ends with the 780 bytes of the
  runtime, and `RUNTIME_CODEHASH` of `evm/src/LeanXmss.sol` is the Keccak-256
  of the runtime, as `formal/` computes it.
- The creation bytecode as the code of a frame, at every fork from Shanghai
  on, entered directly and through each call kind, half of the time with up
  to 40 bytes after it.  With no value and 182 gas it returns the runtime
  byte for byte and uses 182; with 181 it is out of gas.  With value it
  reverts with no output for 20 gas, and with 19 it is out of gas.  It hashes
  nothing and changes nothing, and under a STATICCALL it runs as under any
  call.  Bytes after it change nothing.
- A creation by a transaction, by CREATE and by CREATE2, with a salt at an
  end of its 256 bits or anywhere in them.  With 156,182 gas, 182 and 200 for
  each byte of the runtime, the account at the address holds the runtime: its
  code hash is `RUNTIME_CODEHASH`, its nonce 1 and its balance zero.  The
  address is the one that Lean derives, from the creator and its nonce or,
  under CREATE2, from the salt and the Keccak-256 of the creation code with
  the bytes after it.  A call of the account gives the answer, the gas and
  every KECCAK256 input of the verifier that the other properties call.
- With 156,181 gas the creation is out of gas at the deposit, with less than
  182 in the constructor, and with value it reverts: no account is made, and
  the factory reads zero.  A factory that a STATICCALL entered fails before
  any creation, with `WriteInStaticContext`.

The creation of a transaction is run as its message (`process_create_message`
at depth 0).  The intrinsic gas of the transaction is not counted.

## The library

`LeanXmss.isValidVerifier` and `requireValidVerifier` are internal, so
`oracle/Wrapper.sol` puts them behind two external functions.  The oracle
compiles it with `forge build`, beside a copy of `evm/src` and with the
settings of `evm/foundry.toml`, and runs the deployed code in EELS at Prague
and after, about an account at a drawn address.  EXTCODEHASH of the same
account is read by a frame of its own and held to the Keccak-256 of
`formal/`.

- `isValidVerifier` is true for an account whose code is the runtime, and
  false for the runtime with one bit changed, any of its 6,240, for the
  runtime with up to 8 bytes added or cut at either end, the creation
  bytecode, other code, an account of no code, an account of some balance
  alone, an empty account and no account.
- `requireValidVerifier` returns the address for the first.  For the others
  it reverts with `InvalidVerifierCodehash` of the address, the hash that
  EXTCODEHASH gives and `RUNTIME_CODEHASH`, in that order.
- EXTCODEHASH is zero for no account and for an empty one, and the hash of no
  bytes for an account of some nonce or balance.
- An account that EIP-7702 delegates to the verifier has the hash of the 23
  bytes of its designator, so the library refuses it.  A call of that account
  runs the verifier, through each call kind: the answer, the gas and every
  KECCAK256 input of a direct call, with any gas, and nothing changes.  The
  library says of itself that it takes an address that holds the exact
  runtime, and such an account does not.

`test_library_helpers` of `evm/test/LeanXmss.t.sol` asks the library about
the verifier, the test contract and address zero, and reads the selector of
the error.  A library that takes any code of 780 bytes, and one that gives
the two hashes of the error in the other order, pass `make -C evm test` and
`scripts/check.py`.  Both fail here ([sweeps.md](sweeps.md)).

## The gas a caller forwards

`LeanXmssFv/Main.lean` of upstream's pull request 64 checks, on EthLib's rule
of EIP-150 at Pectra, that 20,262 gas before a warm call and 22,762 before a
cold one are the least that forward 19,847.  Here a forwarder that asks for
all gas (`forward` of `oracle/frames.py`) is left a chosen amount at its
call, by each of the four call kinds, at every fork from Shanghai on, with
the verifier's address warm or cold.

- The frame of the verifier gets what is left after the 100 or the 2,600 of
  the access, less a 64th of it, for amounts up to 3,000 either side of the
  two.
- From 20,262 and from 22,762 that is 19,847, and from one less 19,846.
- The frame runs as the call does with that gas.  With 19,847 or more it
  answers, and no call drawn uses more.

## Forks

EELS 2.20.0 holds six forks from Shanghai on: Shanghai, Cancun, Prague, Osaka,
BPO1 and BPO2.  The driver reads the list from the package.

- At each of them the frame of the verifier is the frame at Prague: the
  status, the output, the gas, every KECCAK256 input, the flag and the data
  that a caller reads, what changed and the instructions run.  It is entered
  directly and through each call kind, with any gas, and with value.
- The creation bytecode and the forwarded gas are drawn at each of the six,
  and the library from Prague, the fork that the compiler of
  `evm/foundry.toml` writes for.
- At Paris, the fork before, a call fails at PUSH0, the second instruction
  of the verifier, and takes all its gas.  A creation fails at the seventh
  of the constructor, with value or without, and makes nothing.

No fork after Prague that the specs hold moves the gas of the frame.  The cap
on the gas of a transaction (EIP-7825, Osaka) and the floor on the cost of
its call data (EIP-7623, Prague) are rules of the transaction, outside the
frame.  The specs hold no Amsterdam, so neither the repricing of that fork
nor the state gas meter of EIP-8037 runs here.  Upstream's pull request 64
states its main theorem from Shanghai on, and at Glamsterdam for the rules
that EthLib holds, on its one gas counter; nothing here speaks to that part.

## Call data

Upstream's pull request 64 proves that call data decodes exactly when it is
the ABI encoding of a key and a message of 40 bytes and a signature of 2,264
(`decode_eq_some`).  The decoder model of `oracle/evm.py` states the checks
of the code, field by field.

- For every call drawn, the model answers exactly when the call data is the
  encoding, by the ABI encoder of this suite in Lean, of the three arguments
  that stand at their places in it, and they have the three lengths.
- Every bit of the canonical call data outside the three arguments is
  changed alone: the 4 bytes of the selector, the three offsets, the three
  lengths and the 56 bytes of padding, 2,016 bits.  Each call reverts.  A
  changed bit in the first or the last byte of an argument is a call that
  decodes, and it is answered false.  A call one byte shorter or longer
  reverts.
- The tails of the key and the message are exchanged, and their offsets with
  them.  A decoder that follows the offsets reads the same three arguments;
  the verifier reverts, as it does on a gap before the tails.

## Gas

The verifier's callee gas in EELS fits the exact linear model

    19807 - 21 * n0 + n1

for `n0` and `n1` the numbers of zero and one digits in the 80-digit codeword
(`19843 - 21 * n0 + n1` for the 905-byte runtime).  The driver holds every
call that reaches the root to this model, accepted or refused there.  The
most a codeword costs is at `n0 = 0, n1 = 40, n2 = 0, n3 = 40`: 19,847, and
20,014 with what the Foundry measure adds, under the 20,200 bound.

Upstream's pull request 64 proves 19,847 gas enough for every call: 184 for
the checks of the call data and 19,663 for the rest, reached at forty digits
1 and forty digits 3.  That is the most of the model, at the same codeword.
No search finds a signature of that codeword, so no call here uses all of it.
Every call of the driver has one of three costs, each held to the gas:

| Call | Gas |
| --- | --- |
| reverts | 188: the 184 of the checks, two PUSH0 and REVERT |
| decodes, and its digits do not sum to 160 | 468 |
| decodes and reaches the root | the model, at most 19,847 |

The 188 was read from the first revert of a run before, so the reverts were
held to one cost and not to this one.  It is written in the driver now, as
are the 468 and the bound.

The model is also the least gas of such a call, as 188 is of a call that
reverts: the frame given that much answers, and given one less it is out of
gas.  A caller that leaves the verifier less sees the call fail with no
return data, in any call kind, and not an answer of `false`.

## Not covered

- Glamsterdam: the specs hold no fork after BPO2, so the gas changes of that
  fork (see `README.md` on EIP-8038) and the state gas meter of EIP-8037 do
  not run here.
- A call that uses all of the 19,847: the codeword of forty digits 1 and
  forty digits 3.
- A whole transaction: its intrinsic gas, the floor of EIP-7623 and the cap
  of EIP-7825.
- Another bytecode in the verifier's place; unlike the leanSPHINCS driver,
  there is no `LEANXMSS_VERIFIER_RUNTIME` override yet.
