import Support
import Hedgehog

/-!
# Keys, signatures and call data

What the EVM driver verifies: a key and a message, a signature that the oracle
made and a change to it, and the call data that carries them to the verifier.
-/

open Hedgehog Support

namespace EvmProperty

open leanXMSS leanXMSS.Spec

/-! ### Keys and signatures, made by the oracle -/

structure Key where
  seed : UInt8
  first : Nat
  last : Nat
  deriving Repr, Inhabited

def Key.name (key : Key) : String :=
  s!"{hex (List.replicate 32 key.seed)}:{key.first}:{key.last}"

/-- A leaf index, at the edges of its 32-bit field most of the time. -/
def genEdgeLeaf : Gen Nat :=
  Gen.frequency [
    (8, Gen.element [0, 1, 2, 3, 0x00ff00ff, 0x01000000, 0x7fffffff, 0x80000000,
      0xffffff00, 0xfffffffe, 0xffffffff, 0x04030201, 0x04030200]),
    (3, genNatBits 32)]

def genKey : Gen Key := do
  let seed ← Gen.integral (.constant 0 3)
  let e ← genEdgeLeaf
  pure ⟨seed, e, e⟩

/-- A message: one of a few, so that the oracle signs it once, or any bytes. -/
def genMessage : Gen (List UInt8) :=
  Gen.frequency [
    (3, (fun (i : UInt8) => (List.range MSG_LEN).map fun j => i + 7 * j.toUInt8) <$>
      Gen.integral (.constant 0 7)),
    (1, genBytesN MSG_LEN)]

inductive Change where
  | none
  /-- The same key and message at the next randomizer with digit sum T. -/
  | resign (skip : Nat)
  /-- Signed under the key whose root differs in one bit. -/
  | rootBit (bit : Nat)
  | flipSig (pos bit : Nat)
  | flipMessage (pos bit : Nat)
  | flipKey (pos bit : Nat)
  | swap (first second size : Nat)
  | cut (count : Nat)
  | extend (bytes : List UInt8)
  deriving Repr

def genSigPos : Gen Nat := do
  Gen.frequency [
    (1, Gen.nat (.constant 0 3)),
    (3, (4 + ·) <$> Gen.nat (.constant 0 (N - 1))),
    (5, (4 + N + ·) <$> Gen.nat (.constant 0 (V * N - 1))),
    (5, (4 + N + V * N + ·) <$> Gen.nat (.constant 0 (H * N - 1)))]

def genSwap : Gen Change := do
  Gen.frequency [
    (2, do
      let a ← Gen.nat (.constant 0 (V - 1))
      let b ← Gen.nat (.constant 0 (V - 1))
      pure (.swap (4 + N + N * a) (4 + N + N * b) N)),
    (2, do
      let a ← Gen.nat (.constant 0 (H - 1))
      let b ← Gen.nat (.constant 0 (H - 1))
      pure (.swap (4 + N + V * N + N * a) (4 + N + V * N + N * b) N)),
    (1, do
      let a ← Gen.nat (.constant 0 (N - 1))
      let b ← Gen.nat (.constant 0 (N - 1))
      pure (.swap (4 + a) (4 + b) N))]

def genChange : Gen Change := do
  let bit ← Gen.nat (.constant 0 7)
  Gen.frequency [
    (7, pure .none),
    (3, .resign <$> Gen.nat (.constant 0 2)),
    (1, .rootBit <$> Gen.nat (.constant 0 (8 * N - 1))),
    (5, do let pos ← genSigPos; pure (.flipSig pos bit)),
    (1, do let pos ← Gen.nat (.constant 0 (MSG_LEN - 1)); pure (.flipMessage pos bit)),
    (1, do let pos ← Gen.nat (.constant 0 (2 * N - 1)); pure (.flipKey pos bit)),
    (2, genSwap),
    (1, .cut <$> Gen.nat (.linear 1 20)),
    (1, .extend <$> genBytes (.linear 1 20))]

def flipBit (bytes : List UInt8) (pos bit : Nat) : List UInt8 :=
  bytes.modify pos (· ^^^ (1 <<< bit.toUInt8))

def swapParts (bytes : List UInt8) (first second size : Nat) : List UInt8 :=
  let (low, high) := (min first second, max first second)
  if low = high then bytes
  else
    bytes.take low ++ (bytes.drop high).take size ++ (bytes.drop (low + size)).take (high - low - size) ++
      (bytes.drop low).take size ++ bytes.drop (high + size)

structure Triple where
  pk : List UInt8
  m : List UInt8
  sig : List UInt8
  deriving Repr

def askTriple (oracle : Oracle) (words : List String) : TestT IO (List UInt8 × List UInt8) := do
  let answer ← oracle.ask words
  match (answer.splitOn "\t").map unhex? with
  | [some first, some second] => pure (first, second)
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The triple of a change, and whether it is a signature of the key on the message. -/
def materialize (oracle : Oracle) (key : Key) (m : List UInt8) (change : Change) :
    TestT IO (Triple × Bool) := do
  let seed := hex (List.replicate 32 key.seed)
  let (pk, sig) ← askTriple oracle
    ["sign", seed, toString key.first, toString key.last, toString key.first, hex m]
  match change with
  | .none => pure (⟨pk, m, sig⟩, true)
  | .resign skip => do
    let (pk, sig) ← askTriple oracle
      ["resign", seed, toString key.first, toString key.last, toString key.first, hex m, toString skip]
    pure (⟨pk, m, sig⟩, true)
  | .rootBit bit => do
    let (pk, sig) ← askTriple oracle
      ["rootsign", seed, toString key.first, toString key.last, toString key.first, hex m, toString bit]
    pure (⟨pk, m, sig⟩, false)
  | .flipSig pos bit => pure (⟨pk, m, flipBit sig pos bit⟩, false)
  | .flipMessage pos bit => pure (⟨pk, flipBit m pos bit, sig⟩, false)
  | .flipKey pos bit => pure (⟨flipBit pk pos bit, m, sig⟩, false)
  | .swap first second size =>
    let swapped := swapParts sig first second size
    pure (⟨pk, m, swapped⟩, swapped == sig)
  | .cut count => pure (⟨pk, m, sig.take (sig.length - count)⟩, false)
  | .extend bytes => pure (⟨pk, m, sig ++ bytes⟩, false)

/-! ### Call data -/

/-- A 32-byte word of a number. -/
def word (n : Nat) : List UInt8 := be 32 n

/-- The zero bytes needed to pad `n` bytes to a whole number of words. -/
def padTo (n : Nat) : Nat := (32 - n % 32) % 32

/-- The tail of one dynamic `bytes` argument: its length word, the bytes
and zero padding to a word. -/
def abiTail (bytes : List UInt8) : List UInt8 :=
  word bytes.length ++ bytes ++ List.replicate (padTo bytes.length) 0

/-- The canonical `abi.encodeCall` of `verify(bytes,bytes,bytes)`. -/
def encodeCanonical (selector : List UInt8) (t : Triple) : List UInt8 :=
  let pkTail := abiTail t.pk
  let mTail := abiTail t.m
  let sTail := abiTail t.sig
  let o0 := 0x60
  let o1 := o0 + pkTail.length
  let o2 := o1 + mTail.length
  selector ++ word o0 ++ word o1 ++ word o2 ++ pkTail ++ mTail ++ sTail


/-- `abi.encodeCall` for another set of bytes. -/
def encodeOf (selector : List UInt8) (pk m sig : List UInt8) : List UInt8 :=
  encodeCanonical selector ⟨pk, m, sig⟩

/-! ### A call of the verifier -/

structure Result where
  status : String
  output : List UInt8
  gas : Nat
  /-- The inputs of the KECCAK256 instructions, in order. -/
  inputs : List (List UInt8)

def parseInputs (text : String) : Option (List (List UInt8)) :=
  if text = "-" then some [] else (text.splitOn ",").mapM unhex?

def callVerifier (oracle : Oracle) (calldata : List UInt8) : TestT IO Result := do
  let answer ← oracle.ask ["call", hex calldata]
  match answer.splitOn "\t" with
  | [status, output, gas, inputs] =>
    match unhex? output, gas.toNat?, parseInputs inputs with
    | some output, some gas, some inputs => pure ⟨status, output, gas, inputs⟩
    | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
  | _ => failWith s!"the oracle answered {answer.take 200}"

def callWithValue (oracle : Oracle) (calldata : List UInt8) (wei : Nat) : TestT IO Result := do
  let answer ← oracle.ask ["callvalue", hex calldata, toString wei]
  match answer.splitOn "\t" with
  | [status, output, gas, inputs] =>
    match unhex? output, gas.toNat?, parseInputs inputs with
    | some output, some gas, some inputs => pure ⟨status, output, gas, inputs⟩
    | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The Keccak-256 inputs of a run of the specification, in order. -/
def hashInputs (calls : Calls) : TestT IO (List (List UInt8)) :=
  match Support.hashInputs calls with
  | .ok inputs => pure inputs
  | .error message => failWith message

/-- What Foundry's measure adds to the gas of the verifier's frame in the
execution specs. -/
def callOverhead : Nat := 167

/-- What the driver knows of the verifier before any test: the selector of
`verify` and the warm-call bound of the Foundry test. -/
structure Verifier where
  oracle : Oracle
  selector : List UInt8
  bound : Nat

/-! ### The gas that upstream's proof states

Upstream's pull request 64 proves that 19,847 gas suffices for every call:
184 for the checks of the call data and 19,663 for the rest, which forty
digits 1 and forty digits 3 reach.  A call that fails the checks reverts for
4 more than the 184. -/

def dispatchGas : Nat := 184

def bodyGas : Nat := 19663

def gasBound : Nat := dispatchGas + bodyGas

/-- The gas of a call that reverts: the checks, two PUSH0 and REVERT. -/
def revertGas : Nat := dispatchGas + 4

/-- The gas of a call whose digits do not sum to 160: it answers false after
the digest, before any chain. -/
def digestGas : Nat := 468

/-- Whether the three lengths are those of the scheme. -/
def Triple.exact (t : Triple) : Bool :=
  t.pk.length == 2 * N && t.m.length == MSG_LEN && t.sig.length == SIG

/-- A call that reverted: it returns no data, runs no KECCAK256 and uses the
gas of every other revert, since the verifier checks its call data in one
chain with one exit. -/
def reverted (result : Result) : TestT IO Unit := do
  result.status === "revert"
  result.output === []
  result.inputs.length === 0
  result.gas === revertGas

/-- The gas of a call that ran to the root, from the digits of its digest:
each digit 0 saves 21 gas and each digit 1 costs one more. -/
def rootGas (digest : List UInt8) : Nat :=
  let digit (i : Nat) : Nat :=
    (digest.getD (i / 4) 0).toNat / 4 ^ (3 - i % 4) % 4
  let digits := (List.range V).map digit
  19807 + digits.count 1 - 21 * digits.count 0

-- Forty digits 1 and forty digits 3 are the dearest codeword, and the bound.
#guard rootGas (List.replicate 20 0x77) = gasBound

/-- The gas of a call is within what is proved enough, and within the bound
of the Foundry test with what that measure adds. -/
def withinBounds (v : Verifier) (result : Result) : TestT IO Unit := do
  ensure (result.gas ≤ gasBound)
    s!"the call uses {result.gas} gas, and {gasBound} is proved enough"
  ensure (result.gas + callOverhead ≤ v.bound)
    s!"the call uses {result.gas + callOverhead} gas, and the bound is \
      {v.bound}"

/-- The verifier on a triple in the canonical encoding.  For the lengths of
the scheme it answers `expected`, within the bound; any other length it
reverts, where the specification answers false. -/
def verifierAnswers (v : Verifier) (t : Triple) (expected : Bool) :
    TestT IO Result := do
  let result ← callVerifier v.oracle (encodeCanonical v.selector t)
  if t.exact then
    result.status === "ok"
    result.output === word (if expected then 1 else 0)
  else
    expected === false
    reverted result
  withinBounds v result
  pure result

/-! ### The verifier's frame under a gas limit and a call kind -/

/-- The verifier's frame as the oracle ran it with some gas: entered by the
message itself, or by one call of a forwarder that returns what it saw of
the frame. -/
structure Frame where
  result : Result
  /-- The exception that ended the frame, `-` for none and for a revert. -/
  error : String
  /-- What the forwarder's call left on its stack. -/
  flag : Option Nat
  /-- The return data that the forwarder read after its call. -/
  returned : List UInt8
  /-- What changed of the storage, the transient storage, the verifier's
  balance, the logs or the storage keys read, `-` for none. -/
  touched : String
  /-- The instructions that the frame ran, by name. -/
  opcodes : List String

/-- A frame that the oracle ran for a command. -/
def askFrame (oracle : Oracle) (words : List String) : TestT IO Frame := do
  let answer ← oracle.ask words
  match answer.splitOn "\t" with
  | [status, output, used, inputs, error, flag, returned, touched, opcodes] =>
    match unhex? output, used.toNat?, parseInputs inputs, unhex? returned with
    | some output, some used, some inputs, some returned =>
      pure ⟨⟨status, output, used, inputs⟩, error, flag.toNat?, returned,
        touched, if opcodes = "-" then [] else opcodes.splitOn ","⟩
    | _, _, _, _ => failWith s!"the oracle answered {answer.take 200}"
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The verifier's frame with `gas`: for the kind `direct` the message
itself, else the call of that kind that a forwarder makes.  `wei` goes with
the message, and from the forwarder with CALL and CALLCODE. -/
def runFrame (oracle : Oracle) (kind : String) (calldata : List UInt8)
    (gas wei : Nat) : TestT IO Frame :=
  askFrame oracle ["frame", kind, hex calldata, toString gas, toString wei]

/-- Whether an instruction reads its operands, the memory, the code, and the
data and the value of the call, and nothing else: not the state, the block,
the caller, the return data of a call or the gas left. -/
def pureOpcode (name : String) : Bool :=
  name.startsWith "PUSH" || name.startsWith "DUP" ||
  name.startsWith "SWAP" ||
  ["ADD", "MUL", "SUB", "DIV", "SDIV", "MOD", "SMOD", "ADDMOD", "MULMOD",
    "EXP", "SIGNEXTEND", "LT", "GT", "SLT", "SGT", "EQ", "ISZERO", "AND",
    "OR", "XOR", "NOT", "BYTE", "SHL", "SHR", "SAR", "KECCAK", "CALLVALUE",
    "CALLDATALOAD", "CALLDATASIZE", "CALLDATACOPY", "CODESIZE", "CODECOPY",
    "POP", "MLOAD", "MSTORE", "MSTORE8", "MSIZE", "MCOPY", "JUMP", "JUMPI",
    "PC", "JUMPDEST", "STOP", "RETURN", "REVERT"].contains name

/-- The frame changed nothing and ran pure instructions alone. -/
def Frame.changedNothing (frame : Frame) : TestT IO Unit := do
  ensure (frame.touched == "-") s!"the call changed: {frame.touched}"
  match frame.opcodes.filter (!pureOpcode ·) with
  | [] => pure ()
  | others => failWith s!"the verifier ran {", ".intercalate others}"

/-- A frame with `gas` against the call that has gas to spare.  With the gas
that call uses, or more, the frame is that call: the answer, the gas and
every KECCAK256 input.  With less it runs out of gas: it returns nothing,
uses what it had, and hashed what the call hashes first. -/
def limitedAs (ample : Result) (gas : Nat) (frame : Frame) :
    TestT IO Unit := do
  let result := frame.result
  if gas ≥ ample.gas then
    ensure (result.status == ample.status && result.output == ample.output)
      s!"with {gas} gas the verifier gives {result.status} \
        {hex result.output}, and with gas to spare {ample.status} \
        {hex ample.output}"
    result.gas === ample.gas
    ensure (result.inputs == ample.inputs)
      "the verifier hashes other inputs than with gas to spare"
    frame.error === "-"
  else
    ensure (result.status == "halt" && frame.error == "OutOfGasError")
      s!"with {gas} gas of the {ample.gas} that the call uses, the verifier \
        gives {result.status} {hex result.output}"
    result.output === []
    result.gas === gas
    ensure (result.inputs.isPrefixOf ample.inputs)
      "out of gas, the verifier hashed what the call does not"

/-- Bytes that the execution specs gave, against those expected; long ones
are cut in the report. -/
def gives (name : String) (got expected : List UInt8) : TestT IO Unit :=
  ensure (got == expected)
    s!"{name}: the execution specs give {(hex got).take 200}, and \
      {(hex expected).take 200} is expected"

/-! ### Gas limits and call kinds -/

/-- The gas of a frame, from the gas that the call uses with gas to spare. -/
inductive GasLimit where
  | ample
  | exact
  | below (count : Nat)
  | above (count : Nat)
  | share (permille : Nat)
  | fixed (gas : Nat)
  deriving Repr

def GasLimit.of (used : Nat) : GasLimit → Nat
  | .ample => 15000000
  | .exact => used
  | .below count => used - count
  | .above count => used + count
  | .share permille => used * permille / 1000
  | .fixed gas => gas

def genGasLimit : Gen GasLimit :=
  Gen.frequency [
    (3, pure .exact),
    (3, pure (.below 1)),
    (1, .below <$> Gen.nat (.constant 2 200)),
    (1, .above <$> Gen.nat (.constant 1 200)),
    (3, .share <$> Gen.nat (.constant 0 999)),
    (1, .fixed <$> Gen.element [0, 1, 187, 188, 189])]

/-- A call kind and the value that the verifier's frame sees through it. -/
def genKind : Gen (String × Nat) :=
  Gen.frequency [
    (5, (·, 0) <$>
      Gen.element ["call", "staticcall", "delegatecall", "callcode"]),
    (1, do
      let kind ← Gen.element ["call", "delegatecall", "callcode"]
      let wei ← Gen.element [1, 10 ^ 18]
      pure (kind, wei))]

/-- The gas that a forwarder asks for the verifier, to spare most often. -/
def genKindLimit : Gen GasLimit :=
  Gen.frequency [
    (4, pure .ample), (2, pure .exact), (2, pure (.below 1)),
    (1, .share <$> Gen.nat (.constant 0 999))]

/-- The direct call, or a call kind and the value that the frame sees. -/
def genEntry : Gen (String × Nat) :=
  Gen.frequency [(1, pure ("direct", 0)), (4, genKind)]

end EvmProperty
