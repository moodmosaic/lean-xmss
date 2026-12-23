import Property.Evm.Game
import Property.Evm.Rules
import Hedgehog

/-!
# The EVM verifier against the specification

`evm/bytecode/leanxmss.hex` is the deployed runtime, assembled from
`evm/asm/main.eas`.  Its Foundry tests are vectors that `evm/xmss.py` made.

Here the bytecode runs in the Python execution specs (`oracle/evm.py`), and
its answer is held to `Spec.verify`, run over Keccak-f[1600], on generated
calls:

* signatures of keys at edge leaf indices and random ones, at the least
  randomizer and at later ones;
* signatures changed in one field, signed for another root, cut or extended;
* call data in the canonical `abi.encodeCall` encoding, and malformed or
  non-canonical forms, against an independent decoder model;
* calls with value and calls with a changed selector;
* calls with any gas, and calls through CALL, STATICCALL, DELEGATECALL and
  CALLCODE, against the direct call with gas to spare;
* the creation bytecode and the library of `evm/src/LeanXmss.sol`
  (`Property/Evm/Creation.lean`);
* a caller that forwards its gas, and each fork from Shanghai on
  (`Property/Evm/Rules.lean`).

The verifier takes the canonical encoding of a 40-byte key, a 40-byte message
and a 2,264-byte signature, and reverts on any other call data, with no data.
The specification answers false for a key, message or signature of another
length, so there the two differ by design: a revert is held to that false.

The inputs of every KECCAK256 that the verifier runs are compared with the
Keccak-256 inputs of `Spec.verify`, so a byte that the verifier hashes and the
specification does not is seen even when both refuse.

```
lake exe evm-property             # 100 cases of each.
lake exe evm-property 2000
```
-/

open Hedgehog Support

namespace EvmProperty

open leanXMSS leanXMSS.Spec

def boolText (b : Bool) : String := if b then "true" else "false"

def boundFrom (oracle : Oracle) : IO Nat := do
  let text ← oracle.askIO ["bound"]
  match text.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"the oracle gave no bound: {text}")

/-- A call that ran to the root uses the gas its digits give. -/
def usesRootGas (result : Result) : TestT IO Unit :=
  match result.inputs.head? with
  | none => failWith "the call ran no hash"
  | some first => result.gas === rootGas (run (keccak256 first))

/-- The hashes of an accepting verification: the digest, the chains, the leaf
and the 32 nodes. -/
def acceptingHashes : Nat := 114

def digestHashes : Nat := 1

def checkVectors (v : Verifier) : Property IO := propertyM do
  let oracle := v.oracle
  pure do
    for (kind, word_) in [("vector", "vector"), ("formalvector", "formalvector")] do
      let countText ← oracle.ask [kind ++ "count"]
      let count := countText.toNat?.getD 0
      ensure (count ≥ 3) s!"{kind} has {count} vectors"
      for i in List.range count do
        let answer ← oracle.ask [word_, toString i]
        match answer.splitOn "\t" with
        | [label_, pk, m, sig] =>
          match unhex? pk, unhex? m, unhex? sig with
          | some pk, some m, some sig =>
            annotate s!"{kind} {i}: {label_}"
            let (lean, calls) := runLogged (verify pk m sig)
            lean === true
            calls.count === 126
            calls.other === 0
            let leanInputs ← hashInputs calls
            ensure (leanInputs.length == acceptingHashes) "a vector has another hash count"
            let answer ← oracle.ask ["verify", hex pk, hex m, hex sig]
            answer === "true\ttrue"
            let result ← verifierAnswers v ⟨pk, m, sig⟩ true
            usesRootGas result
            ensure (result.inputs == leanInputs)
              s!"the verifier hashes other inputs than the specification: {result.inputs.length} against \
                {leanInputs.length}"
          | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
        | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The verifier on any signature, canonical encoded: the answer and every
hash input of the specification, and the Python reference.  A signature of
another length makes the verifier revert, before any hash. -/
def answersAsSpec (v : Verifier) : Property IO :=
  propertyM do
    let oracle := v.oracle
    let key ← forAll genKey
    let m ← forAllWith hex genMessage
    let change ← forAll genChange
    pure do
      let (t, signed) ← materialize oracle key m change
      annotate s!"pk {hex t.pk}, m {hex t.m}, sig length {t.sig.length}"
      match change with
      | .none => label "unchanged"
      | .resign skip =>
        label s!"another randomizer, skip {skip}"
        cover 3 "signed at a later randomizer" (skip > 0 && signed)
      | .rootBit bit =>
        label s!"the root differs in bit {bit}"
        cover 1 "signed under another root" (!signed)
      | .flipSig pos _ =>
        label s!"a bit of the signature at {pos} flipped"
      | .flipMessage pos _ => label s!"a bit of the message at {pos} flipped"
      | .flipKey pos _ => label s!"a bit of the key at {pos} flipped"
      | .swap .. => label "two parts of the signature exchanged"
      | .cut count => label s!"the signature cut by {count} bytes"
      | .extend bytes => label s!"the signature extended by {bytes.length} bytes"
      let (lean, calls) := runLogged (verify t.pk t.m t.sig)
      let leanInputs ← hashInputs calls
      lean === signed
      classify "the verifier accepts" lean
      classify "the verifier stops at the digest" (leanInputs.length = digestHashes)
      classify "the verifier reaches the root" (leanInputs.length = acceptingHashes)
      ensure (calls.count == (leanInputs.map fun b => b.length / 136 + 1).sum)
        "the permutation calls are not those of the hash inputs"
      calls.other === 0
      let answer ← oracle.ask ["verify", hex t.pk, hex t.m, hex t.sig]
      match answer.splitOn "\t" with
      | [a, b] =>
        boolText lean === a
        ensure (a == b) "xmss.py and the reference verifier differ"
      | _ => failWith s!"the oracle answered {answer}"
      let result ← verifierAnswers v t lean
      classify "the verifier reverts" (!t.exact)
      if leanInputs.length = acceptingHashes then usesRootGas result
      if leanInputs.length = digestHashes then result.gas === digestGas
      ensure (result.inputs == leanInputs)
        s!"the verifier hashes other inputs than the specification: {result.inputs.length} against \
          {leanInputs.length}"

/-- A signature under the key whose root differs in one bit reaches the original
root, so only the comparison of the roots refuses it, on every bit. -/
def rootCompared (v : Verifier) : Property IO :=
  propertyM do
    let oracle := v.oracle
    let key ← forAll genKey
    let m ← forAllWith hex genMessage
    let bit ← forAll (Gen.nat (.constant 0 (8 * N - 1)))
    pure do
      let (t, _) ← materialize oracle key m (.rootBit bit)
      annotate s!"bit {bit}, pk {hex t.pk}, m {hex t.m}"
      cover 1 "the first byte of the root" (bit / 8 = 0)
      cover 1 "the last byte of the root" (bit / 8 = N - 1)
      let (lean, calls) := runLogged (verify t.pk t.m t.sig)
      lean === false
      calls.count === 126
      let leanInputs ← hashInputs calls
      leanInputs.length === acceptingHashes
      let result ← verifierAnswers v t false
      usesRootGas result
      ensure (result.inputs == leanInputs)
        s!"the verifier hashes other inputs than the specification: {result.inputs.length} against \
          {leanInputs.length}"

/-! ### ABI edge cases against a decoder model

The model is the rule of `evm/README.md`: the canonical encoding of the three
lengths is answered, and every other call reverts. -/

/-- What is done to the canonical call data. -/
inductive AbiChange where
  | clean
  | flip (pos bit : Nat)
  | setByte (pos : Nat) (value : UInt8)
  | trailing (junk : List UInt8)
  | dropEnd (count : Nat)
  | offset (slot : Nat) (value : Nat)
  | length (slot : Nat) (value : Nat)
  | padding (pos : Nat) (value : UInt8)
  | gap (junk : List UInt8)
  | wrongLengths (pkLen mLen sigLen : Nat)
  | selector (pos : Nat) (value : UInt8)
  | value (wei : Nat)
  | reordered
  deriving Repr

def genAbiChange : Gen AbiChange := do
  let bit ← Gen.nat (.constant 0 7)
  let nonzero ← Gen.integral (.constant 1 255)
  Gen.frequency [
    (4, pure .clean),
    (3, do let pos ← Gen.nat (.constant 0 2595); pure (.flip pos bit)),
    (2, do let pos ← Gen.nat (.constant 0 2595); pure (.setByte pos nonzero)),
    (1, .trailing <$> genBytes (.linear 1 8)),
    (1, .dropEnd <$> Gen.nat (.constant 1 16)),
    (1, do
      let slot ← Gen.nat (.constant 0 2)
      .offset slot <$> Gen.element [0, 1, 0x20, 0x40, 0x60, 0xc0, 0x120, 0x140, 0x100,
        0x124, 0x200, 2 ^ 64 - 1, 2 ^ 256 - 1]),
    (1, do
      let slot ← Gen.nat (.constant 0 2)
      .length slot <$> Gen.element [0, 1, 39, 40, 41, 2263, 2264, 2265, 2 ^ 64, 2 ^ 256 - 1]),
    (1, do
      let pos ← Gen.choice [
        Gen.nat (.constant 0xac 0xc3),
        Gen.nat (.constant 0x10c 0x123),
        Gen.nat (.constant 0xa1c 0xa23)]
      pure (.padding pos nonzero)),
    (1, .gap <$> genBytes (.linear 1 32)),
    (1, do
      let pkLen ← Gen.element [0, 1, 39, 40, 41, 44]
      let mLen ← Gen.element [0, 1, 39, 40, 41, 44]
      let sigLen ← Gen.element [0, 1, 2263, 2264, 2265, 2300]
      pure (.wrongLengths pkLen mLen sigLen)),
    -- Other lengths whose encoding is as long as the canonical one: only the
    -- length words, and a padding byte if it is not zero, tell them apart.
    (1, do
      let pkLen ← Gen.element [33, 39, 40, 41, 64]
      let mLen ← Gen.element [33, 39, 40, 41, 64]
      let sigLen ← Gen.element [2241, 2263, 2264, 2265, 2272]
      pure (.wrongLengths pkLen mLen sigLen)),
    (1, do
      let pos ← Gen.nat (.constant 0 3)
      pure (.selector pos nonzero)),
    (1, .value <$> Gen.choice [
      pure 1, pure (10 ^ 18), Gen.nat (.exponential 2 (2 ^ 64 - 1))]),
    (1, pure .reordered)]

def applyAbiChange (selector : List UInt8) (t : Triple) : AbiChange → List UInt8 × Nat
  | .clean => (encodeCanonical selector t, 0)
  | .flip pos bit => ((encodeCanonical selector t).modify pos (· ^^^ (1 <<< bit.toUInt8)), 0)
  | .setByte pos value => ((encodeCanonical selector t).modify pos (fun _ => value), 0)
  | .trailing junk => (encodeCanonical selector t ++ junk, 0)
  | .dropEnd count =>
    let cd := encodeCanonical selector t
    (cd.take (cd.length - count), 0)
  | .offset slot value =>
    let cd := encodeCanonical selector t
    (cd.take (4 + 32 * slot) ++ word value ++ cd.drop (4 + 32 * (slot + 1)), 0)
  | .length slot value =>
    let cd := encodeCanonical selector t
    let startAt := match slot with | 0 => 0x64 | 1 => 0xc4 | _ => 0x124
    (cd.take startAt ++ word value ++ cd.drop (startAt + 32), 0)
  | .padding pos value =>
    ((encodeCanonical selector t).modify pos (fun _ => value), 0)
  | .gap junk =>
    let cd := encodeCanonical selector t
    let offsets := [intAt cd 4, intAt cd 36, intAt cd 68]
    let newHead := selector ++ word (offsets[0]! + junk.length) ++
      word (offsets[1]! + junk.length) ++ word (offsets[2]! + junk.length)
    (newHead ++ junk ++ cd.drop 100, 0)
  | .wrongLengths pkLen mLen sigLen =>
    let pk := (t.pk ++ List.replicate pkLen 0).take pkLen
    let m := (t.m ++ List.replicate mLen 0).take mLen
    let sig := (t.sig ++ List.replicate sigLen 0).take sigLen
    (encodeCanonical selector ⟨pk, m, sig⟩, 0)
  | .selector pos value =>
    let cd := encodeCanonical selector t
    (cd.take pos ++ [value] ++ cd.drop (pos + 1), 0)
  | .value wei => (encodeCanonical selector t, wei)
  | .reordered =>
    -- The tail of the key after the tail of the message, and the two offsets
    -- exchanged with them: a decoder that follows the offsets reads `t`.
    let cd := encodeCanonical selector ⟨t.m, t.pk, t.sig⟩
    (selector ++ word 0xc0 ++ word 0x60 ++ cd.drop 68, 0)
where
  intAt (bytes : List UInt8) (start : Nat) : Nat := toNat ((bytes.drop start).take 32)

def abiModel (v : Verifier) : Property IO :=
  propertyM do
    let oracle := v.oracle
    let selector := v.selector
    let index ← forAll (Gen.nat (.constant 0 2))
    let change ← forAll genAbiChange
    pure do
      let vectorText ← oracle.ask ["formalvector", toString index]
      match vectorText.splitOn "\t" with
      | [label_, pk, m, sig] =>
        match unhex? pk, unhex? m, unhex? sig with
        | some pk, some m, some sig =>
          let t : Triple := ⟨pk, m, sig⟩
          let (calldata, wei) := applyAbiChange selector t change
          annotate s!"{label_}, calldata length {calldata.length}, wei {wei}"
          let answer ← if wei = 0 then oracle.ask ["abi", hex calldata]
            else oracle.ask ["abi", hex calldata, toString wei]
          match change with
          | .clean =>
            label "the canonical call"
            cover 2 "the canonical call is accepted" (answer = "ok\ttrue" || answer = "ok\tfalse")
          | .flip .. => label "one bit of the call data flipped"
          | .setByte .. => label "one byte of the call data set"
          | .trailing _ => label "bytes after the call data"
          | .dropEnd _ => label "the tail cut short"
          | .offset .. => label "an offset word changed"
          | .length .. => label "a length word changed"
          | .padding .. => label "a byte that must be zero set"
          | .gap _ => label "a gap between the head and the tails"
          | .wrongLengths pkLen mLen sigLen =>
            label "another triple, in a valid ABI encoding"
            cover 1 "another triple in 2,596 bytes of call data"
              (calldata.length = 2596 &&
                (pkLen, mLen, sigLen) != (2 * N, MSG_LEN, SIG))
          | .selector .. => label "a byte of the selector changed"
          | .value _ => label "a call with value"
          | .reordered =>
            label "the tails of the key and the message exchanged"
          classify "the call reverts" (answer = "revert")
          -- The model states the checks of the code.  Upstream proves them to
          -- take exactly the ABI encoding of a key and a message of 40 bytes
          -- and a signature of 2,264: the encoder of this suite says so too.
          let part (start count : Nat) := (calldata.drop start).take count
          let read : Triple := ⟨part 0x84 40, part 0xe4 40, part 0x144 2264⟩
          let encoded :=
            read.exact && calldata == encodeCanonical selector read
          ensure ((answer != "revert") == (encoded && wei == 0))
            s!"the decoder model answers {(answer.splitOn "\t").head!}, and \
              the call data is {if encoded then "" else "not "}the encoding \
              of what it holds"
          if answer = "revert" then
            let result ← if wei = 0 then callVerifier oracle calldata
              else callWithValue oracle calldata wei
            reverted result
          else
            match answer.splitOn "\t" with
            | ["ok", expected] =>
              let result ← callVerifier oracle calldata
              result.status === "ok"
              result.output === word (if expected = "true" then 1 else 0)
              withinBounds v result
              classify "the call is accepted" (expected = "true")
              classify "the call is refused" (expected = "false")
            | _ => failWith s!"the oracle answered {answer.take 200}"
        | _, _, _ => failWith s!"the oracle answered {vectorText.take 200}"
      | _ => failWith s!"the oracle answered {vectorText.take 200}"

/-- The bytes of the canonical call data that belong to none of the three
arguments: the selector, the offsets, the lengths and the padding. -/
def outsideArguments : List Nat :=
  List.range 0x84 ++ List.range' 0xac 56 ++ List.range' 0x10c 56 ++
    List.range' 0xa1c 8

/-- The first and the last byte of each argument. -/
def argumentEnds : List Nat := [0x84, 0xab, 0xe4, 0x10b, 0x144, 0xa1b]

/-- Every bit of the canonical call data outside the three arguments, 2,016
of them: with that one bit changed the call reverts.  At the first and the
last byte of each argument a changed bit is a call that decodes, and it is
answered.  So is no call one byte shorter or longer. -/
def everyBitOutside (v : Verifier) : Property IO :=
  propertyM do
    pure do
      let oracle := v.oracle
      let vectorText ← oracle.ask ["formalvector", "0"]
      match (vectorText.splitOn "\t").drop 1 |>.mapM unhex? with
      | some [pk, m, sig] =>
        let calldata := encodeCanonical v.selector ⟨pk, m, sig⟩
        calldata.length === 2596
        outsideArguments.length === 252
        (← callVerifier oracle calldata).output === word 1
        let flipped (pos bit : Nat) :=
          callVerifier oracle (calldata.modify pos (· ^^^ (1 <<< bit.toUInt8)))
        for pos in outsideArguments do
          for bit in List.range 8 do
            let result ← flipped pos bit
            unless result.status == "revert" && result.gas == revertGas &&
                result.output.isEmpty && result.inputs.isEmpty do
              failWith s!"with bit {bit} of byte {pos} changed the call gives \
                {result.status} {hex result.output} for {result.gas} gas"
        for pos in argumentEnds do
          for bit in List.range 8 do
            let result ← flipped pos bit
            unless result.status == "ok" && result.output == word 0 do
              failWith s!"with bit {bit} of byte {pos} changed the call gives \
                {result.status} {hex result.output}"
        reverted (← callVerifier oracle calldata.dropLast)
        reverted (← callVerifier oracle (calldata ++ [0]))
      | _ => failWith s!"the oracle answered {vectorText.take 200}"

/-! ### The gas of the call and the kind of the call

The verifier reads its call data and the value of its call, and nothing of
the state, the caller or the gas left.  So a call answers the same with any
gas that is enough and through any call kind, and with too little gas it
fails whole: there is no gas at which it answers otherwise. -/

/-- The verifier with any gas: the answer it gives with gas to spare, for the
same gas and the same hashes, or out of gas with nothing returned.

The least gas that answers is the gas the call uses.  `answersAsSpec` and
`rootCompared` hold that gas to the model of the digits for a call that
reaches the root, and `reverted` to the gas of every revert, so one gas less
than the model says is out of gas. -/
def gasLimited (v : Verifier) : Property IO :=
  propertyM do
    let oracle := v.oracle
    let key ← forAll genKey
    let m ← forAllWith hex genMessage
    let change ← forAll genChange
    let limit ← forAll genGasLimit
    pure do
      let (t, _) ← materialize oracle key m change
      let calldata := encodeCanonical v.selector t
      let ample ← callVerifier oracle calldata
      let gas := limit.of ample.gas
      annotate s!"{gas} gas, and the call uses {ample.gas}"
      let frame ← runFrame oracle "direct" calldata gas 0
      limitedAs ample gas frame
      let short := gas < ample.gas
      cover 5 "the gas of the answer and no more" (gas = ample.gas)
      cover 5 "one gas short of the answer" (gas + 1 = ample.gas)
      cover 3 "out of gas after the last hash"
        (short && frame.result.inputs.length = acceptingHashes)
      classify "out of gas before any hash"
        (short && frame.result.inputs.isEmpty)
      classify "the call accepts with gas to spare" (ample.output = word 1)
      classify "the call reverts with gas to spare" (ample.status = "revert")

/-- The verifier entered by CALL, STATICCALL, DELEGATECALL and CALLCODE.

Its frame is that of the direct call: the answer, the gas and every KECCAK256
input, and with less gas than that it runs out as the direct call does.  The
caller reads the flag and the return data of that frame.  A value that the
frame sees makes it revert: one sent by CALL or CALLCODE, or under
DELEGATECALL the value of the caller's own call. -/
def callKinds (v : Verifier) : Property IO :=
  propertyM do
    let oracle := v.oracle
    let key ← forAll genKey
    let m ← forAllWith hex genMessage
    let change ← forAll genChange
    let (kind, wei) ← forAll genKind
    let limit ← forAll genKindLimit
    pure do
      let (t, _) ← materialize oracle key m change
      let calldata := encodeCanonical v.selector t
      let direct ← callVerifier oracle calldata
      label kind
      classify "the frame sees a value" (wei > 0)
      if wei > 0 then
        -- CALL and CALLCODE add a stipend to the gas of a call with value,
        -- so these frames are given gas to spare.
        let frame ← runFrame oracle kind calldata (GasLimit.ample.of 0) wei
        reverted frame.result
        frame.flag === some 0
        frame.returned === []
      else
        let gas := limit.of direct.gas
        annotate s!"{gas} gas, and the direct call uses {direct.gas}"
        let frame ← runFrame oracle kind calldata gas 0
        limitedAs direct gas frame
        frame.flag === some (if frame.result.status = "ok" then 1 else 0)
        frame.returned === frame.result.output
        cover 5 "the frame runs out of gas" (gas < direct.gas)
        cover 5 "the frame answers true" (frame.result.output = word 1)
        classify "the frame reverts" (frame.result.status = "revert")

/-- A frame of the verifier, however entered and with any gas, changes
nothing and reads its call alone.

The verifier and the forwarder hold a slot each in storage and in transient
storage before the call: they hold the same after, no log is made, no storage
key is read, the caller's under DELEGATECALL and CALLCODE included, and the
verifier's balance stays zero.  Every instruction that the frame ran is one
of `pureOpcode`. -/
def frameReadsItsCall (v : Verifier) : Property IO :=
  propertyM do
    let oracle := v.oracle
    let key ← forAll genKey
    let m ← forAllWith hex genMessage
    let change ← forAll genChange
    let (kind, wei) ← forAll genEntry
    let limit ← forAll genKindLimit
    pure do
      let (t, _) ← materialize oracle key m change
      let calldata := encodeCanonical v.selector t
      let direct ← callVerifier oracle calldata
      let gas := limit.of direct.gas
      annotate s!"{gas} gas, and the direct call uses {direct.gas}"
      let frame ← runFrame oracle kind calldata gas wei
      frame.changedNothing
      label kind
      classify "the frame sees a value" (wei > 0)
      classify "the frame runs out of gas" (frame.error = "OutOfGasError")
      cover 5 "the frame reaches the root"
        (frame.result.inputs.length = acceptingHashes)

end EvmProperty

open EvmProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let seed ← seedNumber
  let oracle ← Oracle.start "evm"
  let some selector := unhex? (← oracle.askIO ["selector"])
    | throw (IO.userError "the oracle gave no selector")
  let bound ← boundFrom oracle
  let v : Verifier := ⟨oracle, selector, bound⟩
  let d ← Deployment.load oracle
  let mode ← Mode.fromEnv
  let long := 300
  let quarter := max 25 (cases / 4)
  let ok ← checkSeeded seed "evm" [
    ("the Foundry and Lean vectors, hash by hash",
      (checkVectors v).withTests 1),
    ("the verifier answers as the specification, hash by hash",
      (((answersAsSpec v).withTests cases).withCoverFrom long).withShrinkTries
        40),
    ("a root one bit from the key's is refused at the root",
      (((rootCompared v).withTests (max 5 quarter)).withCoverFrom
        (max 25 (long / 4))).withShrinkTries 40),
    ("call data in the canonical and other encodings, against the decoder model",
      (((abiModel v).withTests cases).withCoverFrom long).withShrinkTries 40),
    ("one bit changed outside the three arguments, and the call reverts",
      (everyBitOutside v).withTests 1),
    ("with any gas the verifier answers as with gas to spare, or runs out",
      (((gasLimited v).withTests cases).withCoverFrom long).withShrinkTries
        40),
    ("through each call kind the verifier's frame is the direct one",
      (((callKinds v).withTests cases).withCoverFrom long).withShrinkTries
        40),
    ("a frame of the verifier changes nothing and reads its call alone",
      (((frameReadsItsCall v).withTests cases).withCoverFrom
        long).withShrinkTries 40),
    ("the bytecode files and the code hash of the library agree",
      (filesAgree d).withTests 1),
    ("the creation bytecode as a frame returns the runtime",
      (((initcodeFrame v d).withTests cases).withCoverFrom
        long).withShrinkTries 40),
    ("a creation leaves the runtime at its address, or nothing",
      (((creationLeavesRuntime v d).withTests cases).withCoverFrom
        long).withShrinkTries 40),
    ("the library takes the runtime alone for the verifier",
      (((codeHashChecked v d).withTests cases).withCoverFrom
        long).withShrinkTries 40),
    ("a call of an account that delegates to the verifier runs it",
      (((delegationRunsVerifier v d).withTests cases).withCoverFrom
        long).withShrinkTries 40),
    ("a caller left the least gas forwards the bound, and one less does not",
      (((forwardsTheBound v d).withTests cases).withCoverFrom
        long).withShrinkTries 40),
    ("the frame is the same at every fork from Shanghai on",
      (((sameOnEveryFork v d).withTests quarter).withCoverFrom
        long).withShrinkTries 40),
    ("before Shanghai the verifier and its constructor stop at PUSH0",
      (beforeShanghai v d).withTests 1),
    ("what the keys have signed is what the three verifiers take",
      signed mode v cases)] select
  pure (if ok then 0 else 1)
