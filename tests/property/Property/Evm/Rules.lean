import Property.Evm.Creation
import Hedgehog

/-!
# The rules around a call of the verifier: the gas a caller forwards, the forks

Upstream's pull request 64 proves a bound on the gas of the verifier's code,
19,847, and checks on EthLib's rule of EIP-150 that 20,262 gas before a warm
call, and 22,762 before a cold one, are the least that forward it.  Its main
theorem is stated from Shanghai on.

Here a forwarder in the Python execution specs is left a chosen amount of gas
at its call, and the same frame runs at every fork that the specs hold.
-/

open Hedgehog Support

namespace EvmProperty

open leanXMSS leanXMSS.Spec

/-- The cost of the access to a warm address and to a cold one (EIP-2929). -/
def warmAccess : Nat := 100

def coldAccess : Nat := 2600

/-- The least gas before a warm call, and before a cold one, that forwards
the bound. -/
def warmForward : Nat := 20262

def coldForward : Nat := 22762

/-- What a call that asks for all gas passes on (EIP-150): what is left after
the access, less a 64th of it. -/
def forwarded (before access : Nat) : Nat :=
  let left := before - access
  left - left / 64

/-- The gas before the call, from the least amount: that amount and one less
most often, and up to 3,000 below or above. -/
def genForwardLimit : Gen GasLimit :=
  Gen.frequency [
    (3, pure .exact), (3, pure (.below 1)),
    (2, .below <$> Gen.nat (.constant 2 3000)),
    (2, .above <$> Gen.nat (.constant 1 3000))]

/-- A caller that has a chosen amount of gas left at its call of the verifier
and asks for all of it.

The frame of the verifier gets what EIP-150 passes on.  From 20,262 gas
before a warm call, and 22,762 before a cold one, that is 19,847, and from
one less it is 19,846.  The call the frame was given then runs as it does
with that gas: with 19,847 or more it answers, since no call uses more. -/
def forwardsTheBound (v : Verifier) (d : Deployment) : Property IO :=
  propertyM do
    let oracle := v.oracle
    let fork ← forAll (Gen.element d.forks)
    let kind ← forAll
      (Gen.element ["staticcall", "call", "delegatecall", "callcode"])
    let cold ← forAll Gen.bool
    let limit ← forAll genForwardLimit
    let key ← forAll genKey
    let m ← forAllWith hex genMessage
    let change ← forAll genChange
    pure do
      let access := if cold then coldAccess else warmAccess
      let least := if cold then coldForward else warmForward
      let before := limit.of least
      let (t, _) ← materialize oracle key m change
      let calldata := encodeCanonical v.selector t
      let direct ← callVerifier oracle calldata
      let answer ← oracle.ask ["forward", fork, kind, hex calldata,
        toString before, if cold then "cold" else "warm"]
      match answer.splitOn "\t" with
      | [left, got, status, output, used, inputs, error] =>
        match left.toNat?, got.toNat?, unhex? output, used.toNat?,
          parseInputs inputs with
        | some left, some got, some output, some used, some inputs =>
          annotate s!"{before} gas before the call, {got} for the frame"
          label kind
          classify "a cold address" cold
          cover 5 "the least amount that forwards the bound" (before = least)
          cover 5 "one gas less than that" (before + 1 = least)
          cover 5 "the frame gets the bound or more" (got ≥ gasBound)
          left === before
          got === forwarded before access
          if before = least then got === gasBound
          if before + 1 = least then got === gasBound - 1
          ensure (direct.gas ≤ gasBound)
            s!"the call uses {direct.gas} gas, and the bound is {gasBound}"
          let frame : Frame :=
            ⟨⟨status, output, used, inputs⟩, error, none, [], "-", []⟩
          limitedAs direct got frame
          if got ≥ gasBound then
            ensure (status != "halt")
              s!"with {got} gas forwarded the call fails: {error}"
        | _, _, _, _, _ => failWith s!"the oracle answered {answer.take 200}"
      | _ => failWith s!"the oracle answered {answer.take 200}"

/-! ### The forks -/

/-- The first field of two answers of the oracle that differs. -/
def firstDifference (one other : String) : String :=
  let names := ["status", "output", "gas", "hash inputs", "error", "flag",
    "return data", "changes", "instructions"]
  let pairs := (one.splitOn "\t").zip (other.splitOn "\t")
  match (names.zip pairs).find? (fun (_, a, b) => a != b) with
  | some (name, a, b) => s!"{name}: {a.take 80} and {b.take 80}"
  | none => "another number of fields"

/-- The frame of the verifier is the same at every fork from Shanghai on:
the answer, the output, the gas, every KECCAK256 input and every instruction
run, however it is entered and with any gas.  The fork of the other
properties, Prague, is one of them. -/
def sameOnEveryFork (v : Verifier) (d : Deployment) : Property IO :=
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
      label kind
      classify "the frame sees a value" (wei > 0)
      classify "the frame runs out of gas" (wei = 0 && gas < direct.gas)
      let words := [kind, hex calldata, toString gas, toString wei]
      let here ← oracle.ask ("frame" :: words)
      ensure (!here.startsWith "error") s!"the oracle answered {here}"
      for fork in d.forks do
        let there ← oracle.ask (["at", fork, "runtime"] ++ words)
        ensure (there == here)
          s!"at {fork} the frame differs in {firstDifference there here}"

/-- Before Shanghai there is no PUSH0, the second instruction of the
verifier and the seventh of its constructor: a call fails there with all its
gas, and a creation makes nothing. -/
def beforeShanghai (v : Verifier) (d : Deployment) : Property IO :=
  propertyM do
    pure do
      let oracle := v.oracle
      let gas := GasLimit.ample.of 0
      d.before === "paris"
      d.runtime[1]? === some 0x5f
      d.initcode[10]? === some 0x5f
      let vectorText ← oracle.ask ["formalvector", "0"]
      match (vectorText.splitOn "\t").drop 1 |>.mapM unhex? with
      | some [pk, m, sig] =>
        let calldata := encodeCanonical v.selector ⟨pk, m, sig⟩
        let frame ← askFrame oracle ["at", d.before, "runtime", "direct",
          hex calldata, toString gas, "0"]
        frame.result.status === "halt"
        frame.error === "InvalidOpcode"
        frame.result.output === []
        frame.result.gas === gas
        frame.result.inputs.length === 0
        frame.opcodes === ["CALLVALUE"]
      | _ => failWith s!"the oracle answered {vectorText.take 200}"
      for wei in [0, 1] do
        let made ← runCreation oracle d.before "tx" [] 0 gas wei []
        made.made === true
        made.status === "halt"
        made.error === "InvalidOpcode"
        made.used === gas
        made.code === []

end EvmProperty
