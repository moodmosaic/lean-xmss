import Scheme.Spec

/-!
# The scheme, run over Keccak-f[1600]

`Scheme/Spec.lean` writes the scheme over the oracles of the model.

Here the permutation oracle is answered by `Keccak.keccakF1600`, so a
computation of the scheme gives bytes.

A run can also count its calls of the permutation, or keep them, so that a test
reads the inputs of every hash.

The scheme makes no inverse call and draws no coin; both are answered and
counted as misuse.
-/

open OracleComp OracleSpec

namespace Support

open leanXMSS leanXMSS.Model leanXMSS.Spec

/-- The model's oracles answered by Keccak-f[1600]. -/
def keccakF : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- A computation of the scheme, run over Keccak-f[1600]. -/
def run {α : Type} (x : Perm α) : α := Id.run (simulateQ keccakF x)

/-- What a run did besides its answer. -/
structure Calls where
  /-- The calls of the permutation: the input and the output of each, in order. -/
  forward : Array (KeccakState × KeccakState) := #[]
  /-- The number of calls of the permutation. -/
  count : Nat := 0
  /-- Coins and inverse calls, which the scheme never asks for. -/
  other : Nat := 0

/-- The oracles answered by Keccak-f[1600], counting the calls. -/
def countingF : QueryImpl RandomPermutationOracles (StateM Calls)
  | .inl n => do
    modify fun calls => { calls with other := calls.other + 1 }
    pure (0 : Fin (n + 1))
  | .inr (.forward x) => do
    modify fun calls => { calls with count := calls.count + 1 }
    pure (Keccak.keccakF1600 x)
  | .inr (.inverse y) => do
    modify fun calls => { calls with other := calls.other + 1 }
    pure y

/-- The oracles answered by Keccak-f[1600], keeping every call. -/
def loggingF : QueryImpl RandomPermutationOracles (StateM Calls)
  | .inl n => do
    modify fun calls => { calls with other := calls.other + 1 }
    pure (0 : Fin (n + 1))
  | .inr (.forward x) => do
    let y := Keccak.keccakF1600 x
    modify fun calls => { calls with count := calls.count + 1, forward := calls.forward.push (x, y) }
    pure y
  | .inr (.inverse y) => do
    modify fun calls => { calls with other := calls.other + 1 }
    pure y

/-- The oracles answered by Keccak-f[1600], keeping every call, up to the
call numbered `limit`.  That call is kept and the run ends at it, before the
computation does anything with its answer. -/
def stoppingF (limit : Nat) :
    QueryImpl RandomPermutationOracles (ExceptT Unit (StateM Calls))
  | .inl n => do
    modify fun calls => { calls with other := calls.other + 1 }
    pure (0 : Fin (n + 1))
  | .inr (.forward x) => do
    let y := Keccak.keccakF1600 x
    modify fun calls =>
      { calls with
        count := calls.count + 1, forward := calls.forward.push (x, y) }
    if (← get).count ≥ limit then throw () else pure y
  | .inr (.inverse y) => do
    modify fun calls => { calls with other := calls.other + 1 }
    pure y

/-- A run and the number of its calls of the permutation. -/
def runCounted {α : Type} (x : Perm α) : α × Calls := (simulateQ countingF x).run {}

/-- A run and its calls of the permutation. -/
def runLogged {α : Type} (x : Perm α) : α × Calls := (simulateQ loggingF x).run {}

/-- The first `limit` calls of the permutation of a run, which is stopped at
the last of them.  A computation too long to finish can be read this far. -/
def runFirst {α : Type} (limit : Nat) (x : Perm α) : Calls :=
  ((simulateQ (stoppingF limit) x).run.run {}).2

/-! ### The hash inputs of a run, read back from its calls of the permutation

A sponge starts from the zero state, so the first call of a hash has zero
capacity lanes (17 to 24), and a later call of the same hash has the capacity
of the output before it.

The block absorbed by a call is the rate of its input, XORed with the rate of
the output before it when the hash goes on.
-/

/-- The 136 bytes of the rate of a state. -/
def rateOf (state : KeccakState) : List UInt8 :=
  (List.range 17).flatMap fun i => Keccak.wordBytes (Keccak.lane state i)

/-- Whether the capacity of a state is zero: the first block of a hash. -/
def startsHash (state : KeccakState) : Bool :=
  (List.range 8).all fun i => Keccak.lane state (17 + i) == 0

/-- The padded inputs of the hashes of a run, each the blocks it absorbed, in
the order of the calls.

A call after the last absorbed block of a SHAKE256 read absorbs a zero block
and is kept as one. -/
def paddedInputs (calls : Calls) : List (List UInt8) :=
  let step (acc : List (List UInt8) × Option KeccakState) (call : KeccakState × KeccakState) :=
    let (input, output) := call
    match acc with
    | (done, some before) =>
      if startsHash input then (rateOf input :: done, some output)
      else
        let block := (rateOf input).zipWith (· ^^^ ·) (rateOf before)
        match done with
        | current :: rest => ((current ++ block) :: rest, some output)
        | [] => ([block], some output)
    | (done, none) => (rateOf input :: done, some output)
  (calls.forward.foldl step ([], none)).1.reverse

/-- A padded Keccak-256 input without its padding `0x01 ‖ 0^* ‖ 0x80`, or none
if it does not end in one. -/
def unpadKeccak (padded : List UInt8) : Option (List UInt8) :=
  match padded.reverse with
  | [] => none
  | last :: rest =>
    if last == 0x81 then some rest.reverse
    else if last != 0x80 then none
    else
      match rest.dropWhile (· == 0) with
      | 0x01 :: message => some message.reverse
      | _ => none

/-- The Keccak-256 inputs of a run of the specification, in order. -/
def hashInputs (calls : Calls) : Except String (List (List UInt8)) :=
  match (paddedInputs calls).mapM unpadKeccak with
  | some inputs => .ok inputs
  | none => .error "a call of the permutation is not part of a Keccak-256 hash"

end Support
