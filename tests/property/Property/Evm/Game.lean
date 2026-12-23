import Property.Evm.Call
import Hedgehog

/-!
# What a key has signed: a model, and commands on it

A verifier takes a signature and keeps no state.  What a set of keys has
signed is a state: which leaf indices were used, which signatures were
made.  The model here is that state, and its answer for any bytes is that
they are a signature made.

The commands sign a fresh leaf of a key, sign the same message again at
another randomizer, and flip a bit; after each, the specification, the
Python reference and the EVM verifier are all asked and must answer as the
model.  The commands are types with a `Command` instance each, and
`scenarioFrom` runs them once, in order, or in random sequences when the
environment has `MADHOUSE=1`.

A fresh leaf is signed by `xmss.sign` itself; only a signature at a later
randomizer, which `xmss.sign` does not make, comes from the oracle's own
search.

Commands are generated before any runs, each for the state that `next` of
the commands before it gives.  `apply` returns that same state with the bytes
added: a command that kept `count` as it was would leave every later command
on a signature it does not see, skipped by its `check`.
-/

open Hedgehog Support

namespace EvmProperty

open leanXMSS leanXMSS.Spec

structure Base where
  key : Key
  pk : List UInt8
  m : List UInt8
  leaf : Nat
  sig : List UInt8
  deriving Inhabited

structure World where
  /-- The number of signatures made.  It is known before a command runs, so
  the commands after it are generated for it. -/
  count : Nat := 0
  /-- The leaf indices signed at, of each key; known as `count` is. -/
  used : List (String × Nat) := []
  /-- The signatures made, in order: `count` of them once a command ran. -/
  made : Array Base := #[]
  deriving Inhabited

abbrev Context := Verifier

def Key.signName (key : Key) : String := s!"{key.seed}:{key.first}:{key.last}"

def World.accepts (world : World) (pk m sig : List UInt8) : Bool :=
  world.made.any fun base => base.pk == pk && base.m == m && base.sig == sig

/-- The state once a key signs at a leaf, before the bytes are known. -/
def World.signs (world : World) (key : Key) (leaf : Nat) : World :=
  let name := (key.signName, leaf)
  { world with
    count := world.count + 1
    used := if world.used.contains name then world.used
      else name :: world.used }

/-- The state once that signature is made. -/
def World.add (world : World) (base : Base) : World :=
  { world.signs base.key base.leaf with made := world.made.push base }

/-- The signature of a key at a leaf, from the reference signer. -/
def signAt (ctx : Context) (key : Key) (leaf : Nat) (m : List UInt8) :
    TestT IO Base := do
  let seed := hex (List.replicate 32 key.seed)
  let (pk, sig) ← askTriple ctx.oracle ["signref", seed, toString key.first,
    toString key.last, toString leaf, hex m]
  pure ⟨key, pk, m, leaf, sig⟩

def judge (ctx : Context) (world : World) (pk m sig : List UInt8) : TestT IO Bool := do
  world.made.size === world.count
  let expected := world.accepts pk m sig
  run (verify pk m sig) === expected
  let answer ← ctx.oracle.ask ["verify", hex pk, hex m, hex sig]
  (answer.splitOn "\t").head? === some (if expected then "true" else "false")
  let _ ← verifierAnswers ctx ⟨pk, m, sig⟩ expected
  pure expected

def genSmallKey : Gen Key := do
  let seed ← Gen.integral (.constant 0 1)
  pure ⟨seed, 0, 15⟩

/-- A key signs a message at a leaf index its state has not used. -/
structure SignCmd where
  key : Key
  leaf : Nat
  m : List UInt8

instance : Command SignCmd World Context IO where
  label c := s!"sign {hex c.m} at leaf {c.leaf} of key {c.key.signName}"
  build _ := SignCmd.mk <$> genSmallKey <*> Gen.nat (.constant 0 15) <*> genMessage
  buildIn _ world := do
    let key ← genSmallKey
    let unused := (List.range (key.last - key.first + 1)).filterMap fun i =>
      let leaf := key.first + i
      if world.used.contains (key.signName, leaf) then none else some leaf
    let leaf ← if unused.isEmpty then Gen.nat (.constant key.first key.last)
      else Gen.element unused
    let m ← genMessage
    pure ⟨key, leaf, m⟩
  next _ c world := world.signs c.key c.leaf
  check _ c world :=
    c.key.first ≤ c.leaf && c.leaf ≤ c.key.last &&
      !world.used.contains (c.key.signName, c.leaf)
  apply ctx c world := do
    let base ← signAt ctx c.key c.leaf c.m
    let world := world.add base
    (← judge ctx world base.pk c.m base.sig) === true
    pure world

/-- The same key and message at a later randomizer with digit sum T: the
first or the second after the randomizer of the signature. -/
structure ResignCmd where
  i : Nat
  skip : Nat

instance : Command ResignCmd World Context IO where
  label c := s!"signature {c.i} again at randomizer {c.skip} after its own"
  build _ := ResignCmd.mk 0 <$> Gen.nat (.constant 1 2)
  buildIn _ world :=
    ResignCmd.mk <$> Gen.nat (.constant 0 (max 0 (world.count - 1))) <*> Gen.nat (.constant 1 2)
  next _ _ world := { world with count := world.count + 1 }
  check _ c world := c.i < world.count
  apply ctx c world := do
    let base := world.made[c.i]!
    cover 10 "a signature made by a command is signed again or changed"
      (c.i ≥ 2)
    let seed := hex (List.replicate 32 base.key.seed)
    let (pk, sig) ← askTriple ctx.oracle
      ["signafter", seed, toString base.key.first, toString base.key.last,
        toString base.leaf, hex base.m, hex ((base.sig.drop 4).take N),
        toString c.skip]
    ensure (sig != base.sig) "the signature at another randomizer is the same bytes"
    let world := world.add ⟨base.key, pk, base.m, base.leaf, sig⟩
    (← judge ctx world pk base.m sig) === true
    (← judge ctx world base.pk base.m base.sig) === true
    pure world

/-- A bit of a signature made is flipped. -/
structure TamperCmd where
  i : Nat
  pos : Nat
  bit : Nat

instance : Command TamperCmd World Context IO where
  label c := s!"signature {c.i} with bit {c.bit} of byte {c.pos} flipped"
  build _ :=
    TamperCmd.mk 0 <$> Gen.nat (.constant 0 (SIG - 1)) <*> Gen.nat (.constant 0 7)
  buildIn _ world :=
    TamperCmd.mk <$> Gen.nat (.constant 0 (max 0 (world.count - 1))) <*>
      Gen.nat (.constant 0 (SIG - 1)) <*> Gen.nat (.constant 0 7)
  check _ c world := c.i < world.count
  apply ctx c world := do
    let base := world.made[c.i]!
    cover 10 "a signature made by a command is signed again or changed"
      (c.i ≥ 2)
    (← judge ctx world base.pk base.m (flipBit base.sig c.pos c.bit)) === false
    pure world

def script : List (Context → World → Gen (CommandWrapper World IO)) :=
  [Command.gen SignCmd, Command.gen SignCmd, Command.gen ResignCmd, Command.gen ResignCmd,
    Command.gen TamperCmd, Command.gen TamperCmd, Command.gen SignCmd]

/-- The key of the first two signatures. -/
def firstKey : Key := ⟨0, 0, 15⟩

/-- The state that the commands are generated from: two signatures of one key
at leaves 0 and 1, which `firstSignatures` makes before the first command. -/
def World.start : World := ({} : World).signs firstKey 0 |>.signs firstKey 1

/-- The two signatures of the start state. -/
def firstSignatures (ctx : Context) (world : World) : TestT IO World := do
  let world ← ([0, 1] : List Nat).foldlM (init := world) fun world leaf => do
    let m := (List.range MSG_LEN).map fun j => (leaf + j).toUInt8
    let base ← signAt ctx firstKey leaf m
    pure { world with made := world.made.push base }
  for base in world.made do
    (← judge ctx world base.pk base.m base.sig) === true
  pure world

def signed (mode : Mode) (ctx : Context) (sequences : Nat) : Property IO :=
  let run := scenarioFrom (pure World.start) mode ctx script
    (range := .constant 1 7) (setup := firstSignatures ctx)
  match mode with
  | .deterministic => run.withCoverFrom 2
  | .madhouse => (run.withTests sequences).withCoverFrom 100

end EvmProperty
