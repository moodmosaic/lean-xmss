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
  count : Nat := 0
  made : Array Base := #[]
  used : List (String × Nat) := []
  deriving Inhabited

structure Context where
  oracle : Oracle
  selector : List UInt8
  bound : Nat

def Key.signName (key : Key) : String := s!"{key.seed}:{key.first}:{key.last}"

def World.accepts (world : World) (pk m sig : List UInt8) : Bool :=
  world.made.any fun base => base.pk == pk && base.m == m && base.sig == sig

def judge (ctx : Context) (world : World) (pk m sig : List UInt8) : TestT IO Bool := do
  let expected := world.accepts pk m sig
  run (verify pk m sig) === expected
  let answer ← ctx.oracle.ask ["verify", hex pk, hex m, hex sig]
  (answer.splitOn "\t").head? === some (if expected then "true" else "false")
  let result ← callVerifier ctx.oracle (encodeCanonical ctx.selector ⟨pk, m, sig⟩)
  result.status === "ok"
  result.output === word (if expected then 1 else 0)
  ensure (result.gas + callOverhead ≤ ctx.bound)
    s!"the call uses {result.gas + callOverhead} gas, and the bound is {ctx.bound}"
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
  next _ c world :=
    { world with count := world.count + 1, used := (c.key.signName, c.leaf) :: world.used }
  check _ c world :=
    c.key.first ≤ c.leaf && c.leaf ≤ c.key.last &&
      !world.used.contains (c.key.signName, c.leaf)
  apply ctx c world := do
    let seed := hex (List.replicate 32 c.key.seed)
    let (pk, sig) ← askTriple ctx.oracle
      ["sign", seed, toString c.key.first, toString c.key.last, toString c.leaf, hex c.m]
    let base : Base := ⟨c.key, pk, c.m, c.leaf, sig⟩
    let world := { world with made := world.made.push base }
    (← judge ctx world pk c.m sig) === true
    pure world

/-- The same key and message at the next randomizer with digit sum T. -/
structure ResignCmd where
  i : Nat
  skip : Nat

instance : Command ResignCmd World Context IO where
  label c := s!"signature {c.i} again at randomizer {c.skip + 1} after its own"
  build _ := ResignCmd.mk 0 <$> Gen.nat (.constant 1 2)
  buildIn _ world :=
    ResignCmd.mk <$> Gen.nat (.constant 0 (max 0 (world.count - 1))) <*> Gen.nat (.constant 1 2)
  next _ _ world := { world with count := world.count + 1 }
  check _ c world := c.i < world.count
  apply ctx c world := do
    let base := world.made[c.i]!
    let seed := hex (List.replicate 32 base.key.seed)
    let (pk, sig) ← askTriple ctx.oracle
      ["resign", seed, toString base.key.first, toString base.key.last, toString base.leaf,
        hex base.m, toString c.skip]
    ensure (sig != base.sig) "the signature at another randomizer is the same bytes"
    let added : Base := ⟨base.key, pk, base.m, base.leaf, sig⟩
    let world := { world with made := world.made.push added }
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
    (← judge ctx world base.pk base.m (flipBit base.sig c.pos c.bit)) === false
    pure world

def script : List (Context → World → Gen (CommandWrapper World IO)) :=
  [Command.gen SignCmd, Command.gen SignCmd, Command.gen ResignCmd, Command.gen ResignCmd,
    Command.gen TamperCmd, Command.gen TamperCmd, Command.gen SignCmd]

/-- Two signatures of one key at leaves 0 and 1, before the script. -/
def firstSignatures (ctx : Context) (world : World) : TestT IO World := do
  let key : Key := ⟨0, 0, 15⟩
  let seed := hex (List.replicate 32 key.seed)
  ([0, 1] : List Nat).foldlM (init := world) fun world leaf => do
    let m := (List.range MSG_LEN).map fun j => (leaf + j).toUInt8
    let (pk, sig) ← askTriple ctx.oracle
      ["sign", seed, toString key.first, toString key.last, toString leaf, hex m]
    let base : Base := ⟨key, pk, m, leaf, sig⟩
    let made := world.made.push base
    let used := (key.signName, leaf) :: world.used
    let world := { world with count := world.count + 1, made := made, used := used }
    (← judge ctx world pk m sig) === true
    pure world

def signed (mode : Mode) (ctx : Context) (sequences : Nat) : Property IO :=
  let run := scenarioFrom (pure { count := 0, made := #[], used := [] }) mode ctx script
    (range := .constant 1 7) (setup := firstSignatures ctx)
  match mode with
  | .deterministic => run.withCoverFrom 2
  | .madhouse => (run.withTests sequences).withCoverFrom 100

end EvmProperty
