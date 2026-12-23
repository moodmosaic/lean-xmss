import Property.Evm.Call
import Hedgehog

/-!
# What a key has signed: a model, and commands on it

A verifier takes a signature and keeps no state.  What a set of keys has
signed is a state: which leaf indices were used, which signatures were
made.  The model here is that state, and its answer for any bytes is that
they are a signature made.

The commands sign a fresh leaf of a key, sign the same message again at
another randomizer, sign another message at a leaf already used, present a
signature to another key, change a length, ask for a signature that the
signer refuses, and flip a bit; after each, the specification, the Python
reference and the EVM verifier are all asked and must answer as the model.

The commands are types with a `Command` instance each, and `scenarioFrom` runs
them once, in order, or in random sequences when the environment has
`MADHOUSE=1`.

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
  /-- The leaf indices at which a key signed two messages. -/
  reused : List (String × Nat) := []
  /-- The requests that the signer refused. -/
  refused : Nat := 0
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

/-- The state once that signature is made.  A leaf that has signed another
message is kept as reused. -/
def World.add (world : World) (base : Base) : World :=
  let name := (base.key.signName, base.leaf)
  let again := world.made.any fun other =>
    (other.key.signName, other.leaf) == name && other.m != base.m
  { world.signs base.key base.leaf with
    made := world.made.push base
    reused := if again && !world.reused.contains name
      then name :: world.reused else world.reused }

/-- A command on signature `i`: the first two are those of the setup, and
the others were made by commands before this one. -/
def onMade (i : Nat) : TestT IO Unit :=
  cover 10 "a command acts on a signature that a command made" (i ≥ 2)

/-- The signature of a key at a leaf, from the reference signer. -/
def signAt (ctx : Context) (key : Key) (leaf : Nat) (m : List UInt8) :
    TestT IO Base := do
  let seed := hex (List.replicate 32 key.seed)
  let (pk, sig) ← askTriple ctx.oracle ["signref", seed, toString key.first,
    toString key.last, toString leaf, hex m]
  pure ⟨key, pk, m, leaf, sig⟩

/-- What holds of the model after every command: it has the signatures it
counted, each at a leaf it holds as used, and two messages at each leaf it
holds as reused. -/
def World.sound (world : World) : Bool :=
  world.made.size == world.count &&
    world.made.all (fun base =>
      world.used.contains (base.key.signName, base.leaf)) &&
    world.reused.all fun name =>
      (world.made.filter fun base =>
        (base.key.signName, base.leaf) == name).any fun base =>
          world.made.any fun other =>
            (other.key.signName, other.leaf) == name && other.m != base.m

def judge (ctx : Context) (world : World) (pk m sig : List UInt8) : TestT IO Bool := do
  ensure world.sound "the model lost count of what was signed"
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
    onMade c.i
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

/-- The chain values of a signature, one for each chain. -/
def chainValues (sig : List UInt8) : List (List UInt8) :=
  chunks ((sig.drop (4 + N)).take (V * N)) N

/-- A second message at a leaf already signed at.

The scheme is stateful: a one-time key that signs two messages opens its
chains at two sets of digits, and a forger may combine them.  Neither the
signer nor a verifier sees it, so this is not refused.  The model keeps both
signatures and the reuse, both must verify, and each must be a signature of
the same one-time key: a chain value of one, walked to the digit of the other,
is the other's. -/
structure ReuseCmd where
  i : Nat
  m : List UInt8

instance : Command ReuseCmd World Context IO where
  label c := s!"the message {hex c.m} at the leaf of signature {c.i}"
  build _ := ReuseCmd.mk 0 <$> genMessage
  buildIn _ world :=
    ReuseCmd.mk <$> Gen.nat (.constant 0 (max 0 (world.count - 1))) <*>
      genMessage
  next _ _ world := { world with count := world.count + 1 }
  check _ c world := c.i < world.count
  apply ctx c world := do
    let base := world.made[c.i]!
    onMade c.i
    -- A message other than the one signed there.
    let m := if c.m == base.m then flipBit c.m 0 0 else c.m
    let again ← signAt ctx base.key base.leaf m
    again.pk === base.pk
    ensure (again.sig != base.sig)
      "another message at a leaf has the signature of the first"
    let world := world.add again
    ensure (world.reused.contains (base.key.signName, base.leaf))
      "the model did not keep the reuse"
    (← judge ctx world again.pk m again.sig) === true
    (← judge ctx world base.pk base.m base.sig) === true
    (← judge ctx world base.pk base.m again.sig) === false
    (← judge ctx world base.pk m base.sig) === false
    let P := base.pk.take N
    let root := base.pk.drop N
    let x := run (digits P root base.leaf base.m ((base.sig.drop 4).take N))
    let y := run (digits P root base.leaf m ((again.sig.drop 4).take N))
    let pairs := (chainValues base.sig).zip (chainValues again.sig)
    for ((a, b), i) in pairs.zipIdx do
      let (xi, yi) := (x.getD i 0, y.getD i 0)
      let (start, stop) := if xi ≤ yi then (a, b) else (b, a)
      ensure (run (chain P base.leaf i start (min xi yi) (max xi yi)) == stop)
        s!"chain {i} of the two signatures is not of one one-time key"
    cover 10 "a leaf signs two messages" true
    pure world

/-- The ranges of the keys that a command makes beside a key, of its seed:
within its sixteen leaves, around them, across their end and past them. -/
def siblingRanges : List (Nat × Nat) :=
  [(0, 7), (0, 31), (4, 11), (8, 23), (16, 31)]

/-- A signature made under one key, presented to another: a key of the same
seed over another range, or a key of another seed.

A seed makes one key, and upstream says never to make two.  Here two are
made, to see what the three implementations do.  `P` is read from SHAKE256 of
the seed with the first and the last leaf index of the key, so two keys of
one seed over two ranges have two `P`, and with them other one-time keys,
nodes and roots, at a leaf and on a path that both ranges hold too.  The
digest hashes `P` and the root.  So the model's answer is the one it has for
any bytes: a signature under one key is none under the other.

The key of the same seed then signs the same message, at the same leaf when
its range holds it.  The two signatures must share no chain value, and
neither verifies with the path of the other. -/
structure PresentCmd where
  i : Nat
  kind : Nat

instance : Command PresentCmd World Context IO where
  label c := s!"signature {c.i} under another key, kind {c.kind}"
  build _ := PresentCmd.mk 0 <$> Gen.nat (.constant 0 5)
  buildIn _ world :=
    PresentCmd.mk <$> Gen.nat (.constant 0 (max 0 (world.count - 1))) <*>
      Gen.nat (.constant 0 5)
  next _ c world :=
    if c.kind < 4 then { world with count := world.count + 1 } else world
  check _ c world := c.i < world.count
  apply ctx c world := do
    let base := world.made[c.i]!
    onMade c.i
    let ranges := siblingRanges.filter
      (· != (base.key.first, base.key.last))
    let (first, last) := ranges.getD (c.kind % ranges.length) (0, 7)
    let otherSeed : UInt8 := if base.key.seed = 0 then 1 else 0
    let key : Key := match c.kind with
      | 4 => ⟨otherSeed, base.key.first, base.key.last⟩
      | 5 => ⟨otherSeed, 16, 31⟩
      | _ => ⟨base.key.seed, first, last⟩
    let seed := hex (List.replicate 32 key.seed)
    let pk ← ctx.oracle.askBytes
      ["pk", seed, toString key.first, toString key.last]
    classify "a key of the same seed over another range" (c.kind < 4)
    classify "a key of another seed" (c.kind ≥ 4)
    ensure (pk.take N != base.pk.take N) "two keys have one P"
    ensure (pk.drop N != base.pk.drop N) "two keys have one root"
    (← judge ctx world pk base.m base.sig) === false
    if c.kind ≥ 4 then pure world else
    let shared := key.first ≤ base.leaf && base.leaf ≤ key.last
    let other ← signAt ctx key (if shared then base.leaf else key.first) base.m
    other.pk === pk
    let world := world.add other
    (← judge ctx world pk base.m other.sig) === true
    (← judge ctx world base.pk base.m other.sig) === false
    cover 3 "two keys of one seed sign at one leaf" shared
    if shared then
      let pairs := (chainValues base.sig).zip (chainValues other.sig)
      ensure (pairs.all fun (a, b) => a != b)
        "two keys of one seed open the same chain value at a leaf"
      let cut := 4 + N + V * N
      (← judge ctx world base.pk base.m
        (base.sig.take cut ++ other.sig.drop cut)) === false
      (← judge ctx world pk base.m
        (other.sig.take cut ++ base.sig.drop cut)) === false
    pure world

/-- How a key, a message or a signature gets another length. -/
inductive Resize where
  | append (bytes : List UInt8)
  | dropLast (count : Nat)
  | dropFirst (count : Nat)
  deriving Repr

def Resize.of : Resize → List UInt8 → List UInt8
  | .append bytes, x => x ++ bytes
  | .dropLast count, x => x.take (x.length - count)
  | .dropFirst count, x => x.drop count

/-- Zero bytes at the end most often: up to 24 after a key or a message and
up to 8 after a signature fall where the canonical call has its padding, so
the call data differs from that of the signature made in a length word
alone. -/
def genResize : Gen Resize :=
  Gen.frequency [
    (3, (fun n => .append (List.replicate n 0)) <$> Gen.nat (.constant 1 8)),
    (1, .append <$> genBytes (.linear 1 40)),
    (2, .dropLast <$> Gen.nat (.constant 1 8)),
    (1, .dropFirst <$> Gen.nat (.constant 1 4))]

/-- The key, the message or the signature of a signature made, at another
length.  The model has signed no such bytes.  The specification and the
Python reference answer false, and the EVM verifier reverts with no data. -/
structure LengthCmd where
  i : Nat
  part : Nat
  resize : Resize

instance : Command LengthCmd World Context IO where
  label c :=
    let part := match c.part with
      | 0 => "key"
      | 1 => "message"
      | _ => "signature"
    s!"the {part} of signature {c.i} with {repr c.resize}"
  build _ := LengthCmd.mk 0 <$> Gen.nat (.constant 0 2) <*> genResize
  buildIn _ world :=
    LengthCmd.mk <$> Gen.nat (.constant 0 (max 0 (world.count - 1))) <*>
      Gen.nat (.constant 0 2) <*> genResize
  check _ c world := c.i < world.count
  apply ctx c world := do
    let base := world.made[c.i]!
    onMade c.i
    let t : Triple := match c.part with
      | 0 => ⟨c.resize.of base.pk, base.m, base.sig⟩
      | 1 => ⟨base.pk, c.resize.of base.m, base.sig⟩
      | _ => ⟨base.pk, base.m, c.resize.of base.sig⟩
    ensure (!t.exact) "the lengths are still those of the scheme"
    cover 10 "another length in 2,596 bytes of call data"
      ((encodeCanonical ctx.selector t).length = 2596)
    (← judge ctx world t.pk t.m t.sig) === false
    pure world

/-- A request that the signer refuses: a leaf index outside the range of the
key, or a message of another length.

`Spec.sign` answers none before any hash.  `xmss.sign` refuses by an `assert`,
which `python3 -O` removes (finding 1 of `findings/spec.md`), so the request
is made twice: of `xmss.py` as it is, which must refuse, and of `xmss.py`
compiled without its `assert`s, which signs.  The model has signed nothing,
so what the second gives must be refused by all three verifiers.

The model is as it was after the refusal: the leaf is not used, and the last
signature made still verifies. -/
structure RefuseCmd where
  key : Key
  kind : Nat
  leaf : Nat
  m : List UInt8

instance : Command RefuseCmd World Context IO where
  label c := s!"refused request {c.kind} of key {c.key.signName}, leaf \
    {c.leaf}, message {hex c.m}"
  build _ := RefuseCmd.mk <$> genSmallKey <*> Gen.nat (.constant 0 5) <*>
    Gen.nat (.constant 0 15) <*> genMessage
  next _ _ world := { world with refused := world.refused + 1 }
  apply ctx c world := do
    let (leaf, m) : Nat × List UInt8 := match c.kind with
      | 0 => (c.key.last + 1, c.m)
      | 1 => (2 ^ H - 1, c.m)
      | 2 => (2 ^ H, c.m)
      | 3 => (c.leaf, c.m.dropLast)
      | 4 => (c.leaf, c.m ++ [0])
      | _ => (c.leaf, [])
    classify "a leaf index outside the key is refused" (c.kind < 3)
    classify "a message of another length is refused" (c.kind ≥ 3)
    -- The specification refuses by `b` and the length alone.
    let seed := List.replicate 32 c.key.seed
    let sk : SecretKey := ⟨seed, [], [], [], (c.key.last + 1).log2, []⟩
    ensure (c.key.first == 0 && 2 ^ sk.b == c.key.last + 1)
      "the key is not one of the specification"
    let (signed, calls) := runCounted (sign sk leaf m)
    signed === none
    calls.count === 0
    let request := [hex seed, toString c.key.first, toString c.key.last,
      toString leaf, hex m]
    let answer ← ctx.oracle.ask ("signref" :: request)
    ensure (answer == "none" || answer.startsWith "error AssertionError" ||
        answer.startsWith "error ValueError")
      s!"xmss.sign did not refuse: {answer.take 80}"
    let past ← ctx.oracle.ask ("signpast" :: request)
    match (past.splitOn "\t").map unhex? with
    | [some pk, some sig] =>
      cover 10 "the signer without its asserts signs what it refused" true
      (← judge ctx world pk m sig) === false
    | _ =>
      ensure (past.startsWith "error ")
        s!"the oracle answered {past.take 80}"
    let world := { world with refused := world.refused + 1 }
    match world.made.back? with
    | some base => (← judge ctx world base.pk base.m base.sig) === true
    | none => pure ()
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
    onMade c.i
    (← judge ctx world base.pk base.m (flipBit base.sig c.pos c.bit)) === false
    pure world

/-- A signature under another key, the key of one of these kinds. -/
def present (kinds : Range Nat) (ctx : Context) (world : World) :
    Gen (CommandWrapper World IO) :=
  Command.wrap ctx <$> (PresentCmd.mk <$>
    Gen.nat (.constant 0 (max 0 (world.count - 1))) <*> Gen.nat kinds)

/-- Zero bytes after the key, the message or the signature of a signature
made, few enough to fall in the padding of the canonical call. -/
def lengthen (part : Nat) (ctx : Context) (world : World) :
    Gen (CommandWrapper World IO) :=
  Command.wrap ctx <$> (LengthCmd.mk <$>
    Gen.nat (.constant 0 (max 0 (world.count - 1))) <*> pure part <*>
    ((fun n => .append (List.replicate n 0)) <$> Gen.nat (.constant 1 8)))

/-- A request that the signer refuses, of one of these kinds. -/
def refuse (kinds : Range Nat) (ctx : Context) (_ : World) :
    Gen (CommandWrapper World IO) :=
  Command.wrap ctx <$> (RefuseCmd.mk <$> genSmallKey <*> Gen.nat kinds <*>
    Gen.nat (.constant 0 15) <*> genMessage)

def script : List (Context → World → Gen (CommandWrapper World IO)) :=
  [Command.gen SignCmd, Command.gen SignCmd, Command.gen ResignCmd,
    Command.gen ReuseCmd, present (.constant 0 3), lengthen 0,
    Command.gen ResignCmd, Command.gen TamperCmd, present (.constant 4 5),
    lengthen 1, Command.gen ReuseCmd, lengthen 2, Command.gen LengthCmd,
    refuse (.constant 0 2), refuse (.constant 3 5), Command.gen TamperCmd,
    Command.gen SignCmd]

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
    (range := .constant 2 10) (setup := firstSignatures ctx)
  match mode with
  | .deterministic => run.withCoverFrom 2
  | .madhouse => (run.withTests sequences).withCoverFrom 100

end EvmProperty
