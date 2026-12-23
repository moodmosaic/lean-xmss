import Support
import Hedgehog

/-!
# The specification against the Python reference signer

`formal/Scheme/Spec.lean` is the scheme, and `evm/xmss.py` says it follows it
definition by definition.

The tests of `formal/` run the verifier of the specification on signatures
that the Python made. They do not run its key generation or its signer, so
nothing there holds the two signers to each other.

Here every function of the specification runs over Keccak-f[1600], and its
answer is held to the function of the same name in `xmss.py`, which runs on
the hashes of `hashlib` and pycryptodome (`oracle/spec.py`):

* the helpers, at and past the widths of their fields;
* the trees, the chains and the one-time signature, at any address;
* the message digest and the randomizer, from any start and any attempt;
* key derivation, at any range;
* key generation at a small `b`, and a signature of that key;
* the verifier, on any bytes and on every known vector;
* the calls of the permutation, against `scripts/scheme.py`.

```
lake exe spec-property            # 100 cases of the cheap properties.
lake exe spec-property 1000
```
-/

open Hedgehog Support

namespace SpecProperty

open leanXMSS leanXMSS.Model leanXMSS.Spec

structure Triple where
  pk : List UInt8
  m : List UInt8
  sig : List UInt8
  deriving Repr

def boolText (b : Bool) : String := if b then "true" else "false"

def hexList' (items : List (List UInt8)) : String := Support.hexList items

def levelsText (levels : List (List (List UInt8))) : String :=
  ";".intercalate (levels.map hexList)

def parseLevels (text : String) : Option (List (List (List UInt8))) :=
  (text.splitOn ";").mapM unhexList?

def paramOf (text name : String) : Option String :=
  (text.splitOn "\t").findSome? fun pair =>
    match pair.splitOn "=" with
    | [k, v] => if k = name then some v else none
    | _ => none

def costOf (text name : String) : Option Nat :=
  (paramOf text name).bind String.toNat?

/-! ### Generators -/

def genHash : Gen (List UInt8) := genBytesN N

def genP : Gen (List UInt8) :=
  Gen.frequency [(5, genBytesN N), (1, genBytes (.linear 0 40))]

def genSeed : Gen (List UInt8) :=
  Gen.frequency [
    (4, (List.replicate 32 ·) <$> Gen.integral (.constant 0 3)),
    (2, genBytesN 32),
    (1, genBytes (.linear 0 64))]

def genMessage : Gen (List UInt8) :=
  Gen.frequency [
    (3, (fun (i : UInt8) => (List.range MSG_LEN).map fun j => i + 7 * j.toUInt8) <$>
      Gen.integral (.constant 0 7)),
    (1, genBytesN MSG_LEN)]

/-- A field of an address: within its bytes, or sometimes past them. -/
def genField (bytes : Nat) : Gen Nat :=
  Gen.frequency [(9, genNatBits (8 * bytes)), (1, (· + 2 ^ (8 * bytes)) <$> genNatBits (8 * bytes))]

/-- An index below `2 ^ 32`, biased to the edges. -/
def genLeaf : Gen Nat := genNatBits 32

def genStep : Gen Nat := Gen.frequency [(1, Gen.element [0, 1, 2, 3, 4]), (3, Gen.nat (.constant 0 8))]

def fieldOf (position : Nat) : String :=
  if position < 4 then "the leaf index"
  else if position < 4 + N then "the randomizer"
  else if position < 4 + N + V * N then s!"chain value {(position - 4 - N) / N}"
  else s!"sibling {(position - 4 - N - V * N) / N}"

/-! ### Parameters -/

def parameters (oracle : Oracle) : Property IO := propertyM do
  pure do
    let answer ← oracle.ask ["parameters"]
    sameText "N" (toString N) ((paramOf answer "N").getD "")
    sameText "V" (toString V) ((paramOf answer "V").getD "")
    sameText "W" (toString W) ((paramOf answer "W").getD "")
    sameText "T" (toString T) ((paramOf answer "T").getD "")
    sameText "H" (toString H) ((paramOf answer "H").getD "")
    sameText "CACHED" (toString CACHED) ((paramOf answer "CACHED").getD "")
    sameText "MSG_LEN" (toString MSG_LEN) ((paramOf answer "MSG_LEN").getD "")
    sameText "SIG" (toString SIG) ((paramOf answer "SIG").getD "")
    sameText "ATTEMPTS" (toString ATTEMPTS) ((paramOf answer "ATTEMPTS").getD "")
    sameText "TAG" (hex TAG) ((paramOf answer "TAG").getD "")
    sameText "CONTEXT" (hex CONTEXT) ((paramOf answer "CONTEXT").getD "")
    sameText "FRAME" (hex FRAME) ((paramOf answer "FRAME").getD "")
    sameText "CHAIN" (toString CHAIN) ((paramOf answer "CHAIN").getD "")
    sameText "WOTS_PK" (toString WOTS_PK) ((paramOf answer "WOTS_PK").getD "")
    sameText "TREE" (toString TREE) ((paramOf answer "TREE").getD "")
    sameText "WOTS_PRF" (toString WOTS_PRF) ((paramOf answer "WOTS_PRF").getD "")
    sameText "SURROGATE" (toString SURROGATE) ((paramOf answer "SURROGATE").getD "")
    sameText "KEYS" (toString KEYS) ((paramOf answer "KEYS").getD "")
    sameText "BITS" "159" ((paramOf answer "BITS").getD "")
    ensure (FRAME == [0x00, 0x12] ++ CONTEXT) "FRAME is not 0x00 || len || CONTEXT"
    ensure (CONTEXT.length == 18) "CONTEXT is not 18 bytes"
    ensure (TAG.length == 8) "TAG is not 8 bytes"

/-! ### The helpers -/

def bigEndian (oracle : Oracle) : Property IO := propertyM do
  let width ← forAll (Gen.nat (.linear 0 40))
  let x ← forAll (genNatBits (8 * width + 8))
  pure do
    let bytes := be width x
    classify "the number does not fit" (x ≥ 256 ^ width)
    bytes.length === width
    toNat bytes === x % 256 ^ width
    hex bytes === (← oracle.ask ["be", toString width, toString (x % 256 ^ width)])

def readsBack : Property IO := propertyM do
  let bytes ← forAllWith hex (genBytes (.linear 0 40))
  pure do
    be bytes.length (toNat bytes) === bytes
    ensure (toNat bytes < 256 ^ bytes.length) "the number is past its bytes"

def chunked (oracle : Oracle) : Property IO := propertyM do
  let x ← forAllWith hex (genBytes (.linear 0 120))
  let size ← forAll (Gen.nat (.linear 1 40))
  pure do
    classify "the last chunk is short" (x.length % size ≠ 0)
    classify "nothing is chunked" (x.isEmpty)
    hexList (chunks x size) === (← oracle.ask ["chunks", hex x, toString size])

def address (oracle : Oracle) : Property IO := propertyM do
  let typ ← forAll (Gen.frequency [(9, Gen.nat (.constant 0 12)), (1, (· + 256) <$> Gen.nat (.constant 0 4))])
  let keypair ← forAll (genField 4)
  let word2 ← forAll (genField 4)
  let word3 ← forAll (genField 4)
  pure do
    classify "type past its byte" (typ ≥ 256)
    classify "a field past its four bytes"
      (keypair ≥ 2 ^ 32 ∨ word2 ≥ 2 ^ 32 ∨ word3 ≥ 2 ^ 32)
    let bytes := adrs typ keypair word2 word3
    bytes.length === 22
    hex bytes === (← oracle.ask ["adrs", toString (typ % 256), toString (keypair % 2 ^ 32),
      toString (word2 % 2 ^ 32), toString (word3 % 2 ^ 32)])

/-! ### Hashes and addresses -/

def thAndNode (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let address ← forAllWith hex (genBytesN 22)
  let x ← forAllWith hex (genBytes (.linear 0 80))
  let z ← forAll genLeaf
  let j ← forAll genLeaf
  pure do
    run (th P address x) === (← oracle.askBytes ["th", hex P, hex address, hex x])
    run (treeNode P z j x) === (← oracle.askBytes ["tree", hex P, toString z, toString j, hex x])

def secretsAndWots (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let S ← forAllWith hex genSeed
  let count ← forAll (Gen.frequency [(1, Gen.element [0, 1, 2]), (2, Gen.nat (.constant 0 4))])
  let address ← forAllWith hex (genBytesN 22)
  let e ← forAll genLeaf
  pure do
    classify "no secret is derived" (count = 0)
    classify "one secret is derived" (count = 1)
    hexList (run (secrets P S count address)) === (← oracle.ask ["secrets", hex P, hex S, toString count, hex address])
    hexList (run (wotsSecrets P S e)) === (← oracle.ask ["wotssecrets", hex P, hex S, toString e])
    let (pk, calls) := runCounted (wotsPk P S e)
    -- One SHAKE256 read to 1600 bytes, 80 chains of 3 steps and a leaf hash.
    let secretsCost := (P.length + 22 + S.length) / 136 + 1 + (V * N - 1) / 136
    let leafCost := (P.length + 22 + V * N) / 136 + 1
    calls.count === secretsCost + V * (W - 1) + leafCost
    calls.other === 0
    pk.length === N
    pk === (← oracle.askBytes ["wotspk", hex P, hex S, toString e])

def chainFunction (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let e ← forAll genLeaf
  let i ← forAll (Gen.frequency [(5, Gen.nat (.constant 0 (V - 1))), (1, genLeaf)])
  let value ← forAllWith hex (genBytes (.linear 0 40))
  let start ← forAll genStep
  let stop ← forAll genStep
  pure do
    classify "start is past stop" (start > stop)
    classify "start equals stop" (start = stop)
    classify "stop is the chain end" (stop = W - 1)
    let out := run (chain P e i value start stop)
    if start ≥ stop then
      out === value
    else
      out === (← oracle.askBytes ["chain", hex P, toString e, toString i, hex value, toString start,
        toString stop])
    let (z, calls) := runCounted (chain P e i value start stop)
    calls.count === (stop - start)
    calls.other === 0
    if start < stop then
      z === out
    else
      z === value

def digitsFunction (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let root ← forAllWith hex (genBytes (.linear 0 40))
  let e ← forAll genLeaf
  let m ← forAllWith hex (genBytes (.linear 0 50))
  let R ← forAllWith hex (genBytes (.linear 0 40))
  pure do
    let x := run (digits P root e m R)
    x.length === V
    ensure (x.all (· < W)) "a digit is past its two bits"
    nats x === (← oracle.ask ["digits", hex P, hex root, toString e, hex m, hex R])
    let (_, calls) := runCounted (digits P root e m R)
    calls.count === (R.length + P.length + root.length + FRAME.length + m.length + 4) / 136 + 1
    calls.other === 0

/-! ### Trees and paths -/

def genLeaves (height blocks : Nat) : Gen (List (List UInt8)) := do
  let leafGen := Gen.frequency [(2, genBytesN N), (1, genBytes (.linear 0 30))]
  Gen.list (.singleton (2 ^ height * blocks)) leafGen

/-- `merkle` on forests of whole trees and `climb` on any path, against the
functions of the same names.

The trees are up to height 8 and start at the first indices or at the last
ones below `2^32`, where a node index is near the top of its four bytes.  A
path is up to two siblings longer than the tree is high. -/
def merkleAndClimb (oracle : Oracle) : Property IO := propertyM do
  let height ← forAll (Gen.frequency [
    (3, Gen.nat (.constant 0 4)), (1, Gen.nat (.constant 5 8))])
  let blocks ← forAll (Gen.nat (.constant 1 3))
  let fromTop ← forAll Gen.bool
  let block ← forAll (Gen.nat (.constant 0 4))
  let first := if fromTop then 2 ^ H - (block + blocks) * 2 ^ height
    else block * 2 ^ height
  let leaves ← forAllWith (fun _ => "...") (genLeaves height blocks)
  let P ← forAllWith hex genP
  let value ← forAllWith hex (genBytes (.linear 0 40))
  let e ← forAll genLeaf
  let pathLen ← forAll (Gen.frequency [
    (3, Gen.nat (.constant 0 4)), (1, Gen.nat (.constant (H - 2) (H + 2)))])
  let path ← forAllWith (fun _ => "...") (Gen.list (.singleton pathLen) (genBytesN N))
  pure do
    classify "height zero" (height = 0)
    classify "a tree above height 4" (height > 4)
    classify "the last leaf is 2^32 - 1" (first + leaves.length = 2 ^ H)
    classify "a path to the root or past it" (pathLen ≥ H)
    let levels := run (merkle (treeNode P) first height leaves)
    levelsText levels === (← oracle.ask ["merkle", hex P, toString first, toString height, hexList leaves])
    let top := run (climb (treeNode P) value e path)
    top === (← oracle.askBytes ["climb", hex P, hex value, toString e, hexList path])
    let (_, calls) := runCounted (merkle (treeNode P) first height leaves)
    classify "the tree has a level beyond the leaves" (height > 0)
    ensure (calls.other == 0) "the tree made a call that is not a permutation"

def keysFunction (oracle : Oracle) : Property IO := propertyM do
  let S ← forAllWith hex (genBytes (.linear 0 64))
  let first ← forAll genLeaf
  let last ← forAll genLeaf
  pure do
    classify "the seed is 32 bytes" (S.length = 32)
    classify "the range is the whole tree" (first = 0 && last = 2 ^ H - 1)
    let o := run (shake256 (TAG ++ List.replicate 4 0 ++ be 4 first ++ be 4 last ++ adrs KEYS ++ S) (N + 32))
    let answer ← oracle.ask ["keys", hex S, toString first, toString last]
    match answer.splitOn "\t" with
    | [p, prf] =>
      sameText "P" (hex (o.take N)) p
      sameText "SK.prf" (hex (o.drop N)) prf
    | _ => failWith s!"the oracle answered {answer}"
    let (_, calls) := runCounted (shake256 (TAG ++ List.replicate 4 0 ++ be 4 first ++ be 4 last ++
      adrs KEYS ++ S) (N + 32))
    calls.count === 1
    calls.other === 0

/-! ### A pruned key -/

def genSeed32 : Gen (List UInt8) :=
  Gen.frequency [
    (1, (List.replicate 32 ·) <$> Gen.integral (.constant 0 3)),
    (2, genBytesN 32)]

/-- A height of the tree, at its ends half of the time. -/
def genLevel : Gen Nat :=
  Gen.frequency [
    (1, Gen.element [0, 1, H - 2, H - 1, H]), (1, Gen.nat (.constant 0 H))]

/-- The first call of `keygen S b` at any `b`: the SHAKE256 call that gives
`P ‖ SK.prf`, against `xmss.keys(S, 0, 2^b - 1)`.

`keygen` hashes `2^b` one-time keys, so above a small `b` it cannot be run to
its end.  Its first call binds the range of the key, `0` and `2^b - 1` on four
bytes each, and the run is stopped at that call: at `b = 32` the last leaf
index is `2^32 - 1`, the greatest that four bytes hold. -/
def keygenDerives (oracle : Oracle) : Property IO := propertyM do
  let S ← forAllWith hex (Gen.frequency [
    (3, genSeed32), (1, genBytes (.linear 0 64))])
  let b ← forAll genLevel
  pure do
    classify "the whole tree, b = 32" (b = H)
    classify "half the tree, b = 31" (b = H - 1)
    classify "one leaf, b = 0" (b = 0)
    let calls := runFirst 1 (keygen S (Fin.ofNat (H + 1) b))
    calls.count === 1
    calls.other === 0
    match calls.forward[0]? with
    | none => failWith "keygen made no call"
    | some (input, output) =>
      ensure (startsHash input) "the first call of keygen goes on another hash"
      let o := (rateOf output).take (N + 32)
      let answer ← oracle.ask ["keys", hex S, "0", toString (2 ^ b - 1)]
      match answer.splitOn "\t" with
      | [p, prf] =>
        sameText "P" (hex (o.take N)) p
        sameText "SK.prf" (hex (o.drop N)) prf
      | _ => failWith s!"the oracle answered {answer}"

/-- `merkle` above `2^b` drawn leaves and `spine` from its top to the root, put
together as `keygen` does, against `xmss.merkle` with the surrogates of
`keygen_range`.

The leaves are any bytes and not one-time keys, so `b` goes to 8 at the cost
of `2^b - 1` nodes, and each of the `32 - b` levels above is a surrogate and a
node. -/
def treeToRoot (oracle : Oracle) : Property IO := propertyM do
  let b ← forAll (Gen.frequency [
    (1, Gen.nat (.constant 0 4)), (1, Gen.nat (.constant 5 8))])
  let leaves ← forAllWith (fun _ => "...")
    (Gen.list (.singleton (2 ^ b)) (genBytesN N))
  let P ← forAllWith hex (genBytesN N)
  let S ← forAllWith hex genSeed32
  pure do
    classify "a tree above height 4" (b > 4)
    let (levels, calls) := runCounted do
      let kept ← merkle (treeNode P) 0 b leaves
      let above ← spine P S b ((kept.getD b []).getD 0 []) (H - b)
      pure (kept.dropLast ++ above)
    sameText "the levels" (levelsText levels)
      (← oracle.ask
        ["surrogatetree", hex P, hex S, toString b, hexList leaves])
    levels.length === H + 1
    calls.count === 2 ^ b - 1 + 2 * (H - b)
    calls.other === 0

/-- `spine P S z top k` from any level `z`, against `xmss.climb`.

The node at `0` of level `z` is where a drawn leaf climbs to by `z` drawn
siblings, so `z` goes to 32 at no cost.  `xmss.climb`, which is the climb of
the verifier, then goes on from the leaf by those siblings and the surrogates:
its value after each sibling is the node of that level.  At `z = 32` the spine
is the root alone, and at `z = 31` one surrogate and the root. -/
def spineClimbs (oracle : Oracle) : Property IO := propertyM do
  let z ← forAll genLevel
  let leaf ← forAllWith hex (genBytesN N)
  let lower ← forAllWith (fun _ => "...")
    (Gen.list (.singleton z) (genBytesN N))
  let P ← forAllWith hex (genBytesN N)
  let S ← forAllWith hex genSeed32
  pure do
    classify "from the root, z = 32" (z = H)
    classify "one level below the root, z = 31" (z = H - 1)
    classify "from the leaf, z = 0" (z = 0)
    let top := run (climb (treeNode P) leaf 0 lower)
    let (levels, calls) := runCounted (spine P S z top (H - z))
    sameText "the levels" (levelsText levels)
      (← oracle.ask ["spineclimb", hex P, hex S, toString z, hex leaf,
        hexList lower])
    levels.length === H - z + 1
    calls.count === 2 * (H - z)
    calls.other === 0
    -- The verifier of the specification climbs to the same root.
    let surrogates := levels.dropLast.map (·.getD 1 [])
    run (climb (treeNode P) leaf 0 (lower ++ surrogates)) ===
      (levels.getLastD []).getD 0 []

/-- `keygen S b` at `b` from 0 to 6 against `keygen_range(S, 0, 2^b - 1)`: the
public key, the randomizer's secret and the levels the key keeps, with the
permutations and hash calls that `scripts/scheme.py` counts.

Then `sign` with that key at one of its leaves against `xmss.sign`, on a
message that the oracle chose for a search of at most 200 attempts: a search
takes 84,000 on average, ten seconds of the specification. -/
def prunedKey (oracle : Oracle) : Property IO := propertyM do
  let S ← forAllWith hex genSeed32
  let b ← forAll (Gen.frequency [
    (3, Gen.nat (.constant 0 3)), (1, Gen.nat (.constant 4 6))])
  let e ← forAll (Gen.frequency [
    (1, Gen.element [0, 2 ^ b - 1]), (1, Gen.nat (.constant 0 (2 ^ b - 1)))])
  let nonce ← forAll (Gen.nat (.constant 0 (2 ^ 32 - 1)))
  pure do
    classify "the key of one leaf" (b = 0)
    classify "a key above b = 3" (b > 3)
    classify "the first leaf of the key" (e = 0)
    classify "the last leaf of the key" (e = 2 ^ b - 1)
    let ((pk, sk), calls) := runLogged (keygen S (Fin.ofNat (H + 1) b))
    let answer ← oracle.ask ["speckey", hex S, toString b]
    match answer.splitOn "\t" with
    | [P, prf, root, upper] =>
      sameText "P" (hex sk.P) P
      sameText "SK.prf" (hex sk.prf) prf
      sameText "the root" (hex sk.root) root
      sameText "the public key" (hex pk) (P ++ root)
      sameText "the levels kept" (levelsText sk.upper) upper
    | _ => failWith s!"the oracle answered {answer.take 200}"
    sk.S === S
    sk.b === b
    sk.upper.length === H - b + 1
    let cost ← oracle.ask ["keygencost", toString b]
    match cost.splitOn "\t" with
    | [permutations, hashes] =>
      toString calls.count === permutations
      toString (paddedInputs calls).length === hashes
    | _ => failWith s!"the oracle answered {cost}"
    calls.other === 0
    let range := ["0", toString (2 ^ b - 1), toString e]
    let found ← oracle.ask
      (["shortmessage", hex S] ++ range ++ ["200", toString nonce])
    match found.splitOn "\t" with
    | [mText, tries] =>
      match unhex? mText, tries.toNat? with
      | some m, some tries =>
        let reference ← oracle.ask (["signref", hex S] ++ range ++ [hex m])
        let (signed, signCalls) := runCounted (sign sk e m)
        match signed with
        | none => failWith "the specification signs nothing"
        | some sig =>
          sameText "the signature" (hex pk ++ "\t" ++ hex sig) reference
          run (verify pk m sig) === true
        -- R0, the chains opened at the digits, the 2^b one-time keys under
        -- the leaf with the nodes above them, and a digest for each attempt.
        let costs ← oracle.ask ["costs"]
        let of (name : String) := (costOf costs name).getD 0
        signCalls.count === of "RANDOMIZER" + of "SECRETS" + T * of "STEP" +
          2 ^ b * of "WOTS_KEY" + (2 ^ b - 1) * of "NODE" + tries * of "DIGEST"
        signCalls.other === 0
        run (sign sk (2 ^ b) m) === none
        run (sign sk e (m ++ [0])) === none
      | _, _ => failWith s!"the oracle answered {found.take 200}"
    | _ => failWith s!"the oracle answered {found.take 200}"

/-! ### The randomizer search -/

def genStart : Gen Nat :=
  Gen.frequency [
    (2, Gen.element [0, 1, 2 ^ (8 * N) - 1, 2 ^ (8 * N) - 2, 2 ^ (8 * N) - 16]),
    (3, genNatBits (8 * N))]

def randomizerFunction (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let root ← forAllWith hex genP
  let e ← forAll genLeaf
  let m ← forAllWith hex genMessage
  let R0 ← forAll genStart
  let attempts ← forAll (Gen.frequency [(2, Gen.element [0, 1, 2, 3, 5]), (2, Gen.nat (.linear 0 20))])
  pure do
    classify "no attempts" (attempts = 0)
    classify "the start is at the top of the field" (R0 ≥ 2 ^ (8 * N) - 16)
    let out := run (randomizer P root e m R0 attempts 0)
    match out with
    | none => (← oracle.ask ["randomizer", hex P, hex root, toString e, hex m, toString R0,
        toString attempts]) === "none"
    | some (R, x) =>
      let answer ← oracle.ask ["randomizer", hex P, hex root, toString e, hex m, toString R0,
        toString attempts]
      match answer.splitOn "\t" with
      | [wantR, wantX] =>
        sameText "R" (hex R) wantR
        sameText "digits" (nats x) wantX
      | _ => failWith s!"the oracle answered {answer}"
    let (_, calls) := runCounted (randomizer P root e m R0 attempts 0)
    -- One digest per attempt, each of the input's length in blocks.
    let digestCost := (N + P.length + root.length + FRAME.length + m.length + 4) / 136 + 1
    let used := match out with
      | none => attempts
      | some (R, _) => (toNat R + 2 ^ (8 * N) - R0) % 2 ^ (8 * N) + 1
    ensure (used ≤ attempts) "the search found a randomizer past its attempts"
    calls.count === used * digestCost
    ensure (calls.other == 0) "the search made a call that is not a permutation"

/-- A message whose digest at `P = 0`, `root = 0`, `e = 0` and `R = 0` is a
codeword.  With `R0 = 2 ^ 160 - 5` the first codeword comes after the wrap at
`R = 0`, on attempt 5. -/
def wrapMessage : List UInt8 :=
  List.replicate 32 0 ++ [0, 0, 0, 0, 0, 0, 0xb3, 0xdd]

def randomizerWrap (oracle : Oracle) : Property IO := propertyM do
  pure do
    let P := List.replicate N 0
    let root := List.replicate N 0
    let e := 0
    let R0 := 2 ^ (8 * N) - 5
    let m := wrapMessage
    let answer ← oracle.ask ["randomizer", hex P, hex root, toString e, hex m, toString R0, "5"]
    answer === "none"
    let out := run (randomizer P root e m R0 6 0)
    match out with
    | none => failWith "the search across the wrap found nothing"
    | some (R, x) =>
      ensure (R == List.replicate N 0) "the randomizer across the wrap is not zero"
      ensure (x.sum == T) "the digits across the wrap do not sum to T"
      sameText "wrapped R" (hex R) "0000000000000000000000000000000000000000"
    let (_, calls) := runCounted (randomizer P root e m R0 6 0)
    calls.count === 6
    calls.other === 0

/-! ### The verifier -/

def vectorAt (oracle : Oracle) (i : Nat) : TestT IO (String × Triple) := do
  let answer ← oracle.ask ["vector", toString i]
  match answer.splitOn "\t" with
  | [_, name, pk, m, sig] =>
    match unhex? pk, unhex? m, unhex? sig with
    | some pk, some m, some sig => pure (name, ⟨pk, m, sig⟩)
    | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
  | _ => failWith s!"the oracle answered {answer.take 200}"

def verifyVectors (oracle : Oracle) : Property IO := propertyM do
  pure do
    let countText ← oracle.ask ["vectorcount"]
    let count := countText.toNat?.getD 0
    ensure (count ≥ 3) s!"the vector file has {count} vectors"
    for i in List.range count do
      let (name, t) ← vectorAt oracle i
      annotate name
      let (ok, calls) := runLogged (verify t.pk t.m t.sig)
      ok === true
      calls.count === 126
      calls.other === 0
      match hashInputs calls with
      | .error message => failWith message
      | .ok inputs =>
        inputs.length === 114
        ((inputs.map fun b => b.length / 136 + 1).sum) === calls.count
      let answer ← oracle.ask ["verify", hex t.pk, hex t.m, hex t.sig]
      answer === "true\ttrue"

def genBadLength (n : Nat) : Gen Nat :=
  Gen.frequency [
    (4, pure n),
    (1, Gen.nat (.constant 0 (n + 8))),
    (1, Gen.nat (.constant 0 (n + 40)))]

def genTripleLengths : Gen Triple := do
  let pkLen ← genBadLength (2 * N)
  let mLen ← genBadLength MSG_LEN
  let sigLen ← genBadLength SIG
  let pk ← genBytesN pkLen
  let m ← genBytesN mLen
  let sig ← genBytesN sigLen
  pure ⟨pk, m, sig⟩

def verifyLengths (oracle : Oracle) : Property IO := propertyM do
  let t ← forAll genTripleLengths
  pure do
    let exact := t.pk.length = 2 * N && t.m.length = MSG_LEN && t.sig.length = SIG
    classify "all three lengths are exact" exact
    classify "the public key length is wrong" (t.pk.length ≠ 2 * N)
    classify "the message length is wrong" (t.m.length ≠ MSG_LEN)
    classify "the signature length is wrong" (t.sig.length ≠ SIG)
    let (ok, calls) := runLogged (verify t.pk t.m t.sig)
    let answer ← oracle.ask ["verify", hex t.pk, hex t.m, hex t.sig]
    match answer.splitOn "\t" with
    | [a, b] =>
      boolText ok === a
      ensure (a == b) "xmss.py and the reference verifier differ"
    | _ => failWith s!"the oracle answered {answer}"
    if !exact then
      ok === false
      calls.count === 0
    let cost ← oracle.ask ["verifycalls", hex t.pk, hex t.m, hex t.sig]
    match cost.splitOn "\t" with
    | [want, count] =>
      boolText ok === want
      match hashInputs calls with
      | .error message => failWith message
      | .ok inputs =>
        toString inputs.length === count
        ((inputs.map fun b => b.length / 136 + 1).sum) === calls.count
    | _ => failWith s!"the oracle answered {cost}"
    calls.other === 0

def genChange : Gen (Nat × Nat) := do
  let pos ← Gen.frequency [
    (1, Gen.nat (.constant 0 3)),
    (2, (4 + ·) <$> Gen.nat (.constant 0 (N - 1))),
    (4, (4 + N + ·) <$> Gen.nat (.constant 0 (V * N - 1))),
    (4, (4 + N + V * N + ·) <$> Gen.nat (.constant 0 (H * N - 1)))]
  let bit ← Gen.nat (.constant 0 7)
  pure (pos, bit)

def flipBit (bytes : List UInt8) (pos bit : Nat) : List UInt8 :=
  bytes.modify pos (· ^^^ (1 <<< bit.toUInt8))

def verifyMutation (oracle : Oracle) : Property IO := propertyM do
  let (pos, bit) ← forAll genChange
  let field ← forAll (Gen.nat (.constant 0 2))
  pure do
    let (_, base) ← vectorAt oracle 0
    let t : Triple := match field with
      | 0 => ⟨flipBit base.pk (pos % base.pk.length) bit, base.m, base.sig⟩
      | 1 => ⟨base.pk, flipBit base.m (pos % base.m.length) bit, base.sig⟩
      | _ => ⟨base.pk, base.m, flipBit base.sig pos bit⟩
    label s!"field {field}: {if field = 2 then fieldOf pos else "a byte"}"
    let (ok, calls) := runLogged (verify t.pk t.m t.sig)
    let leanInputs := match hashInputs calls with
      | .ok inputs => inputs
      | .error _ => []
    let answer ← oracle.ask ["verify", hex t.pk, hex t.m, hex t.sig]
    match answer.splitOn "\t" with
    | [a, b] =>
      boolText ok === a
      ensure (a == b) "xmss.py and the reference verifier differ"
    | _ => failWith s!"the oracle answered {answer}"
    let cost ← oracle.ask ["verifycalls", hex t.pk, hex t.m, hex t.sig]
    match cost.splitOn "\t" with
    | [_, count] => toString leanInputs.length === count
    | _ => failWith s!"the oracle answered {cost}"
    classify "the verifier accepts" ok
    classify "the verifier stops at the digest" (leanInputs.length = 1)
    classify "the verifier reaches the root" (leanInputs.length = 114)
    ensure (((leanInputs.map fun b => b.length / 136 + 1).sum) == calls.count)
      "the permutation calls are not those of the hash inputs"
    calls.other === 0

/-! ### WOTS+C from a signature -/

def wotsFromSig (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex (genBytesN N)
  let root ← forAllWith hex (genBytesN N)
  let e ← forAll genLeaf
  let m ← forAllWith hex genMessage
  let R ← forAllWith hex (genBytesN N)
  let values ← forAllWith hex (genBytesN (V * N))
  pure do
    let out := run (wotsPkFromSig P root e m R values)
    let answer ← oracle.ask ["wotspkfromsig", hex P, hex root, toString e, hex m, hex R, hex values]
    match out with
    | none => answer === "none"
    | some leaf =>
      classify "the digits sum to T" (answer ≠ "none")
      answer === hex leaf

/-- At `P = 0`, `root = 0`, `e = 0` and `m = wrapMessage`, the randomizer
zero has digits summing to T, so the chains and leaf hash always run. -/
def wotsFromSigSum (oracle : Oracle) : Property IO := propertyM do
  let values ← forAllWith hex (genBytesN (V * N))
  pure do
    let P := List.replicate N 0
    let root := List.replicate N 0
    let R := List.replicate N 0
    let e := 0
    let out := run (wotsPkFromSig P root e wrapMessage R values)
    match out with
    | none => failWith "the digits of the zero randomizer do not sum to T"
    | some leaf =>
      hex leaf === (← oracle.ask ["wotspkfromsig", hex P, hex root, toString e, hex wrapMessage,
        hex R, hex values])

/-! ### The signer's boundaries -/

/-- A key pruned to the leaf indices below `2^b` that holds no tree. -/
def dummyKey (b : Nat) : SecretKey :=
  ⟨List.replicate 32 0, List.replicate N 0, List.replicate 32 0,
    List.replicate N 0, b, []⟩

/-- `sign` refuses a message of another length or a leaf index from `2^b` on,
as `none`, before any hash is called. -/
def signRefusesBeforeHashing : Property IO := propertyM do
  let mLen ← forAll (Gen.frequency [
    (2, Gen.nat (.constant 0 (MSG_LEN - 1))),
    (2, (· + MSG_LEN) <$> Gen.nat (.constant 1 40)),
    (1, pure MSG_LEN)])
  let m ← forAllWith hex (genBytesN mLen)
  let b ← forAll (Gen.frequency [
    (1, Gen.element [0, 1, CACHED, H]),
    (1, Gen.nat (.constant 0 H))])
  let eChoice ← forAll (Gen.nat (.constant 0 4))
  pure do
    let e := match eChoice with
      | 0 => 0
      | 1 => 2 ^ b - 1
      | 2 => 2 ^ b
      | 3 => 2 ^ b + 1
      | _ => 2 ^ H
    classify "the message length is wrong" (m.length ≠ MSG_LEN)
    classify "the leaf index is the first the key does not sign" (e = 2 ^ b)
    classify "the leaf index is out of range" (e ≥ 2 ^ b)
    classify "both are in range" (m.length = MSG_LEN && e < 2 ^ b)
    if m.length ≠ MSG_LEN ∨ e ≥ 2 ^ b then
      let out := run (sign (dummyKey b) e m)
      out === none
      let (_, calls) := runCounted (sign (dummyKey b) e m)
      calls.count === 0

/-- The Python signer refuses a bad length by raising; the specification
returns `none`.  Kept in the findings group: `findings/spec.md`. -/
def signNaiveAgreesOnBadLength (oracle : Oracle) : Property IO := propertyM do
  let mLen ← forAll (Gen.frequency [
    (1, Gen.nat (.constant 0 (MSG_LEN - 1))),
    (1, (· + MSG_LEN) <$> Gen.nat (.constant 1 12))])
  let m ← forAllWith hex (genBytesN mLen)
  pure do
    let seed := List.replicate 32 0
    let out := run (sign (dummyKey 0) 0 m)
    out === none
    let answer ← oracle.ask ["signnaive", hex seed, "0", hex m]
    answer === "none"

/-- `wotsPkFromSig` on a value string longer than `V * N`: the specification
hashes the extra chunks with digit 0; `xmss.py` raises `IndexError`.  Kept in
the findings group: `findings/spec.md`. -/
def wotsFromSigLongAgrees (oracle : Oracle) : Property IO := propertyM do
  let extra ← forAll (Gen.nat (.constant 1 3))
  let values ← forAllWith hex (genBytesN (V * N + extra * N))
  pure do
    let P := List.replicate N 0
    let root := List.replicate N 0
    let R := List.replicate N 0
    let e := 0
    let out := run (wotsPkFromSig P root e wrapMessage R values)
    match out with
    | none => failWith "the digits do not sum to T"
    | some leaf =>
      hex leaf === (← oracle.ask ["wotspkfromsig", hex P, hex root, toString e, hex wrapMessage,
        hex R, hex values])

/-- Under `python3 -O`, `xmss.py`'s `assert` checks are removed: `keygen_range`
takes a wrong seed length, and `sign` signs a wrong message length or a leaf
outside the key's range, giving a signature its own verifier refuses. -/
def optimizedRefuses (oracle : Oracle) : Property IO := propertyM do
  pure do
    let answer ← oracle.ask ["optimized"]
    answer === "refused"

/-- `chunks` with size zero: the specification returns one chunk; `xmss.py`
raises `ValueError`.  Kept in the findings group: `findings/spec.md`. -/
def chunksZeroAgrees (oracle : Oracle) : Property IO := propertyM do
  let x ← forAllWith hex (genBytes (.linear 1 20))
  pure do
    hexList (chunks x 0) === (← oracle.ask ["signchunkszero", hex x])

/-- A field past its width in `adrs`: the specification truncates each field
with `be`; `xmss.py` raises.  Kept in the findings group: `findings/spec.md`. -/
def adrsOutAgrees (oracle : Oracle) : Property IO := propertyM do
  let which ← forAll (Gen.nat (.constant 0 3))
  let extra ← forAll (Gen.nat (.constant 1 5))
  pure do
    let typ := if which = 0 then 256 + extra else 0
    let keypair := if which = 1 then 2 ^ 32 + extra else 0
    let word2 := if which = 2 then 2 ^ 32 + extra else 0
    let word3 := if which = 3 then 2 ^ 32 + extra else 0
    hex (adrs typ keypair word2 word3) ===
      (← oracle.ask ["adrsout", toString typ, toString keypair, toString word2, toString word3])

/-! ### Costs -/

def costs (oracle : Oracle) : Property IO := propertyM do
  pure do
    let answer ← oracle.ask ["costs"]
    let (wots, calls) := runCounted (wotsSecrets (List.replicate N 0) (List.replicate 32 0) 0)
    calls.count === (costOf answer "SECRETS").getD 0
    calls.other === 0
    let (_, chainCalls) := runCounted (chain (List.replicate N 0) 0 0 (List.replicate N 0) 0 (W - 1))
    ensure (chainCalls.count == 3) "the chain of three steps is not three calls"
    let (_, leafCalls) := runCounted (th (List.replicate N 0) (adrs WOTS_PK 0) (List.replicate (V * N) 0))
    leafCalls.count === (costOf answer "LEAF").getD 0
    let (_, nodeCalls) := runCounted (treeNode (List.replicate N 0) 1 0 (List.replicate (2 * N) 0))
    nodeCalls.count === (costOf answer "NODE").getD 0
    let (_, digCalls) := runCounted (digits (List.replicate N 0) (List.replicate N 0) 0 wrapMessage
      (List.replicate N 0))
    digCalls.count === (costOf answer "DIGEST").getD 0
    ensure (calls.count == (costOf answer "SECRETS").getD 0) "wotsSecrets cost differs"
    ensure ((costOf answer "VERIFY").getD 0 == 126) "the verify cost is not 126"
    ensure ((costOf answer "VERIFY_CALLS").getD 0 == 114) "the verify hash calls are not 114"
    ensure ((costOf answer "KEYGEN").getD 0 == 1142461300736) "the keygen cost is not 266 * 2^32"
    ensure ((costOf answer "SIGN_FIXED").getD 0 == 272556) "the signing fixed cost is not 272556"
    ensure (wots.length == V) "the one-time secret count is not V"
    ensure (wots.all fun x => x.length == N) "a secret is not N bytes"

end SpecProperty

open SpecProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let seed ← seedNumber
  let oracle ← Oracle.start "spec"
  let long := 300
  let ok ← checkSeeded seed "spec" [
    ("the parameters and the frame", (parameters oracle).withTests 1),
    ("be writes the number modulo its width", ((bigEndian oracle).withTests cases).withCoverFrom long),
    ("toNat reads bytes back", (readsBack.withTests cases).lift),
    ("chunks splits bytes at any size", ((chunked oracle).withTests cases).withCoverFrom long),
    ("the compressed address at any field", ((address oracle).withTests cases).withCoverFrom long),
    ("the tweakable hash and a tree node", (thAndNode oracle).withTests cases),
    ("the secrets and the one-time key", (secretsAndWots oracle).withTests (max 5 (cases / 10))),
    ("a chain at any start and stop", ((chainFunction oracle).withTests cases).withCoverFrom long),
    ("the digest digits at any index", (digitsFunction oracle).withTests cases),
    ("the tree levels and the climb to the root",
      ((merkleAndClimb oracle).withTests cases).withShrinkTries 100),
    ("the keys of a seed at any range", (keysFunction oracle).withTests cases),
    ("keygen derives the keys of the leaves below 2^b",
      (keygenDerives oracle).withTests cases),
    ("the tree above drawn leaves, to the root",
      ((treeToRoot oracle).withTests
        (max 10 (cases / 4))).withShrinkTries 100),
    ("the spine from any level is the climb of the verifier",
      (spineClimbs oracle).withTests cases),
    ("a key pruned at a small b and its signature",
      ((prunedKey oracle).withTests (max 3 (cases / 10))).withShrinkTries 10),
    ("the randomizer search from any start", (randomizerFunction oracle).withTests cases),
    ("the randomizer wraps at the top of its field", (randomizerWrap oracle).withTests 1),
    ("the repository vectors verify", (verifyVectors oracle).withTests 1),
    ("the verifier on any lengths", (verifyLengths oracle).withTests cases),
    ("the verifier on a changed signature", (verifyMutation oracle).withTests cases),
    ("a one-time key from a signature", (wotsFromSig oracle).withTests (max 5 (cases / 10))),
    ("a one-time key from a signature whose digits sum to T", (wotsFromSigSum oracle).withTests (max 5 (cases / 10))),
    ("sign refuses a bad length or index before hashing", (signRefusesBeforeHashing.withTests cases).lift),
    ("the cost model of the scheme", (costs oracle).withTests 1)] select
  let found ← checkSeeded seed "spec, findings" [
    ("the Python signer refuses a bad length by raising",
      ((signNaiveAgreesOnBadLength oracle).withTests (max 2 (cases / 25))).withShrinkTries 20),
    ("a longer value string in wotsPkFromSig agrees",
      ((wotsFromSigLongAgrees oracle).withTests (max 2 (cases / 25))).withShrinkTries 20),
    ("the Python signer refuses bad arguments under -O",
      (optimizedRefuses oracle).withTests 1),
    ("chunks with size zero agrees",
      (chunksZeroAgrees oracle).withTests (max 2 (cases / 25))),
    ("an address field past its width agrees",
      (adrsOutAgrees oracle).withTests (max 2 (cases / 25)))]
    select (mustFail := true)
  pure (if ok && found then 0 else 1)
