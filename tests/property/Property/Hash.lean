import Support
import Hedgehog

/-!
# Keccak-f[1600], Keccak-256 and SHAKE256, on generated inputs

`Scheme/Keccak.lean` and `Scheme/Shake.lean` against references that the
specification did not write: pycryptodome, hashlib, and FIPS 202 written out
step by step (`oracle/hash.py`).

`formal/Tests/Vectors.lean` holds known answers at chosen lengths; here every
length is drawn, with the lengths around a block boundary drawn often.

```
lake exe hash-property            # 100 cases of each.
lake exe hash-property 2000
HEDGEHOG_ONLY=SHAKE lake exe hash-property 500
```
-/

open Hedgehog Support

namespace HashProperty

open leanXMSS leanXMSS.Model

/-- A length with the lengths around a multiple of the rate drawn often: 136 k - 2 to 136 k + 2. -/
def genLength (blocks most : Nat) : Gen Nat :=
  Gen.frequency [
    (3, do
      let k ← Gen.nat (.constant 0 blocks)
      let d ← Gen.nat (.constant 0 4)
      pure (136 * k + d - 2)),
    (2, Gen.nat (.linear 0 most)),
    (1, Gen.nat (.constant 0 most))]

/-- A message of up to five blocks. -/
def genMessage : Gen (List UInt8) := do
  let length ← genLength 5 700
  genBytesN length

/-- A length of output: around a block boundary, short, or longer. -/
def genOutputLength : Gen Nat :=
  Gen.frequency [(3, genLength 4 300), (1, Gen.nat (.exponential 0 3000))]

/-- Name the kinds of message length that a sponge treats apart. -/
def classifyMessage (data : List UInt8) : TestT IO Unit := do
  classify "the message is empty" data.isEmpty
  cover 3 "the message ends one byte short of a block" (data.length % 136 = 135)
  cover 3 "the message ends on a block" (data.length % 136 = 0 && data.length > 0)
  cover 15 "the message is longer than a block" (data.length > 136)

/-- Keccak-f[1600] alone, as the sponge is given it. -/
def permutation (state : KeccakState) : Id KeccakState := pure (Keccak.keccakF1600 state)

def keccak256 (oracle : Oracle) : Property IO := propertyM do
  let data ← forAllWith hex genMessage
  pure do
    classifyMessage data
    let want ← oracle.askBytes ["keccak", hex data]
    Keccak.digestBytes (Keccak.keccak256 data) === want
    let (digest, calls) := runCounted (Spec.keccak256 data)
    digest === want
    calls.count === data.length / 136 + 1
    calls.other === 0

def shake256 (oracle : Oracle) : Property IO := propertyM do
  let data ← forAllWith hex genMessage
  let length ← forAll genOutputLength
  pure do
    classifyMessage data
    classify "nothing is read" (length = 0)
    cover 2 "the read ends on a block" (length % 136 = 0 && length > 0)
    cover 2 "the read ends one byte into a block" (length % 136 = 1 && length > 136)
    cover 15 "more than one block is read" (length > 136)
    let want ← oracle.askBytes ["shake", hex data, toString length]
    (Keccak.shake256 data length).toList === want
    let (read, calls) := runCounted (Spec.shake256 data length)
    read === want
    calls.count === data.length / 136 + 1 + (length - 1) / 136
    calls.other === 0

/-- A state: any lanes, lanes at the edges of 64 bits, or one bit set. -/
def genState : Gen (List UInt64) :=
  Gen.choice [
    Gen.list (.singleton 25) genUInt64,
    Gen.list (.singleton 25) (UInt64.ofNat <$> Gen.nat (.constant 0 (2 ^ 64 - 1))),
    do
      let bit ← Gen.nat (.constant 0 1599)
      pure ((List.range 25).map fun lane =>
        if lane = bit / 64 then (1 : UInt64) <<< (bit % 64).toUInt64 else 0)]

def stateOf (lanes : List UInt64) : KeccakState := Vector.ofFn fun i : Fin 25 => lanes.getD i.val 0

def stateBytes (state : KeccakState) : List UInt8 := state.toList.flatMap Keccak.wordBytes

def keccakF (oracle : Oracle) : Property IO := propertyM do
  let lanes ← forAll genState
  pure do
    let state := stateOf lanes
    classify "one bit is set" ((lanes.filter (· != 0)).length = 1)
    let want ← oracle.askBytes ["f", hex (stateBytes state)]
    stateBytes (Keccak.keccakF1600 state) === want

/-- The three constant tables against the formulas of FIPS 202, every entry. -/
def tables (oracle : Oracle) : Property IO := propertyM do
  pure do
    Keccak.keccakRC.length === 24
    Keccak.keccakRho.length === 25
    for round in List.range 24 do
      annotate s!"round {round}"
      toString (Keccak.keccakRC.getD round 0).toNat === (← oracle.ask ["rc", toString round])
    for lane in List.range 25 do
      annotate s!"lane {lane}"
      toString (Keccak.keccakRho.getD lane 99) === (← oracle.ask ["rho", toString lane])
      toString (Keccak.keccakPi lane) === (← oracle.ask ["pi", toString lane])

/-- The first byte of a padding: the domain bits and the first bit of `pad10*1`. -/
def genFirst : Gen UInt8 :=
  Gen.frequency [(1, Gen.element [0x01, 0x1F, 0x06]), (2, Gen.integral (.constant 1 0x7F))]

/-- The sponge under both hashes, at any padding byte: the rate of the state after absorbing. -/
def absorbAnyPadding (oracle : Oracle) : Property IO := propertyM do
  let first ← forAll genFirst
  let data ← forAllWith hex genMessage
  pure do
    classifyMessage data
    classify "the padding of Keccak-256 or of SHAKE256" (first = 0x01 || first = 0x1F)
    let state := Id.run
      (Keccak.absorbWith permutation first (data.length / Keccak.rate) (Vector.replicate 25 0) data)
    let want ← oracle.askBytes ["sponge", toString first.toNat, hex data, "136"]
    (Keccak.rateBytes state).toList === want

def padBlock (oracle : Oracle) : Property IO := propertyM do
  let first ← forAll genFirst
  let length ← forAll (Gen.frequency [(1, Gen.element [0, 135]), (1, Gen.element [1, 134]),
    (1, Gen.nat (.constant 0 135))])
  let rest ← forAllWith hex (genBytesN length)
  pure do
    cover 4 "the padding is one byte" (length = 135)
    cover 4 "the block holds the padding alone" (length = 0)
    Keccak.padBlock first rest === (← oracle.askBytes ["pad", toString first.toNat, hex rest])

/-- A rotation by less than 64 bits, against arithmetic on `Nat`. -/
def rotation : Property Id := property do
  let x ← forAll genUInt64
  let n ← forAll (Gen.frequency [(1, Gen.element [0, 1, 63]), (2, Gen.nat (.constant 0 63))])
  classify "no rotation" (n = 0)
  (Keccak.rot x n).toNat === x.toNat * 2 ^ n % 2 ^ 64 + x.toNat / 2 ^ (64 - n)

/-- The bytes of a lane and the lane of eight bytes are little-endian and inverse to each other. -/
def laneBytes : Property Id := property do
  let before ← forAllWith hex (genBytes (.linear 0 5))
  let word ← forAll genUInt64
  let bytes := Keccak.wordBytes word
  bytes.length === 8
  (bytes.zipIdx.map fun (byte, k) => byte.toNat * 256 ^ k).sum === word.toNat
  let padded := List.replicate (8 * before.length) (0 : UInt8) ++ bytes
  Keccak.littleEndianLane padded before.length === word
  Keccak.littleEndianLane (bytes.take 3) 0 === word &&& 0xFFFFFF

/-- The pure Python sponge of `evm/xmss.py`. -/
def pythonSponge (oracle : Oracle) : Property IO := propertyM do
  let data ← forAllWith hex genMessage
  let length ← forAll (genLength 2 300)
  let first ← forAll genFirst
  pure do
    classifyMessage data
    (← oracle.ask ["pure", "keccak", hex data]) === (← oracle.ask ["keccak", hex data])
    (← oracle.ask ["pure", "shake", hex data, toString length]) ===
      (← oracle.ask ["shake", hex data, toString length])
    if first = 0x01 then
      (← oracle.ask ["pure", "sponge", "1", hex data, "32"]) ===
        (← oracle.ask ["keccak", hex data])
    else if first = 0x1F then
      (← oracle.ask ["pure", "sponge", "31", hex data, toString length]) ===
        (← oracle.ask ["shake", hex data, toString length])

def pythonKeccakF (oracle : Oracle) : Property IO := propertyM do
  let lanes ← forAll genState
  pure do
    let state := hex (stateBytes (stateOf lanes))
    (← oracle.ask ["pure", "f", state]) === (← oracle.ask ["f", state])

end HashProperty

open HashProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let seed ← seedNumber
  let oracle ← Oracle.start "hash"
  let long := 300
  let ok ← checkSeeded seed "hash" [
    ("Keccak-256 at every length", ((keccak256 oracle).withTests cases).withCoverFrom long),
    ("SHAKE256 at every pair of lengths", ((shake256 oracle).withTests cases).withCoverFrom long),
    ("Keccak-f[1600] on any state", (keccakF oracle).withTests cases),
    ("the round constants, rotations and lane permutation of FIPS 202", (tables oracle).withTests 1),
    ("the sponge at any padding byte", ((absorbAnyPadding oracle).withTests cases).withCoverFrom long),
    ("the padded last block", ((padBlock oracle).withTests cases).withCoverFrom long),
    ("a rotation of a lane", (rotation.withTests cases).lift),
    ("the bytes of a lane", (laneBytes.withTests cases).lift),
    ("xmss.py: its pure sponge is Keccak-256 and SHAKE256",
      ((pythonSponge oracle).withTests cases).withCoverFrom long),
    ("xmss.py: its Keccak-f[1600]", (pythonKeccakF oracle).withTests cases)] select
  pure (if ok then 0 else 1)
