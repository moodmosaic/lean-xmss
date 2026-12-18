import Hedgehog

/-!
# Generators and text forms that every driver shares

The scheme's byte strings are lists of bytes (`Spec.Bytes`), so these are too.
-/

open Hedgehog

namespace Support

/-- Any byte; it shrinks to `0`. -/
def genByte : Gen UInt8 := Gen.integral (.constant 0 255)

/-- Bytes of a length in the range. -/
def genBytes (range : Range Nat) : Gen (List UInt8) := Gen.list range genByte

/-- Exactly `n` bytes. -/
def genBytesN (n : Nat) : Gen (List UInt8) := genBytes (.singleton n)

/-- A natural number below `2 ^ bits`: small ones, ones near the top, any one.

The edges of a fixed-width field hold most of its bugs, so two thirds of the
draws are near them. -/
def genNatBits (bits : Nat) : Gen Nat :=
  let top := 2 ^ bits - 1
  Gen.choice [Gen.nat (.exponential 0 top), (top - ·) <$> Gen.nat (.exponential 0 top),
    Gen.nat (.constant 0 top)]

/-- A 64-bit word, with the same bias to the edges. -/
def genUInt64 : Gen UInt64 := UInt64.ofNat <$> genNatBits 64

/-- The two digits of a byte. -/
def hexByte (b : UInt8) : List Char :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  [digit (b.toNat / 16), digit (b.toNat % 16)]

/-- Bytes in lower-case hexadecimal, `-` for none, so a line never has an empty word. -/
def hex (bytes : List UInt8) : String :=
  if bytes.isEmpty then "-" else String.ofList (bytes.flatMap hexByte)

/-- The value of a hexadecimal digit. -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The bytes that `hex` wrote, or none for another string. -/
def unhex? (text : String) : Option (List UInt8) :=
  if text = "-" then some []
  else
    let rec go : List Char → Array UInt8 → Option (List UInt8)
      | [], acc => some acc.toList
      | [_], _ => none
      | hi :: lo :: rest, acc => do
        go rest (acc.push (UInt8.ofNat ((← hexDigit? hi) * 16 + (← hexDigit? lo))))
    go text.toList #[]

/-- A list of byte strings, joined by `,`; `.` is the empty list. -/
def hexList (items : List (List UInt8)) : String :=
  if items.isEmpty then "." else ",".intercalate (items.map hex)

/-- A list of byte strings from `hexList`, or none. -/
def unhexList? (text : String) : Option (List (List UInt8)) :=
  if text = "." then some []
  else (text.splitOn ",").mapM unhex?

/-- A list of numbers, joined by `,`; `.` is the empty list. -/
def nats (values : List Nat) : String :=
  if values.isEmpty then "." else ",".intercalate (values.map toString)

/-- A list of numbers from `nats`, or none. -/
def unnatList? (text : String) : Option (List Nat) :=
  if text = "." then some []
  else (text.splitOn ",").mapM String.toNat?

/-- The number of cases, from the first argument that is a number, or the default. -/
def casesOf (args : List String) (default : Nat := 100) : Nat :=
  (args.findSome? String.toNat?).getD default

/-- Two texts are the same; a long one is cut in the report. -/
def sameText (name lean python : String) : TestT IO Unit :=
  ensure (lean == python)
    s!"{name}: the specification gives {lean.take 300}, Python {python.take 300}"

end Support
