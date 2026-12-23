import Support
import Hedgehog

/-!
# The specification's signer at a key of 1,024 leaves

`Property/Spec.lean` tests the signer's boundaries and the verifier on vectors.
Here the specification signs whole messages at leaf indices `0`, `235` and
`1023` of the pruned key over `0..=1023`, rebuilding its `2^10` one-time keys
at each leaf, and its answer is held to `evm/xmss.py` and to the repository's
vector.

It also signs with a key of `2^11` leaves at a leaf index from `1024` on,
where the `2^10` one-time keys that the signer rebuilds do not start at leaf
`0`; signs at the last leaf indices below `2^b` for `b` up to 32; and runs
`keygen` whole at `b = 10` and `b = 11`.

A case takes minutes, so this driver is run on its own.

```
lake exe slow-property            # 1 case
lake exe slow-property 3
```
-/

open Hedgehog Support

namespace SlowProperty

open leanXMSS leanXMSS.Model leanXMSS.Spec

def parseLevels (text : String) : Option (List (List Bytes)) :=
  (text.splitOn ";").mapM unhexList?

/-- A key of the standard pruned range `0..=1023`, the seed and message of
`formal/Tests/Spec.lean`. -/
def lowKeySigns (oracle : Oracle) : Property IO := propertyM do
  pure do
    let seed := (List.range 32).map fun i => (i + 0x80).toUInt8
    let m := (List.range 40).map fun i => (i + 0x21).toUInt8
    let answer ← oracle.ask ["speckey", hex seed, toString CACHED]
    match answer.splitOn "\t" with
    | [P, prf, root, upperText] =>
      match unhex? P, unhex? prf, unhex? root, parseLevels upperText with
      | some P, some prf, some root, some upper =>
        let sk : SecretKey := ⟨seed, P, prf, root, CACHED, upper⟩
        ensure (upper.length == H - CACHED + 1) "the key has another number of upper levels"
        -- The vector of the repository is the signer's at 235.
        let vectorText ← oracle.ask ["vector", "0"]
        match vectorText.splitOn "\t" with
        | [_, label_, pkVec, mVec, sigVec] =>
          annotate s!"vector {label_}"
          ensure (pkVec == hex (P ++ root)) "the vector's public key is not this key's"
          ensure (mVec == hex m) "the vector's message is not this message"
          let vectorSig := match unhex? sigVec with
            | some bytes => bytes
            | none => []
          let (signed235, calls235) := runCounted (sign sk 235 m)
          match signed235 with
          | none => failWith "the specification signs nothing at 235"
          | some sig =>
            ensure (sig == vectorSig) "the specification's signature at 235 is not the vector"
            let (ok, verifyCalls) := runCounted (verify (P ++ root) m sig)
            ok === true
            verifyCalls.count === 126
            let out ← oracle.ask ["sign", hex seed, "0", "1023", "235", hex m]
            match out.splitOn "\t" with
            | [pkHex, sigHex] =>
              ensure (pkHex == hex (P ++ root) && sigHex == hex sig)
                "xmss.py does not give the vector at 235"
            | _ => failWith s!"the oracle answered {out.take 200}"
            -- The cost model of the signature: the fixed cost and one digest
            -- per attempt of the search.
            let (R0bytes, _) := runCounted (keccak256 (prf ++ P ++ FRAME ++ m ++ be 4 235))
            let R0 := toNat (R0bytes.take N)
            let R := toNat ((sig.drop 4).take N)
            let tries := (R + 2 ^ (8 * N) - R0) % 2 ^ (8 * N) + 1
            annotate s!"the signature at 235 took {tries} randomizers"
            classify "the first randomizer is taken" (tries = 1)
            calls235.count === 272556 + tries
            calls235.other === 0
            -- The other leaf indices of the same pruned key.
            for e in [0, 1023] do
              annotate s!"leaf {e}"
              let out ← oracle.ask ["sign", hex seed, "0", "1023", toString e, hex m]
              match out.splitOn "\t" with
              | [pkHex, sigHex] =>
                let (signed, calls) := runCounted (sign sk e m)
                match signed with
                | none => failWith s!"the specification signs nothing at {e}"
                | some sigE =>
                  ensure (pkHex == hex (P ++ root)) "the oracle signed under another key"
                  sameText s!"the signature at {e}" (hex sigE) sigHex
                  let (ok, verifyCalls) := runCounted (verify (P ++ root) m sigE)
                  ok === true
                  verifyCalls.count === 126
                  let (R0bytes, _) := runCounted (keccak256 (prf ++ P ++ FRAME ++ m ++ be 4 e))
                  let R0 := toNat (R0bytes.take N)
                  let R := toNat ((sigE.drop 4).take N)
                  let tries := (R + 2 ^ (8 * N) - R0) % 2 ^ (8 * N) + 1
                  annotate s!"leaf {e} took {tries} randomizers"
                  calls.count === 272556 + tries
                  calls.other === 0
              | _ => failWith s!"the oracle answered {out.take 200}"
        | _ => failWith s!"the oracle answered {vectorText.take 200}"
      | _, _, _, _ => failWith "the oracle gave no low key"
    | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The permutations of a signature besides its search, `SIGN_FIXED` of
`scripts/scheme.py`. -/
def signFixed : Nat := 272556

/-- A key of `b = 11` signs at a leaf index of its second block of `2^CACHED`.

`path` rebuilds the one-time keys of the block that holds the leaf.  With
`b ≤ CACHED` there is one block and it starts at leaf `0`.  Here it starts at
`1024`: `merkle` numbers its nodes from there, `path` subtracts that start
from each sibling's index, and the sibling at level `CACHED` is the node at
`0`, which the key holds, not a surrogate.

The key's levels come from `keygen_range` of `evm/xmss.py`, since `keygen` at
`b = 11` is 544,810 permutations.  The message is one whose search the oracle
found to end within 200 attempts; the three leaves of the other property take
whole searches. -/
def secondBlockSigns (oracle : Oracle) : Property IO := propertyM do
  let b := CACHED + 1
  let seed ← forAllWith hex (genBytesN 32)
  let e ← forAll (Gen.frequency [
    (1, Gen.element [2 ^ CACHED, 2 ^ CACHED + 1, 2 ^ b - 2, 2 ^ b - 1]),
    (1, Gen.nat (.constant (2 ^ CACHED) (2 ^ b - 1)))])
  let nonce ← forAll (Gen.nat (.constant 0 (2 ^ 32 - 1)))
  pure do
    classify "the first or the last leaf of the block"
      (e = 2 ^ CACHED || e = 2 ^ b - 1)
    let answer ← oracle.ask ["speckey", hex seed, toString b]
    match answer.splitOn "\t" with
    | [P, prf, root, upperText] =>
      match unhex? P, unhex? prf, unhex? root, parseLevels upperText with
      | some P, some prf, some root, some upper =>
        let sk : SecretKey := ⟨seed, P, prf, root, b, upper⟩
        upper.map (·.length) === List.replicate (H - CACHED) 2 ++ [1]
        let range := ["0", toString (2 ^ b - 1), toString e]
        let found ← oracle.ask
          (["shortmessage", hex seed] ++ range ++ ["200", toString nonce])
        match found.splitOn "\t" with
        | [mText, triesText] =>
          match unhex? mText, triesText.toNat? with
          | some m, some tries =>
            let reference ← oracle.ask
              (["signref", hex seed] ++ range ++ [hex m])
            let (signed, calls) := runCounted (sign sk e m)
            match signed with
            | none => failWith s!"the specification signs nothing at {e}"
            | some sig =>
              sameText s!"the signature at {e}"
                (hex (P ++ root) ++ "\t" ++ hex sig) reference
              let (ok, verifyCalls) := runCounted (verify (P ++ root) m sig)
              ok === true
              verifyCalls.count === 126
            calls.count === signFixed + tries
            calls.other === 0
            run (sign sk (2 ^ b) m) === none
          | _, _ => failWith s!"the oracle answered {found.take 200}"
        | _ => failWith s!"the oracle answered {found.take 200}"
      | _, _, _, _ => failWith "the oracle gave no key"
    | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The levels from `CACHED` up that `path` reads for leaf `e`: at each level
the sibling of the node above `e`, at its index, and nothing before it; then
the root.  `siblings` are those of the levels `CACHED` to `H - 1`.

A key holds every node of these levels.  `path` reads one of each, so the
others are left empty: near leaf `2^32 - 1` the sibling of level 10 is the
node at `2^22 - 2`, after four million empty ones. -/
def upperFor (e : Nat) (siblings : List Bytes) (root : Bytes) :
    List (List Bytes) :=
  siblings.zipIdx.map (fun (sibling, k) =>
    List.replicate ((e / 2 ^ (CACHED + k)).xor 1) [] ++ [sibling]) ++ [[root]]

/-- `sign` at the last leaf indices below `2^b`, for `b` from 12 to 32.

A key of such a `b` cannot be generated here.  As the vectors of
`formal/Tests/Spec.lean` do for the verifier, the reference makes a key over
one block of `2^CACHED` leaf indices, `keygen_range(S, first, first + 1023)`,
whose nodes outside the block are surrogates, and signs with it.  The
specification signs with the secret key of the same `P`, `SK.prf` and root,
`b`, and above the block the siblings of the reference's path
(`upperFor`).  `sign` reads `P` and does not derive it, so the two must give
the same bytes.

What the specification computes itself is what an index near the top of its
four bytes reaches: the refusal from `2^b` on, `R0` and the digest at the
leaf index, the `2^CACHED` one-time keys of a block that ends at `2^b - 1`,
the nodes above them at indices up to `2^22 - 1`, and the index of each
sibling above the block. -/
def topSigns (oracle : Oracle) : Property IO := propertyM do
  let seed ← forAllWith hex (genBytesN 32)
  let b ← forAll (Gen.frequency [
    (2, pure H), (2, pure (H - 1)),
    (1, Gen.nat (.constant (CACHED + 2) (H - 2)))])
  let back ← forAll (Gen.frequency [
    (3, pure 0), (1, Gen.nat (.constant 1 3))])
  let at_ ← forAll (Gen.frequency [
    (1, Gen.element [0, 2 ^ CACHED - 1]),
    (1, Gen.nat (.constant 0 (2 ^ CACHED - 1)))])
  let nonce ← forAll (Gen.nat (.constant 0 (2 ^ 32 - 1)))
  pure do
    let first := 2 ^ b - (back + 1) * 2 ^ CACHED
    let e := first + at_
    classify "the whole tree, b = 32" (b = H)
    classify "half the tree, b = 31" (b = H - 1)
    classify "the last leaf of the key" (e = 2 ^ b - 1)
    let range := [toString first, toString (first + 2 ^ CACHED - 1)]
    let answer ← oracle.ask (["rangekey", hex seed] ++ range)
    let found ← oracle.ask (["shortmessage", hex seed] ++ range ++
      [toString e, "200", toString nonce])
    match (answer.splitOn "\t").mapM unhex?, found.splitOn "\t" with
    | some [P, prf, root], [mText, triesText] =>
      match unhex? mText, triesText.toNat? with
      | some m, some tries =>
        let reference ← oracle.ask (["signref", hex seed] ++ range ++
          [toString e, hex m])
        match (reference.splitOn "\t").mapM unhex? with
        | some [pk, sigRef] =>
          ensure (pk == P ++ root) "the reference signed under another key"
          let siblings := (chunks (sigRef.drop (4 + N + V * N)) N).drop CACHED
          let sk : SecretKey :=
            ⟨seed, P, prf, root, b, upperFor e siblings root⟩
          let (signed, calls) := runCounted (sign sk e m)
          match signed with
          | none => failWith s!"the specification signs nothing at {e}"
          | some sig =>
            sameText s!"the signature at {e}" (hex sig) (hex sigRef)
            let (ok, verifyCalls) := runCounted (verify pk m sig)
            ok === true
            verifyCalls.count === 126
          calls.count === signFixed + tries
          calls.other === 0
          -- The leaf index after the last of the key is refused unhashed.
          let (past, pastCalls) := runCounted (sign sk (2 ^ b) m)
          past === none
          pastCalls.count === 0
        | _ => failWith s!"the oracle answered {reference.take 200}"
      | _, _ => failWith s!"the oracle answered {found.take 200}"
    | _, _ => failWith s!"the oracle answered {answer.take 200}"

/-- `keygen` whole at `b = 10` and `b = 11`, against
`keygen_range(S, 0, 2^b - 1)`: the public key, the randomizer's secret, the
levels kept and the permutations.

`Property/Spec.lean` runs `keygen` for `b` up to 6, where the key keeps its
levels from `b` up.  From `b = CACHED` on it keeps them from `CACHED` up, and
at `b = 11` level 10 has two nodes and no surrogate.  These are 272,428 and
544,810 permutations. -/
def keygenWhole (oracle : Oracle) : Property IO := propertyM do
  let seed ← forAllWith hex (genBytesN 32)
  let b ← forAll (Gen.element [CACHED, CACHED + 1])
  pure do
    classify "b = 11" (b = CACHED + 1)
    let ((pk, sk), calls) := runCounted (keygen seed (Fin.ofNat (H + 1) b))
    let answer ← oracle.ask ["speckey", hex seed, toString b]
    match answer.splitOn "\t" with
    | [P, prf, root, upperText] =>
      sameText "P" (hex sk.P) P
      sameText "SK.prf" (hex sk.prf) prf
      sameText "the root" (hex sk.root) root
      sameText "the public key" (hex pk) (P ++ root)
      ensure (parseLevels upperText == some sk.upper)
        "the levels kept are not those of the reference"
      sk.upper.map (·.length) ===
        (List.range (H - CACHED)).map (fun k => if CACHED + k < b then
          2 ^ (b - CACHED - k) else 2) ++ [1]
    | _ => failWith s!"the oracle answered {answer.take 200}"
    sk.S === seed
    sk.b === b
    let cost ← oracle.ask ["keygencost", toString b]
    (cost.splitOn "\t").head? === some (toString calls.count)
    calls.other === 0

end SlowProperty

open SlowProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args 1
  let select ← Selection.fromEnv
  let seed ← seedNumber
  let oracle ← Oracle.start "spec"
  let ok ← checkSeeded seed "slow" [
    ("a whole signature of the pruned key at three leaves",
      (lowKeySigns oracle).withTests cases),
    ("a signature in the second block of a key of 2,048 leaves",
      ((secondBlockSigns oracle).withTests cases).withShrinkTries 2),
    ("a signature at the last leaves below 2^b, up to b = 32",
      ((topSigns oracle).withTests cases).withShrinkTries 2),
    ("keygen whole at b = 10 and b = 11",
      ((keygenWhole oracle).withTests cases).withShrinkTries 2)]
    select
  pure (if ok then 0 else 1)
