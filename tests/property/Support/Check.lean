import Hedgehog

/-!
# A run from one seed

The runner of lean-hedgehog draws a seed for each property and names one only
when a property fails.

Here a driver draws one number, prints it, and checks every property from the
seed of that number, so a run that passed can be run again as it was.

`LEANXMSS_SEED` gives the number.
-/

open Hedgehog

namespace Support

/-- The number of a run: `LEANXMSS_SEED`, or 64 bits from the system.  It is
printed, since a run that passed names no seed. -/
def seedNumber : IO Nat := do
  let number ← match ← IO.getEnv "LEANXMSS_SEED" with
    | some text =>
      match text.toNat? with
      | some n => pure n
      | none => throw (IO.userError
        s!"LEANXMSS_SEED: expected a number, got {text.quote}")
    | none =>
      let bytes ← IO.getRandomBytes 8
      pure (bytes.foldl (fun n b => n * 256 + b.toNat) 0)
  say s!"seed {number}"
  pure number

/-- `Hedgehog.checkGroup` with every property checked from the seed of one
number. -/
def checkSeeded (number : Nat) (name : String)
    (properties : List (String × Property IO)) (select : Selection := {})
    (mustFail : Bool := false) : IO Bool := do
  let selected := properties.filter fun (name, _) => select.selects name
  if selected.isEmpty then return true
  say s!"━━━ {name} ━━━"
  let mut ok := true
  for (name, p) in selected do
    let p := match select.shrinkTries with
      | some n => p.withShrinkTries n
      | none => p
    let r ← match select.recheck with
      | some (size, seed) => p.recheck size seed
      | none => p.report (Seed.ofNat number)
    say (r.render name)
    let failed := match r.status with
      | .failed _ => true
      | _ => false
    ok := ok && (if mustFail then failed else r.ok)
  pure ok

end Support
