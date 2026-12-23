import Support
import Hedgehog

/-!
# The repository's consistency checks

`python3 scripts/check.py` checks that the context, the parameters, the
statement check, the assembly and the wrapper are the ones the scripts
generate or read.  It does not run `lake build` or `forge test`.

Here the script runs on the repository as it is, and then on a copy with one
change (`oracle/gate.py`), which it must see.

```
lake exe gate-property            # 100 cases of each.
```
-/

open Hedgehog Support

namespace GateProperty

def check (oracle : Oracle) : Property IO := propertyM do
  pure do
    (← oracle.ask ["check"]) === "ok"
    (← oracle.ask ["pythonopt"]) === "ok"

/-- Every change finds the text it changes.  A change that finds none is not
made, and a property that must fail would then fail for that alone. -/
def applies (oracle : Oracle) : Property IO := propertyM do
  pure do
    (← oracle.ask ["absent"]) === "-"

def mutation (oracle : Oracle) (names : List String) : Property IO := propertyM do
  let name ← forAllWith id (Gen.element names)
  pure do
    annotate name
    (← oracle.ask ["mutate", name]) === "caught"

def unchecked (oracle : Oracle) (name : String) : Property IO := propertyM do
  pure do
    annotate name
    (← oracle.ask ["mutate", name]) === "caught"

end GateProperty

open GateProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let seed ← seedNumber
  let oracle ← Oracle.start "gate"
  let names := (← oracle.askIO ["mutationnames"]).splitOn "\t" |>.filter (· ≠ "")
  let pairs := names.filterMap fun word =>
    match word.splitOn ":" with
    | [kind, name] => some (kind, name)
    | _ => none
  let caught := (pairs.filter (·.1 == "caught")).map (·.2)
  let gaps := (pairs.filter (·.1 == "gap")).map (·.2)
  if caught.isEmpty || gaps.isEmpty then
    throw (IO.userError "the gate oracle gave no mutations")
  let ok ← checkSeeded seed "gate" [
    ("scripts/check.py passes on this tree", (check oracle).withTests 1),
    ("every change finds its text", (applies oracle).withTests 1),
    ("a changed parameter or checked file is caught",
      ((mutation oracle caught).withTests cases).withShrinkTries 20)] select
  let gapProps := gaps.map fun name =>
    (s!"the check catches a change of {name}", (unchecked oracle name).withTests 1)
  let found ← checkSeeded seed "gate, findings" gapProps select
    (mustFail := true)
  pure (if ok && found then 0 else 1)
