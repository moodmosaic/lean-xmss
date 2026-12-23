import Support
import Hedgehog

/-!
# The repository's consistency checks

`python3 scripts/check.py` checks that the context, the parameters, the
statement check, the assembly and the wrapper are the ones the scripts
generate or read.  It does not run `lake build` or `forge test`.

Here the script runs on the repository as it is, and then on a copy with one
change (`oracle/gate.py`), which it must see.  The script reads no README, so
the lengths that the READMEs give of the bytecode are held to the files here.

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

/-- A README gives the number of bytes of a bytecode file. -/
def figure (oracle : Oracle) (name : String) : Property IO := propertyM do
  pure do
    annotate name
    let answer ← oracle.ask ["figure", name]
    match answer.splitOn "\t" with
    | [stated, bytes] => stated === bytes
    | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The names of one kind in an answer of `<kind>:<name>` words. -/
def namesOf (answer kind : String) : List String :=
  (answer.splitOn "\t").filterMap fun word =>
    match word.splitOn ":" with
    | [k, name] => if k == kind then some name else none
    | _ => none

end GateProperty

open GateProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let seed ← seedNumber
  let oracle ← Oracle.start "gate"
  let names ← oracle.askIO ["mutationnames"]
  let caught := namesOf names "caught"
  let gaps := namesOf names "gap"
  let figures ← oracle.askIO ["figurenames"]
  let held := namesOf figures "held"
  if caught.isEmpty || gaps.isEmpty || held.isEmpty then
    throw (IO.userError "the gate oracle gave no mutations")
  let heldProps := held.map fun name =>
    (s!"the {name} is that of the file", (figure oracle name).withTests 1)
  let ok ← checkSeeded seed "gate" ([
    ("scripts/check.py passes on this tree", (check oracle).withTests 1),
    ("every change finds its text", (applies oracle).withTests 1),
    ("a changed parameter or checked file is caught",
      ((mutation oracle caught).withTests cases).withShrinkTries 20)] ++
    heldProps) select
  let gapProps := gaps.map fun name =>
    (s!"the check catches a change of {name}", (unchecked oracle name).withTests 1)
  let staleProps := (namesOf figures "stale").map fun name =>
    (s!"the {name} is that of the file", (figure oracle name).withTests 1)
  let found ← checkSeeded seed "gate, findings" (gapProps ++ staleProps) select
    (mustFail := true)
  pure (if ok && found then 0 else 1)
