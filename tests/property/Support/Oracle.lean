import Support.Gen
import Hedgehog

/-!
# A reference implementation in another process

The theorems of `formal/` are about the Lean specification over a random
permutation.

They do not say that the Python reference signer or the EVM verifier is that
specification.

An oracle is a Python program under `oracle/` that runs one of them, or a
library that the specification did not write.

It reads one command per line and answers each with one line.

The words of a line are separated by tabs, and bytes are in hexadecimal, `-`
for none.

An answer that starts with `error` says the reference refused the input.

The interpreter is `.venv/bin/python` of this package, or the one
`LEANXMSS_ORACLE_PYTHON` names.

`oracle/requirements.txt` lists what it needs.
-/

open Hedgehog

namespace Support

/-- The oracle process: one command line in, one answer line out. -/
structure Oracle where
  stdin : IO.FS.Handle
  stdout : IO.FS.Handle

/-- Start `oracle/<name>.py`, from the directory of this package. -/
def Oracle.start (name : String) : IO Oracle := do
  let python := (← IO.getEnv "LEANXMSS_ORACLE_PYTHON").getD ".venv/bin/python"
  let child ← IO.Process.spawn
    { cmd := python, args := #["-I", s!"oracle/{name}.py"],
      stdin := .piped, stdout := .piped, stderr := .inherit }
  pure ⟨child.stdin, child.stdout⟩

/-- Send a command and read its answer, outside a test. -/
def Oracle.askIO (oracle : Oracle) (words : List String) : IO String := do
  oracle.stdin.putStrLn ("\t".intercalate words)
  oracle.stdin.flush
  let line ← oracle.stdout.getLine
  if line.isEmpty then throw (IO.userError "the oracle gave no answer")
  pure (String.ofList (line.toList.filter (· ≠ '\n')))

/-- Send a command and read its answer. -/
def Oracle.ask (oracle : Oracle) (words : List String) : TestT IO String :=
  evalIO (oracle.askIO words)

/-- The bytes of an answer; another answer fails the test. -/
def Oracle.askBytes (oracle : Oracle) (words : List String) : TestT IO (List UInt8) := do
  let answer ← oracle.ask words
  match unhex? answer with
  | some bytes => pure bytes
  | none => failWith s!"the oracle answered {answer}"

/-- A boolean answer, `true` or `false`. -/
def Oracle.askBool (oracle : Oracle) (words : List String) : TestT IO Bool := do
  let answer ← oracle.ask words
  match answer with
  | "true" => pure true
  | "false" => pure false
  | _ => failWith s!"the oracle answered {answer}"

end Support
