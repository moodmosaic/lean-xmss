import Property.Evm.Call
import Hedgehog

/-!
# The creation of the verifier and the check of its code hash

`evm/bytecode/leanxmss_initcode.hex` is an 18-byte constructor and then the
runtime.  `evm/src/LeanXmss.sol` holds the Keccak-256 of the runtime as
`RUNTIME_CODEHASH` and compares the code hash of an address with it.

Upstream's pull request 64 proves on the EVM model of EthLib that the
creation bytecode, run with no value, returns the runtime for 182 gas, and
with value reverts with no output for 20 gas, the state and the substate
kept (`initcode_returns_code`, `initcode_reverts_of_value`).

Here the same bytes run in the Python execution specs: as a frame, as a
creation transaction, and under CREATE and CREATE2.  The hashes and the
addresses that the specs give are held to the Keccak-256 of `formal/`.
-/

open Hedgehog Support

namespace EvmProperty

open leanXMSS leanXMSS.Spec

/-- The Keccak-256 of `formal/`, run over Keccak-f[1600]. -/
def keccak (bytes : List UInt8) : List UInt8 := run (keccak256 bytes)

/-- The four bytes that select a function or an error of this signature. -/
def selectorOf (signature : String) : List UInt8 :=
  (keccak signature.toUTF8.toList).take 4

/-- The gas of the constructor with no value, and of its revert on value. -/
def constructorGas : Nat := 182

def valueRevertGas : Nat := 20

/-- What the deposit of a byte of code costs. -/
def depositGas : Nat := 200

/-- The accounts of `oracle/frames.py`: the sender of a creation
transaction, the factory that runs CREATE and CREATE2, and the verifier. -/
def senderAddress : List UInt8 := List.replicate 20 0xca

def factoryAddress : List UInt8 := List.replicate 20 0xfa

def verifierAddress : List UInt8 :=
  (List.replicate 10 [0xc0, 0xde]).flatten

/-- The address of a creation by an account at a nonce below 128: the last 20
bytes of the Keccak-256 of the RLP list of the two. -/
def createAddress (creator : List UInt8) (nonce : Nat) : List UInt8 :=
  (keccak ([0xd6, 0x94] ++ creator ++
    [if nonce = 0 then 0x80 else nonce.toUInt8])).drop 12

/-- The address of a creation by CREATE2 (EIP-1014). -/
def create2Address (creator : List UInt8) (salt : Nat)
    (init : List UInt8) : List UInt8 :=
  (keccak ([0xff] ++ creator ++ be 32 salt ++ keccak init)).drop 12

/-- What the driver reads of the tree before any test: the two bytecode
files, the code hash that the Solidity library holds, and the forks of the
execution specs. -/
structure Deployment where
  runtime : List UInt8
  initcode : List UInt8
  /-- `RUNTIME_CODEHASH` of `evm/src/LeanXmss.sol`. -/
  codehash : List UInt8
  /-- The forks from Shanghai on, oldest first. -/
  forks : List String
  /-- The fork before Shanghai. -/
  before : String

def readHex (path : String) : IO (List UInt8) := do
  let text ← IO.FS.readFile path
  match unhex? (String.ofList (text.toList.filter (!·.isWhitespace))) with
  | some bytes => pure bytes
  | none => throw (IO.userError s!"{path} is not hexadecimal")

def Deployment.load (oracle : Oracle) : IO Deployment := do
  let runtime ← readHex "../../evm/bytecode/leanxmss.hex"
  let initcode ← readHex "../../evm/bytecode/leanxmss_initcode.hex"
  let source ← IO.FS.readFile "../../evm/src/LeanXmss.sol"
  let codehash ← match source.splitOn "RUNTIME_CODEHASH = 0x" with
    | [_, after] =>
      match unhex? (String.ofList (after.toList.take 64)) with
      | some bytes => pure bytes
      | none => throw (IO.userError "RUNTIME_CODEHASH is not 32 bytes")
    | _ => throw (IO.userError "LeanXmss.sol sets no RUNTIME_CODEHASH")
  match (← oracle.askIO ["forks"]).splitOn "\t" with
  | [forks, before] =>
    pure ⟨runtime, initcode, codehash, forks.splitOn ",", before⟩
  | answer => throw (IO.userError s!"the oracle gave no forks: {answer}")

/-- The gas that a creation needs: the constructor and the deposit of the
runtime. -/
def Deployment.creationGas (d : Deployment) : Nat :=
  constructorGas + depositGas * d.runtime.length

/-- The forks that know the delegation of EIP-7702, and that the compiler of
`evm/foundry.toml` writes for. -/
def Deployment.fromPrague (d : Deployment) : List String :=
  d.forks.dropWhile (· != "prague")

/-- The files of the tree agree before anything runs: the creation bytecode
ends with the runtime, and the library holds the runtime's Keccak-256. -/
def filesAgree (d : Deployment) : Property IO := propertyM do
  pure do
    d.runtime.length === 780
    d.initcode.length === 798
    d.initcode.drop (d.initcode.length - d.runtime.length) === d.runtime
    ensure (d.codehash == keccak d.runtime)
      s!"LeanXmss.sol holds {hex d.codehash}, and the Keccak-256 of the \
        runtime is {hex (keccak d.runtime)}"
    d.forks.head? === some "shanghai"
    ensure (d.forks.contains "prague") "the execution specs hold no Prague"

/-! ### The creation bytecode as a frame -/

/-- Bytes after the creation bytecode, none half of the time. -/
def genSuffix : Gen (List UInt8) :=
  Gen.frequency [(1, pure []), (1, genBytes (.linear 1 40))]

/-- The creation bytecode run as the code of a frame, however entered.

With no value and 182 gas or more it returns the runtime, byte for byte, for
182 gas; with less it is out of gas.  With value it reverts with no output
for 20 gas.  Bytes after the creation bytecode change nothing.  It hashes
nothing, changes nothing and reads its call alone, so a STATICCALL runs it as
any call does. -/
def initcodeFrame (v : Verifier) (d : Deployment) : Property IO :=
  propertyM do
    let oracle := v.oracle
    let fork ← forAll (Gen.element d.forks)
    let suffix ← forAllWith hex genSuffix
    let (kind, wei) ← forAll (Gen.frequency [
      (1, ("direct", ·) <$> Gen.element [1, 10 ^ 18]), (5, genEntry)])
    let limit ← forAll genGasLimit
    pure do
      let needed := if wei = 0 then constructorGas else valueRevertGas
      let gas := limit.of needed
      -- CALL and CALLCODE add 2,300 gas to a call that sends value.
      let given := if wei > 0 && (kind = "call" || kind = "callcode")
        then gas + 2300 else gas
      let frame ← askFrame oracle ["at", fork, hex suffix, kind, "-",
        toString gas, toString wei]
      let result := frame.result
      annotate s!"{given} gas, {result.status} {frame.error}"
      label kind
      classify "bytes after the creation bytecode" (!suffix.isEmpty)
      classify "the frame sees a value" (wei > 0)
      cover 5 "out of gas" (given < needed)
      cover 5 "the gas of the constructor and no more" (given = needed)
      if given < needed then
        result.status === "halt"
        frame.error === "OutOfGasError"
        result.output === []
        result.gas === given
      else if wei = 0 then
        result.status === "ok"
        gives "the code returned" result.output d.runtime
        result.gas === constructorGas
      else
        result.status === "revert"
        result.output === []
        result.gas === valueRevertGas
      result.inputs.length === 0
      frame.changedNothing
      if kind != "direct" then
        frame.flag === some (if result.status = "ok" then 1 else 0)
        frame.returned === result.output

/-! ### Creations -/

/-- A creation as the oracle ran it, and a call of what it made. -/
structure Creation where
  /-- Whether a creation frame ran. -/
  made : Bool
  status : String
  error : String
  /-- The gas that the creation frame got, and what the creation used of
  it, the deposit of the code included. -/
  gas : Nat
  used : Nat
  /-- The gas that the constructor used. -/
  constructor : Nat
  address : List UInt8
  /-- The word that CREATE or CREATE2 left to the factory. -/
  returned : List UInt8
  code : List UInt8
  /-- EXTCODEHASH of the address after the creation. -/
  hash : List UInt8
  nonce : Nat
  balance : Nat
  touched : String
  /-- A call of the account made, when it has code. -/
  call : Option Result

/-- A creation by `how`, whose frame gets `gas`: `tx` for a creation
transaction, `create` and `create2` for a factory, and the last two after
`static` for a factory that a STATICCALL entered. -/
def runCreation (oracle : Oracle) (fork how : String) (suffix : List UInt8)
    (salt gas wei : Nat) (calldata : List UInt8) : TestT IO Creation := do
  let answer ← oracle.ask ["create", fork, how, hex suffix, toString salt,
    toString gas, toString wei, hex calldata]
  match answer.splitOn "\t" with
  | [made, status, error, gas, used, constructor, address, returned, code,
      hash, nonce, balance, touched, callStatus, callOutput, callGas,
      callInputs] =>
    match unhex? address, unhex? returned, unhex? code, unhex? hash with
    | some address, some returned, some code, some hash =>
      let call := match unhex? callOutput, callGas.toNat?,
          parseInputs callInputs with
        | some output, some gas, some inputs =>
          some ⟨callStatus, output, gas, inputs⟩
        | _, _, _ => none
      pure ⟨made = "made", status, error, gas.toNat?.getD 0,
        used.toNat?.getD 0, constructor.toNat?.getD 0, address, returned,
        code, hash, nonce.toNat?.getD 0, balance.toNat?.getD 0, touched,
        call⟩
    | _, _, _, _ => failWith s!"the oracle answered {answer.take 200}"
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- A salt of CREATE2: an end of its 256 bits, or any. -/
def genSalt : Gen Nat :=
  Gen.frequency [
    (1, Gen.element [0, 1, 2 ^ 255, 2 ^ 256 - 1]), (1, genNatBits 256)]

/-- How a creation is made, a static caller one time in eight. -/
def genHow : Gen String :=
  Gen.frequency [
    (7, Gen.element ["tx", "create", "create2"]),
    (1, Gen.element ["staticcreate", "staticcreate2"])]

/-- A creation of the verifier by a transaction, by CREATE and by CREATE2.

With no value and the gas of the constructor and the deposit, 182 and 200 for
each of the 780 bytes, the account at the address of the creation holds the
runtime, byte for byte: its code hash is `RUNTIME_CODEHASH`, its nonce 1, its
balance zero, and a call of it answers as the verifier that the other
properties call.  With one gas less, or with value, nothing is made.  Under a
STATICCALL the factory fails before any creation.  Bytes after the creation
bytecode move the address under CREATE2 and nothing else. -/
def creationLeavesRuntime (v : Verifier) (d : Deployment) : Property IO :=
  propertyM do
    let oracle := v.oracle
    let fork ← forAll (Gen.element d.forks)
    let how ← forAll genHow
    let suffix ← forAllWith hex genSuffix
    let salt ← forAll genSalt
    let wei ← forAll
      (Gen.frequency [(5, pure 0), (1, Gen.element [1, 10 ^ 18])])
    let limit ← forAll genGasLimit
    let key ← forAll genKey
    let m ← forAllWith hex genMessage
    let change ← forAll genChange
    pure do
      let (t, _) ← materialize oracle key m change
      let calldata := encodeCanonical v.selector t
      let init := d.initcode ++ suffix
      let needed := if wei = 0 then d.creationGas else valueRevertGas
      -- A static caller gets gas to spare: its factory fails at any gas.
      let gas := if how.startsWith "static" then GasLimit.ample.of 0
        else limit.of needed
      let made ← runCreation oracle fork how suffix salt gas wei calldata
      annotate s!"{gas} gas of {needed}: {made.status} {made.error}"
      label how
      classify "bytes after the creation bytecode" (!suffix.isEmpty)
      classify "the creation sends value" (wei > 0)
      if how.startsWith "static" then
        -- CREATE and CREATE2 write, which a static frame may not.
        made.made === false
        made.error === "WriteInStaticContext"
        made.returned === word 0
      else
        made.made === true
        made.gas === gas
        let address := match how with
          | "tx" => createAddress senderAddress 0
          | "create" => createAddress factoryAddress 1
          | _ => create2Address factoryAddress salt init
        gives "the address" made.address address
        let succeeds := wei = 0 && gas ≥ needed
        cover 5 "the creation succeeds" succeeds
        cover 5 "the gas of the creation and no more"
          (wei = 0 && gas = needed)
        cover 5 "one gas short of the deposit" (wei = 0 && gas + 1 = needed)
        classify "the constructor runs out of gas"
          (wei = 0 && gas < constructorGas)
        if succeeds then
          made.status === "ok"
          made.used === d.creationGas
          made.constructor === constructorGas
          gives "the code made" made.code d.runtime
          gives "the code hash" made.hash d.codehash
          made.nonce === 1
          if how != "tx" then made.returned === be 12 0 ++ address
          match made.call with
          | none => failWith "the account made was not called"
          | some called =>
            let direct ← callVerifier oracle calldata
            ensure (called.status == direct.status &&
                called.output == direct.output && called.gas == direct.gas)
              s!"a call of the account made gives {called.status} \
                {hex called.output} for {called.gas} gas, and of the \
                verifier {direct.status} {hex direct.output} for \
                {direct.gas}"
            ensure (called.inputs == direct.inputs)
              "the account made hashes other inputs than the verifier"
        else
          if wei > 0 then
            made.status === (if gas ≥ needed then "revert" else "halt")
            made.constructor === min gas valueRevertGas
          else
            made.status === "halt"
            made.error === "OutOfGasError"
            made.used === gas
            made.constructor === min gas constructorGas
          made.code === []
          made.hash === word 0
          made.nonce === 0
          -- The factory keeps a 64th of its gas: after a creation of little
          -- gas it has none left to return the word, and returns nothing.
          if how != "tx" && !made.returned.isEmpty then
            made.returned === word 0
        made.balance === 0
        made.touched === "-"

/-! ### The check of the code hash -/

/-- What an address holds when the library is asked about it. -/
inductive Held where
  | runtime
  /-- The runtime with one bit changed. -/
  | flipped (pos bit : Nat)
  | longer (front : Bool) (bytes : List UInt8)
  | shorter (front : Bool) (count : Nat)
  | initcode
  | other (code : List UInt8)
  /-- An account of nonce 1 and no code. -/
  | noCode
  /-- An account of some balance and nothing else. -/
  | funded
  /-- An account of nothing, and no account. -/
  | empty
  | absent
  /-- An account that EIP-7702 delegates to the verifier. -/
  | delegated
  deriving Repr

def genHeld : Gen Held :=
  Gen.frequency [
    (4, pure .runtime),
    (6, do
      let pos ← Gen.nat (.constant 0 779)
      .flipped pos <$> Gen.nat (.constant 0 7)),
    (2, .longer <$> Gen.bool <*> genBytes (.linear 1 8)),
    (2, .shorter <$> Gen.bool <*> Gen.nat (.linear 1 8)),
    (1, pure .initcode),
    (1, .other <$> genBytes (.linear 1 64)),
    (1, Gen.element [.noCode, .funded, .empty, .absent]),
    (2, pure .delegated)]

/-- The account and the code that the oracle installs. -/
def Held.install (d : Deployment) : Held → String × List UInt8
  | .runtime => ("code", d.runtime)
  | .flipped pos bit => ("code", flipBit d.runtime pos bit)
  | .longer front bytes =>
    ("code", if front then bytes ++ d.runtime else d.runtime ++ bytes)
  | .shorter front count =>
    ("code", if front then d.runtime.drop count
      else d.runtime.take (d.runtime.length - count))
  | .initcode => ("code", d.initcode)
  | .other code => ("code", code)
  | .noCode => ("code", [])
  | .funded => ("funded", [])
  | .empty => ("empty", [])
  | .absent => ("absent", [])
  | .delegated => ("delegated", [])

/-- What EXTCODEHASH gives for the account: zero for none and for an empty
one, else the Keccak-256 of its code, which under a delegation is the 23
bytes of the designator. -/
def Held.hash (d : Deployment) (held : Held) : List UInt8 :=
  match held with
  | .empty | .absent => word 0
  | .delegated => keccak ([0xef, 0x01, 0x00] ++ verifierAddress)
  | _ => keccak (held.install d).2

/-- `LeanXmss.isValidVerifier` and `requireValidVerifier` on any account,
compiled by forge behind `oracle/Wrapper.sol` and run in the execution specs.

The first is true for an account whose code is the runtime and for no other:
not for the runtime with a bit changed or a byte added or cut, the creation
bytecode, an account with no code, no account, or an account that delegates
to the verifier, though a call of that one runs the verifier.  The second
returns the address, or reverts with `InvalidVerifierCodehash` of the
address, the hash that EXTCODEHASH gave and the one expected. -/
def codeHashChecked (v : Verifier) (d : Deployment) : Property IO :=
  propertyM do
    let oracle := v.oracle
    let fork ← forAll (Gen.element d.fromPrague)
    let address ← forAllWith hex (genBytesN 20)
    let held ← forAll genHeld
    pure do
      let (account, code) := held.install d
      let valid := account = "code" && code == d.runtime
      let actual := held.hash d
      match held with
      | .runtime => label "the runtime"
      | .flipped .. => label "the runtime with one bit changed"
      | .longer .. => label "the runtime with bytes added"
      | .shorter .. => label "the runtime cut"
      | .initcode => label "the creation bytecode"
      | .other _ => label "other code"
      | .noCode | .funded | .empty | .absent => label "no code or no account"
      | .delegated => label "a delegation to the verifier"
      cover 5 "the address holds the runtime" valid
      let about := [hex address, account, hex code]
      gives "EXTCODEHASH"
        (← oracle.askBytes (["hashof", fork] ++ about)) actual
      let ask (signature : String) : TestT IO (String × List UInt8) := do
        let calldata := selectorOf signature ++ be 12 0 ++ address
        let answer ← oracle.ask (["wrapper", fork, hex calldata] ++ about)
        match answer.splitOn "\t" with
        | [status, output] =>
          match unhex? output with
          | some output => pure (status, output)
          | none => failWith s!"the oracle answered {answer.take 200}"
        | _ => failWith s!"the oracle answered {answer.take 200}"
      let (status, output) ← ask "isValid(address)"
      status === "ok"
      gives "isValidVerifier" output (word (if valid then 1 else 0))
      let (status, output) ← ask "requireValid(address)"
      if valid then
        status === "ok"
        gives "requireValidVerifier" output (be 12 0 ++ address)
      else
        status === "revert"
        gives "the revert data" output
          (selectorOf "InvalidVerifierCodehash(address,bytes32,bytes32)" ++
            be 12 0 ++ address ++ actual ++ d.codehash)

/-- A call of an account that EIP-7702 delegates to the verifier runs the
verifier: the answer, the gas and every KECCAK256 input of a direct call,
through each call kind, and nothing changes.  The library does not take such
an account for the verifier (`codeHashChecked`). -/
def delegationRunsVerifier (v : Verifier) (d : Deployment) : Property IO :=
  propertyM do
    let oracle := v.oracle
    let fork ← forAll (Gen.element d.fromPrague)
    let key ← forAll genKey
    let m ← forAllWith hex genMessage
    let change ← forAll genChange
    let kind ← forAll
      (Gen.element ["call", "staticcall", "delegatecall", "callcode"])
    let limit ← forAll genKindLimit
    pure do
      let (t, _) ← materialize oracle key m change
      let calldata := encodeCanonical v.selector t
      let direct ← callVerifier oracle calldata
      let gas := limit.of direct.gas
      annotate s!"{gas} gas, and the direct call uses {direct.gas}"
      label kind
      let frame ← askFrame oracle ["at", fork, "delegated", kind,
        hex calldata, toString gas, "0"]
      limitedAs direct gas frame
      frame.flag === some (if frame.result.status = "ok" then 1 else 0)
      frame.returned === frame.result.output
      frame.changedNothing
      cover 5 "the frame answers true" (frame.result.output = word 1)

end EvmProperty
