"""The verifier, its constructor and their callers in the execution specs
(EELS), at any fork that the package holds from Paris on."""

#     forks                          The forks from Shanghai on, oldest first,
#                                    and after a tab the fork before them.
#     at <fork> <code> <kind> <calldata> <gas> <wei>
#                                    A frame of <code> with <gas>, entered
#                                    directly or through one call kind, as
#                                    `frame` of evm.py answers.  <code> is
#                                    `runtime`, `delegated` (an account that
#                                    EIP-7702 delegates to the runtime) or
#                                    the bytes after the creation bytecode.
#     create <fork> <how> <suffix> <salt> <gas> <wei> <calldata>
#                                    A creation by <how>: `tx`, `create`,
#                                    `create2`, or the last two after
#                                    `static`.  The creation frame gets
#                                    <gas>.  `<made> <status> <error> <gas>
#                                    <used> <constructor> <address>
#                                    <returned> <code> <hash> <nonce>
#                                    <balance> <touched>`, then a call of
#                                    the created account with <calldata>.
#     hashof <fork> <address> <account> <code>
#                                    EXTCODEHASH of an account: `absent`,
#                                    `empty`, `funded`, `code` or `delegated`.
#     wrapper <fork> <calldata> <address> <account> <code>
#                                    A call of oracle/Wrapper.sol about such
#                                    an account: `<status> <output>`.
#     forward <fork> <kind> <calldata> <before> <warm|cold>
#                                    A forwarder with <before> gas at its
#                                    call, which asks for all gas: `<before>
#                                    <gas of the frame> <status> <output>
#                                    <used> <hash inputs> <error>`.

import dataclasses
import importlib
import json
import os
import pkgutil
import shutil
import subprocess
import tempfile

import common
import ethereum.forks
import ethereum.trace
from common import tohex, unhex
from ethereum_types.bytes import Bytes0, Bytes20, Bytes32
from ethereum_types.numeric import U64, U256, Uint


def read(name):
    path = os.path.join(common.ROOT, "evm", "bytecode", name)
    return bytes.fromhex(open(path).read().strip())


CODE = read("leanxmss.hex")
INITCODE = read("leanxmss_initcode.hex")
CALLER = bytes.fromhex("ca" * 20)
TARGET = bytes.fromhex("c0de" * 10)
PROXY = bytes.fromhex("0c" * 20)
FACTORY = bytes.fromhex("fa" * 20)
WRAPPER = bytes.fromhex("ab" * 20)
OUTER = bytes.fromhex("0e" * 20)
EOA = bytes.fromhex("e0a0" * 10)
GAS = 30_000_000
RICH = 10**30
ALL = 2**256 - 1
KINDS = {"call": 0xf1, "callcode": 0xf2, "delegatecall": 0xf4,
         "staticcall": 0xfa}
CALLS = {"CALL", "CALLCODE", "DELEGATECALL", "STATICCALL"}
# What the verifier and the forwarder hold before a frame: one slot each, in
# storage and in transient storage.
SLOTS = [(TARGET, 2, 0x5678), (PROXY, 1, 0x1234)]
# The designator of EIP-7702: the code of an account that delegates.
DELEGATION = bytes.fromhex("ef0100")
FIRST = "shanghai"


class Fork:
    def __init__(self, name):
        base = "ethereum.forks." + name
        self.name = name
        self.vm = importlib.import_module(base + ".vm")
        self.interpreter = importlib.import_module(base + ".vm.interpreter")
        self.state = importlib.import_module(base + ".state")
        self.types = importlib.import_module(base + ".fork_types")
        self.exceptions = importlib.import_module(base + ".vm.exceptions")
        self.keccak = importlib.import_module(
            base + ".vm.instructions.keccak")
        self.address = importlib.import_module(base + ".utils.address")


def fork_names():
    """The forks from Shanghai on, oldest first, and the one before them."""
    names = [module.name for module in
             pkgutil.iter_modules(ethereum.forks.__path__)]
    names.sort(key=lambda name: importlib.import_module(
        "ethereum.forks." + name).FORK_CRITERIA)
    at = names.index(FIRST)
    return names[at:], names[at - 1]


FORKS = {}


def fork_of(name):
    if name not in FORKS:
        FORKS[name] = Fork(name)
    return FORKS[name]


def build(cls, values):
    return cls(**{field.name: values[field.name]
                  for field in dataclasses.fields(cls)})


@dataclasses.dataclass
class Frame:
    """A frame as it was when its run returned."""
    code: bytes
    target: bytes
    gas: int
    used: int
    status: str
    error: str
    output: bytes
    marks: list


class World:
    """A state of one fork, and what the runs in it record."""

    def __init__(self, fork):
        self.fork = fork_of(fork)
        self.state = self.fork.state.State()
        self.transient = None
        if hasattr(self.fork.state, "TransientStorage"):
            self.transient = self.fork.state.TransientStorage()
        self.account(CALLER, balance=RICH, nonce=0)
        self.inputs, self.frames, self.created = [], [], []
        self.opcodes, self.before = {}, []

    def account(self, address, code=b"", balance=0, nonce=1):
        account = self.fork.types.Account(Uint(nonce), U256(balance), code)
        self.fork.state.set_account(self.state, Bytes20(address), account)

    def slots(self):
        for address, key, word in SLOTS:
            key = Bytes32(key.to_bytes(32, "big"))
            self.fork.state.set_storage(
                self.state, Bytes20(address), key, U256(word))
            if self.transient is not None:
                self.fork.state.set_transient_storage(
                    self.transient, Bytes20(address), key, U256(word + 1))

    def snapshot(self):
        """Every storage slot and transient slot there is, and what the
        verifier owns."""
        def slots(tries):
            return {bytes(address): dict(trie._data)
                    for address, trie in tries.items()}
        account = self.fork.state.get_account(self.state, Bytes20(TARGET))
        transient = None
        if self.transient is not None:
            transient = slots(self.transient._tries)
        return (slots(self.state._storage_tries), transient,
                int(account.balance))

    def message(self, target, code, data, gas, value=0, static=False,
                cold=(), create=False):
        fork = self.fork
        block_env = build(fork.vm.BlockEnvironment, {
            "chain_id": U64(1), "state": self.state,
            "block_gas_limit": Uint(GAS), "block_hashes": [],
            "coinbase": Bytes20(bytes(20)), "number": Uint(1000),
            "time": U256(1_700_000_000), "base_fee_per_gas": Uint(7),
            "prev_randao": Bytes32(b"\x11" * 32), "excess_blob_gas": U64(0),
            "parent_beacon_block_root": Bytes32(b"\x22" * 32)})
        tx_env = build(fork.vm.TransactionEnvironment, {
            "origin": Bytes20(CALLER), "gas_price": Uint(10),
            "gas": Uint(GAS), "access_list_addresses": set(),
            "access_list_storage_keys": set(),
            "transient_storage": self.transient,
            "blob_versioned_hashes": (), "authorizations": (),
            "index_in_block": Uint(0), "tx_hash": None})
        warm = {CALLER, TARGET, PROXY, FACTORY, WRAPPER, OUTER, EOA, target}
        return build(fork.vm.Message, {
            "block_env": block_env, "tx_env": tx_env,
            "caller": Bytes20(CALLER),
            "target": Bytes0() if create else Bytes20(target),
            "current_target": Bytes20(target), "gas": Uint(gas),
            "value": U256(value), "data": data,
            "code_address": None if create else Bytes20(target),
            "code": code, "depth": Uint(0),
            "should_transfer_value": value > 0, "is_static": static,
            "accessed_addresses": {
                Bytes20(address) for address in warm - set(cold)},
            "accessed_storage_keys": set(), "disable_precompiles": False,
            "parent_evm": None})

    def frame_of(self, message, evm):
        fork = self.fork
        if evm.error is None:
            status, error = "ok", "-"
        elif isinstance(evm.error, fork.exceptions.Revert):
            status, error = "revert", "-"
        else:
            status, error = "halt", type(evm.error).__name__
        return Frame(bytes(message.code), bytes(message.current_target),
                     int(message.gas), int(message.gas) - int(evm.gas_left),
                     status, error, bytes(evm.output), marks(evm))

    def run(self, message, create=False):
        """Run a message and keep every frame, every KECCAK256 input, the
        instructions of each code and the gas at each call."""
        fork = self.fork
        real_keccak = fork.keccak.keccak256
        real_message = fork.interpreter.process_message
        real_create = fork.interpreter.process_create_message

        def logging(preimage):
            self.inputs.append(bytes(preimage))
            return real_keccak(preimage)

        def messaging(message):
            evm = real_message(message)
            self.frames.append(self.frame_of(message, evm))
            return evm

        def creating(message):
            evm = real_create(message)
            self.created.append(self.frame_of(message, evm))
            return evm

        def tracing(evm, event, *args, **kwargs):
            if isinstance(event, ethereum.trace.OpStart):
                name = event.op.name
                self.opcodes.setdefault(bytes(evm.code), set()).add(name)
                if name in CALLS:
                    self.before.append(int(evm.gas_left))

        fork.keccak.keccak256 = logging
        fork.interpreter.process_message = messaging
        fork.interpreter.process_create_message = creating
        old_trace = ethereum.trace.set_evm_trace(tracing)
        try:
            if create:
                return fork.interpreter.process_create_message(message)
            return fork.interpreter.process_message(message)
        finally:
            fork.keccak.keccak256 = real_keccak
            fork.interpreter.process_message = real_message
            fork.interpreter.process_create_message = real_create
            ethereum.trace.set_evm_trace(old_trace)


def marks(evm):
    """What a frame leaves in the substate: logs, storage keys read."""
    return [name for name, some in (
        ("logs", evm.logs), ("slots", evm.accessed_storage_keys)) if some]


def join(inputs):
    return ",".join(data.hex() for data in inputs) or "-"


def push(number):
    return b"\x7f" + number.to_bytes(32, "big")


def forwarder(kind, callee, gas, value):
    """Code that passes its call data to `callee` by one call kind, asking
    `gas` for it, and returns the flag of the call and then what the call
    returned.  It has no PUSH0, so it runs before Shanghai too."""
    # CALLDATACOPY(0, 0, size), then the arguments of the call from the last.
    code = bytes.fromhex("3660006000376000600036" "6000")
    if kind in ("call", "callcode"):
        code += push(value)
    code += b"\x73" + callee + push(gas) + bytes([KINDS[kind]])
    # MSTORE(0, flag), RETURNDATACOPY(32, 0, size), RETURN(0, 32 + size).
    return code + bytes.fromhex("600052" "3d600060203e" "3d6020016000f3")


def factory(how, salt, value):
    """Code that creates from its call data by CREATE or CREATE2, sending
    `value`, and returns the word that the creation left."""
    code = bytes.fromhex("366000600037")
    if how == "create2":
        code += push(salt)
    code += bytes.fromhex("36" "6000") + push(value)
    code += b"\xf5" if how == "create2" else b"\xf0"
    return code + bytes.fromhex("600052" "60206000f3")


def frame(fork, subject, kind, data, gas, value):
    """A frame of the code at the verifier's address with `gas`: the message
    itself when `kind` is `direct`, else the call of that kind that a
    forwarder makes.  A value goes with the message, and from the forwarder
    by CALL and CALLCODE; DELEGATECALL shows the frame the value of the
    message."""
    world = World(fork)
    callee, code = TARGET, CODE
    if subject == "delegated":
        if kind == "direct":
            return "error a delegation is followed by a call"
        callee = EOA
        world.account(EOA, DELEGATION + TARGET, balance=RICH, nonce=0)
    elif subject != "runtime":
        code = INITCODE + unhex(subject)
    world.account(TARGET, code)
    entry, entry_code, entry_gas, entry_value = callee, code, gas, value
    forward = b""
    if kind != "direct":
        forward = forwarder(kind, callee, gas, value)
        entry, entry_code, entry_gas = PROXY, forward, GAS
        entry_value = value if kind == "delegatecall" else 0
    world.account(PROXY, forward, balance=RICH)
    world.slots()
    before = world.snapshot()
    outer = world.run(world.message(
        entry, entry_code, data, entry_gas, entry_value))
    inner = [frame for frame in world.frames if frame.code == code]
    if len(inner) != 1:
        return f"error the code ran in {len(inner)} frames"
    inner = inner[0]
    touched = [name for name, was, now in zip(
        ("storage", "transient", "balance"), before, world.snapshot())
        if was != now]
    touched += sorted(set(marks(outer) + inner.marks))
    flag, returned = "-", "-"
    if kind != "direct":
        if outer.error is not None or len(outer.output) < 32:
            return "error the forwarder failed"
        flag = str(int.from_bytes(outer.output[:32], "big"))
        returned = tohex(bytes(outer.output[32:]))
    return "\t".join([
        inner.status, tohex(inner.output), str(inner.used),
        join(world.inputs), inner.error, flag, returned,
        ",".join(touched) or "-",
        ",".join(sorted(world.opcodes.get(code, ()))) or "-"])


def creation(fork, how, init, salt, gas, value):
    """One creation in a new state, with `gas` for the transaction's
    creation or for the caller of the factory."""
    world = World(fork)
    static = how.startswith("static")
    how = how.removeprefix("static")
    if how == "tx":
        address = bytes(world.fork.address.compute_contract_address(
            Bytes20(CALLER), Uint(0)))
        outer = world.run(world.message(
            address, init, b"", gas, value, create=True), create=True)
        return world, outer, None
    code = factory(how, salt, value)
    world.account(FACTORY, code, balance=RICH)
    entry, entry_code = FACTORY, code
    if static:
        entry_code = forwarder("staticcall", FACTORY, ALL, 0)
        entry = OUTER
        world.account(OUTER, entry_code)
    outer = world.run(world.message(entry, entry_code, init, gas))
    returned = bytes(outer.output[-32:]) if outer.error is None else None
    return world, outer, returned


def create(fork, how, suffix, salt, gas, value, data):
    """A creation whose frame gets `gas`, and then a call of what it made."""
    init = INITCODE + suffix

    def given(outer_gas):
        world = creation(fork, how, init, salt, outer_gas, value)[0]
        return world.created[-1].gas if world.created else -1

    outer_gas = gas
    if how in ("create", "create2") and gas < GAS // 2:
        # The gas of the creation frame grows with the gas of the factory,
        # by one or by none: find the least that gives the frame `gas`.
        low, high = 0, GAS
        while low < high:
            middle = (low + high) // 2
            if given(middle) < gas:
                low = middle + 1
            else:
                high = middle
        outer_gas = low
    world, outer, returned = creation(fork, how, init, salt, outer_gas, value)
    if not world.created:
        factory_frame = [frame for frame in world.frames
                         if frame.target == FACTORY]
        error = factory_frame[-1].error if factory_frame else "-"
        return "\t".join(["none", "-", error] + ["-"] * 4
                         + [tohex(returned or b"")] + ["-"] * 9)
    made = world.created[-1]
    constructor = [frame for frame in world.frames if frame.code == init]
    account = world.fork.state.get_account(world.state, Bytes20(made.target))
    touched = []
    if world.state._storage_tries:
        touched.append("storage")
    touched += sorted(set(marks(outer) + made.marks))
    words = [
        "made", made.status, made.error, str(made.gas), str(made.used),
        str(constructor[0].used), made.target.hex(),
        tohex(returned or b""), tohex(bytes(account.code)),
        hash_of(world, made.target), str(int(account.nonce)),
        str(int(account.balance)), ",".join(touched) or "-"]
    if data and account.code:
        world.inputs, world.frames = [], []
        world.run(world.message(made.target, bytes(account.code), data, GAS,
                                static=True))
        called = world.frames[-1]
        words += [called.status, tohex(called.output), str(called.used),
                  join(world.inputs)]
    else:
        words += ["-"] * 4
    return "\t".join(words)


def hash_of(world, address):
    """EXTCODEHASH of an address, from a frame that runs it and returns the
    word."""
    code = b"\x73" + address + bytes.fromhex("3f" "600052" "60206000f3")
    world.account(OUTER, code)
    evm = world.run(world.message(OUTER, code, b"", GAS, static=True))
    return tohex(bytes(evm.output))


def install(world, address, account, code):
    """The account under test: none, one of no code, or one of some code."""
    if account == "empty":
        world.account(address, nonce=0)
    elif account == "funded":
        world.account(address, balance=1, nonce=0)
    elif account == "code":
        world.account(address, code)
    elif account == "delegated":
        world.account(TARGET, CODE)
        world.account(address, DELEGATION + TARGET, nonce=0)
    elif account != "absent":
        raise ValueError("unknown account " + account)


WRAPPER_CODE = None


def wrapper_code():
    """The deployed code of oracle/Wrapper.sol, which puts the two checks of
    evm/src/LeanXmss.sol behind external functions: built by forge, with the
    sources of evm/src and the settings of evm/foundry.toml."""
    global WRAPPER_CODE
    if WRAPPER_CODE is None:
        forge = shutil.which("forge") or os.path.expanduser(
            "~/.foundry/bin/forge")
        evm = os.path.join(common.ROOT, "evm")
        project = tempfile.mkdtemp(prefix="leanxmss-wrapper-")
        try:
            shutil.copytree(os.path.join(evm, "src"),
                            os.path.join(project, "src"))
            shutil.copy(os.path.join(common.HERE, "Wrapper.sol"),
                        os.path.join(project, "src"))
            shutil.copy(os.path.join(evm, "foundry.toml"), project)
            subprocess.run([forge, "build", "--root", project], check=True,
                           capture_output=True)
            artifact = json.load(open(os.path.join(
                project, "out", "Wrapper.sol", "Wrapper.json")))
        finally:
            shutil.rmtree(project, ignore_errors=True)
        WRAPPER_CODE = bytes.fromhex(
            artifact["deployedBytecode"]["object"].removeprefix("0x"))
    return WRAPPER_CODE


def wrapper(fork, data, address, account, code):
    world = World(fork)
    install(world, address, account, code)
    world.account(WRAPPER, wrapper_code())
    evm = world.run(world.message(WRAPPER, wrapper_code(), data, GAS,
                                  static=True))
    called = world.frames[-1]
    return "\t".join([called.status, tohex(bytes(evm.output))])


def forward(fork, kind, data, before, access):
    """A forwarder that has `before` gas left at its call of the verifier
    and asks for all gas, with the verifier's address warm or cold."""
    cold = () if access == "warm" else (TARGET,)
    code = forwarder(kind, TARGET, ALL, 0)

    def run(gas):
        world = World(fork)
        world.account(TARGET, CODE)
        world.account(PROXY, code)
        world.run(world.message(PROXY, code, data, gas, cold=cold))
        return world

    # What the forwarder spends before its call does not depend on its gas.
    spent = GAS - run(GAS).before[0]
    world = run(before + spent)
    inner = [frame for frame in world.frames if frame.code == CODE]
    if len(inner) != 1 or len(world.before) != 1:
        return f"error the verifier ran in {len(inner)} frames"
    inner = inner[0]
    return "\t".join([
        str(world.before[0]), str(inner.gas), inner.status,
        tohex(inner.output), str(inner.used), join(world.inputs),
        inner.error])


def answer(words):
    """The answer to a command of this module, or None for another."""
    match words:
        case ["forks"]:
            names, before = fork_names()
            return ",".join(names) + "\t" + before
        case ["at", fork, subject, kind, data, gas, wei]:
            if kind != "direct" and kind not in KINDS:
                return "error unknown call kind"
            if kind == "staticcall" and int(wei):
                return "error a static call carries no value"
            return frame(fork, subject, kind, unhex(data), int(gas),
                         int(wei))
        case ["create", fork, how, suffix, salt, gas, wei, data]:
            return create(fork, how, unhex(suffix), int(salt), int(gas),
                          int(wei), unhex(data))
        case ["hashof", fork, address, account, code]:
            world = World(fork)
            install(world, unhex(address), account, unhex(code))
            return hash_of(world, unhex(address))
        case ["wrapper", fork, data, address, account, code]:
            return wrapper(fork, unhex(data), unhex(address), account,
                           unhex(code))
        case ["forward", fork, kind, data, before, access]:
            if kind not in KINDS or access not in ("warm", "cold"):
                return "error unknown call kind or access"
            return forward(fork, kind, unhex(data), int(before), access)
    return None
