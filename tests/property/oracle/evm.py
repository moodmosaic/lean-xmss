"""The EVM verifier, run by the Python execution specs (EELS)."""

#     selector                       The selector of `verify`.
#     call <calldata>                `<status> <output> <gas> <hash inputs>`.
#     callvalue <calldata> <wei>     The same for a call that carries value.
#     frame <kind> <calldata> <gas> <wei>
#                                    The verifier's frame with <gas>, entered
#                                    directly or through one call kind:
#                                    `<status> <output> <gas> <hash inputs>
#                                    <error> <flag> <returned> <touched>
#                                    <opcodes>`, from frames.py at Prague.
#     bound                          The warm-call bound of evm/test/LeanXmss.t.sol.
#     sign <seed> <first> <last> <e> <m>   `<pk> <sig>`, the oracle's search.
#     signref <seed> <first> <last> <e> <m>  `<pk> <sig>` from xmss.sign.
#     pk <seed> <first> <last>       The public key of keygen_range.
#     signpast <seed> <first> <last> <e> <m>
#                                    `<pk> <sig>` from xmss.py without asserts.
#     signafter <seed> <first> <last> <e> <m> <R> <n>
#                                    The same at the n-th randomizer after R.
#     vectorcount                    How many accepted vectors the Foundry test has.
#     vector <i>                     `<label> <pk> <m> <sig>` of an accepted foundry vector.

import dataclasses
import importlib
import os
import re
import sys
import types

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common  # noqa: E402
import frames  # noqa: E402
import spec  # noqa: E402
from common import keccak256, tohex, unhex  # noqa: E402
from ethereum_types.bytes import Bytes20, Bytes32  # noqa: E402
from ethereum_types.numeric import U64, U256, Uint  # noqa: E402

FORK = "ethereum.forks.prague"
vm = importlib.import_module(FORK + ".vm")
interpreter = importlib.import_module(FORK + ".vm.interpreter")
state_module = importlib.import_module(FORK + ".state")
fork_types = importlib.import_module(FORK + ".fork_types")
exceptions = importlib.import_module(FORK + ".vm.exceptions")
keccak_instruction = importlib.import_module(FORK + ".vm.instructions.keccak")

CODE = bytes.fromhex(open(os.path.join(common.ROOT, "evm", "bytecode", "leanxmss.hex")).read().strip())
SELECTOR = keccak256(b"verify(bytes,bytes,bytes)")[:4]
CALLER = bytes.fromhex("ca" * 20)
TARGET = bytes.fromhex("c0de" * 10)
GAS = 30_000_000


def build(cls, values):
    return cls(**{field.name: values[field.name] for field in dataclasses.fields(cls)})


def environment(state, transient):
    block_env = build(vm.BlockEnvironment, {
        "chain_id": U64(1), "state": state, "block_gas_limit": Uint(GAS),
        "block_hashes": [], "coinbase": Bytes20(bytes(20)), "number": Uint(1000),
        "time": U256(1_700_000_000), "base_fee_per_gas": Uint(7),
        "prev_randao": Bytes32(b"\x11" * 32), "excess_blob_gas": U64(0),
        "parent_beacon_block_root": Bytes32(b"\x22" * 32)})
    tx_env = build(vm.TransactionEnvironment, {
        "origin": Bytes20(CALLER), "gas_price": Uint(10), "gas": Uint(GAS),
        "access_list_addresses": set(), "access_list_storage_keys": set(),
        "transient_storage": transient, "blob_versioned_hashes": (),
        "authorizations": (), "index_in_block": Uint(0), "tx_hash": None})
    return block_env, tx_env


def status_of(evm):
    if evm.error is None:
        return "ok"
    if isinstance(evm.error, exceptions.Revert):
        return "revert"
    return "halt"


def call(data, value=0):
    state = state_module.State()
    if value:
        state_module.set_account(state, Bytes20(CALLER),
                                 fork_types.Account(Uint(0), U256(value), b""))
    state_module.set_account(state, Bytes20(TARGET),
                             fork_types.Account(Uint(1), U256(0), CODE))
    block_env, tx_env = environment(state, state_module.TransientStorage())
    message = build(vm.Message, {
        "block_env": block_env, "tx_env": tx_env, "caller": Bytes20(CALLER),
        "target": Bytes20(TARGET), "current_target": Bytes20(TARGET), "gas": Uint(GAS),
        "value": U256(value), "data": data, "code_address": Bytes20(TARGET), "code": CODE,
        "depth": Uint(0), "should_transfer_value": value > 0, "is_static": value == 0,
        "accessed_addresses": {Bytes20(CALLER), Bytes20(TARGET)},
        "accessed_storage_keys": set(), "disable_precompiles": False, "parent_evm": None})
    inputs = []
    real = keccak_instruction.keccak256

    def logging(preimage):
        inputs.append(bytes(preimage))
        return real(preimage)

    keccak_instruction.keccak256 = logging
    try:
        evm = interpreter.process_message(message)
    finally:
        keccak_instruction.keccak256 = real
    return status_of(evm), bytes(evm.output), GAS - int(evm.gas_left), inputs


def join(inputs):
    return ",".join(data.hex() for data in inputs) or "-"


def model_abi(cd, value=0):
    """The rule of evm/README.md: the canonical call is answered, any other
    reverts."""
    if value or len(cd) != 2596 or cd[:4] != SELECTOR:
        return "revert"
    offsets = [int.from_bytes(cd[4 + 32 * i:4 + 32 * (i + 1)], "big")
               for i in range(3)]
    lens = [int.from_bytes(cd[at:at + 32], "big")
            for at in (0x64, 0xc4, 0x124)]
    padded = any(cd[0xac:0xc4]) or any(cd[0x10c:0x124]) or any(cd[0xa1c:0xa24])
    if offsets != [0x60, 0xc0, 0x120] or lens != [40, 40, 2264] or padded:
        return "revert"
    ok = common.ref_verify(cd[0x84:0xac], cd[0xe4:0x10c], cd[0x144:0xa1c])[0]
    return f"ok\t{str(ok).lower()}"


def foundry_vectors():
    """The vectors that the Foundry test accepts: the arguments of each
    `check`, written in the call or returned by a function that the test
    calls for them."""
    text = open(os.path.join(common.ROOT, "evm", "test", "LeanXmss.t.sol")).read()
    given = 'hex"([0-9a-f]+)"'
    returned = {}
    for match in re.finditer(
            r'function (\w+)\(\) internal pure returns \(bytes memory pk, '
            r'bytes memory message, bytes memory sig\) \{\s*'
            rf'pk = {given};\s*message = {given};\s*sig = {given};', text):
        returned[match.group(1)] = match.groups()[1:]
    out = []
    for match in re.finditer(
            r'(?:= (\w+)\(\);\s*)?check\("([^"]+)",\s*'
            rf'(?:{given},\s*{given},\s*{given}|pk, message, sig)\)', text):
        function, label, *parts = match.groups()
        if parts[0] is None:
            parts = returned[function]
        out.append((label, *map(bytes.fromhex, parts)))
    calls = len(re.findall(r'\bcheck\("', text))
    if len(out) != calls:
        raise ValueError(f"the Foundry test checks {calls} vectors, "
                         f"{len(out)} were read")
    return out


def unchecked():
    """xmss.py as `python3 -O` compiles it: without its `assert`s, which are
    what refuses a seed, a leaf index or a message that it must not take."""
    path = os.path.join(common.ROOT, "evm", "xmss.py")
    module = types.ModuleType("xmss_unchecked")
    exec(compile(open(path).read(), path, "exec", optimize=1), module.__dict__)
    module.keccak256 = common.keccak256
    module.shake256 = common.shake256
    return module


UNCHECKED = unchecked()
PAST = {}


def sign_past(seed, first, last, e, m):
    """The signature of the signer that refuses nothing."""
    tag = (seed, first, last, e, m)
    if tag not in PAST:
        if len(PAST) >= 256:
            PAST.clear()
        pk, sk = UNCHECKED.keygen_range(seed, first, last)
        PAST[tag] = pk, UNCHECKED.sign(sk, e, m)
    return PAST[tag]


SIGNS = {}


def cached_sign(seed, first, last, e, m, skip=0, root_bit=None,
                reference=False, after=None):
    tag = (seed, first, last, e, m, skip, root_bit, reference, after)
    if tag in SIGNS:
        return SIGNS[tag]
    if len(SIGNS) >= 256:
        SIGNS.clear()
    pk, sk = spec.key_of(seed, first, last)
    if reference:
        sig = spec.xmss.sign(sk, e, m)
    elif root_bit is None:
        sig = spec.fast_sign(sk, e, m, skip, after)
    else:
        S, P, prf, root, f, l, levels, surrogate = sk
        other = bytearray(root)
        other[root_bit // 8] ^= 1 << (root_bit % 8)
        other = bytes(other)
        pk = P + other
        sig = spec.fast_sign((S, P, prf, other, f, l, levels, surrogate), e, m)
    out = None if sig is None else (pk, sig)
    SIGNS[tag] = out
    return out


def answer(words):
    match words:
        case ["selector"]:
            return tohex(SELECTOR)
        case ["bound"]:
            return "20200"
        case ["call", data]:
            status, output, gas, inputs = call(unhex(data))
            return "\t".join([status, tohex(output), str(gas), join(inputs)])
        case ["callvalue", data, wei]:
            status, output, gas, inputs = call(unhex(data), int(wei))
            return "\t".join([status, tohex(output), str(gas), join(inputs)])
        case ["frame", *rest]:
            return frames.answer(["at", "prague", "runtime", *rest])
        case ["sign", seed, first, last, e, m]:
            out = cached_sign(unhex(seed), int(first), int(last), int(e), unhex(m))
            return "none" if out is None else tohex(out[0]) + "\t" + tohex(out[1])
        case ["pk", seed, first, last]:
            return tohex(spec.key_of(unhex(seed), int(first), int(last))[0])
        case ["signpast", seed, first, last, e, m]:
            out = sign_past(unhex(seed), int(first), int(last), int(e),
                            unhex(m))
            return "\t".join(map(tohex, out))
        case ["signref", seed, first, last, e, m]:
            out = cached_sign(unhex(seed), int(first), int(last), int(e),
                              unhex(m), reference=True)
            return "none" if out is None else "\t".join(map(tohex, out))
        case ["signafter", seed, first, last, e, m, R, n]:
            out = cached_sign(unhex(seed), int(first), int(last), int(e),
                              unhex(m), int(n) - 1, after=unhex(R))
            return "none" if out is None else "\t".join(map(tohex, out))
        case ["resign", seed, first, last, e, m, skip]:
            out = cached_sign(unhex(seed), int(first), int(last), int(e), unhex(m), int(skip))
            return "none" if out is None else tohex(out[0]) + "\t" + tohex(out[1])
        case ["rootsign", seed, first, last, e, m, bit]:
            out = cached_sign(unhex(seed), int(first), int(last), int(e), unhex(m),
                              0, int(bit))
            return "none" if out is None else tohex(out[0]) + "\t" + tohex(out[1])
        case ["verify", pk, m, sig]:
            pk, m, sig = unhex(pk), unhex(m), unhex(sig)
            a = spec.xmss.verify(pk, m, sig)
            b = common.ref_verify(pk, m, sig)[0]
            return f"{str(a).lower()}\t{str(b).lower()}"
        case ["abi", data]:
            return model_abi(unhex(data))
        case ["abi", data, wei]:
            return model_abi(unhex(data), int(wei))
        case ["vectorcount"]:
            return str(len(foundry_vectors()))
        case ["vector", i]:
            label, pk, m, sig = foundry_vectors()[int(i)]
            return "\t".join([label, tohex(pk), tohex(m), tohex(sig)])
        case ["formalvectorcount"]:
            return str(len(spec.vectors()))
        case ["formalvector", i]:
            kind, label, pk, m, sig = spec.vectors()[int(i)]
            return "\t".join([label, tohex(pk), tohex(m), tohex(sig)])
    out = frames.answer(words)
    return "error unknown command" if out is None else out


if __name__ == "__main__":
    common.serve(answer)
