"""Keccak-f[1600], Keccak-256 and SHAKE256 against references the spec did not write."""

import hashlib
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common  # noqa: E402
from common import PURE_KECCAK256, PURE_SHAKE256, PURE_SPONGE, PURE_KECCAK_F
from common import keccak256, shake256, unhex, tohex  # noqa: E402

RATE = 136


def lane_bytes(state):
    return b"".join(int(lane).to_bytes(8, "little") for lane in state)


def lanes_of(data):
    if len(data) != 200:
        raise ValueError("a state is 200 bytes")
    return [int.from_bytes(data[8 * i:8 * i + 8], "little") for i in range(25)]


def constants():
    rc = []
    r = 1
    for _ in range(24):
        c = 0
        for j in range(7):
            r = ((r << 1) ^ ((r >> 7) * 0x71)) % 256
            if r & 2:
                c ^= 1 << ((1 << j) - 1)
        rc.append(c)
    rho = [0] * 25
    x, y = 1, 0
    for t in range(24):
        rho[x + 5 * y] = ((t + 1) * (t + 2) // 2) % 64
        x, y = y, (2 * x + 3 * y) % 5
    pi = [i // 5 + 5 * ((2 * (i % 5) + 3 * (i // 5)) % 5) for i in range(25)]
    return rc, rho, pi


RC, RHO, PI = constants()


def pad_block(first, data):
    raw = bytearray(data) + bytearray(RATE - len(data))
    raw[len(data)] ^= first
    raw[RATE - 1] ^= 0x80
    return bytes(raw)


def absorb_custom(data, first):
    padded = bytearray(data) + bytearray(len(data) % RATE == 0 and RATE or 0)
    if len(data) % RATE == 0:
        padded = bytearray(data) + bytearray(RATE)
        state = [0] * 25
        for at in range(0, len(data), RATE):
            block = bytearray(data[at:at + RATE])
            for i in range(17):
                state[i] ^= int.from_bytes(block[8 * i:8 * i + 8], "little")
            state = list(PURE_KECCAK_F(state))
        block = pad_block(first, b"")
    else:
        state = [0] * 25
        whole = len(data) // RATE
        for at in range(0, whole * RATE, RATE):
            block = bytearray(data[at:at + RATE])
            for i in range(17):
                state[i] ^= int.from_bytes(block[8 * i:8 * i + 8], "little")
            state = list(PURE_KECCAK_F(state))
        block = pad_block(first, data[whole * RATE:])
    for i in range(17):
        state[i] ^= int.from_bytes(block[8 * i:8 * i + 8], "little")
    state = list(PURE_KECCAK_F(state))
    return lane_bytes(state)


def answer(words):
    match words:
        case ["keccak", data]:
            return tohex(keccak256(unhex(data)))
        case ["shake", data, length]:
            return tohex(shake256(unhex(data), int(length)))
        case ["f", state]:
            return tohex(lane_bytes(PURE_KECCAK_F(lanes_of(unhex(state)))))
        case ["rc", i]:
            return str(RC[int(i)])
        case ["rho", i]:
            return str(RHO[int(i)])
        case ["pi", i]:
            return str(PI[int(i)])
        case ["pad", first, data]:
            return tohex(pad_block(int(first), unhex(data)))
        case ["sponge", first, data, length]:
            # The rate after absorbing the padded message, read to one block.
            b = unhex(data)
            first = int(first)
            state = absorb_custom(b, first)
            return tohex(state[:int(length)])
        case ["pure", "keccak", data]:
            return tohex(PURE_KECCAK256(unhex(data)))
        case ["pure", "shake", data, length]:
            return tohex(PURE_SHAKE256(unhex(data), int(length)))
        case ["pure", "f", state]:
            return tohex(lane_bytes(PURE_KECCAK_F(lanes_of(unhex(state)))))
        case ["pure", "sponge", first, data, length]:
            return tohex(PURE_SPONGE(unhex(data), int(first), int(length)))
    return "error unknown command"


if __name__ == "__main__":
    common.serve(answer)
