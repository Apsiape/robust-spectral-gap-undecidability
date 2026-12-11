#!/usr/bin/env python3
"""Independent diagnostic for the out-of-packed-domain word overflow."""

from pathlib import Path
import runpy


base = Path(__file__).resolve().parent.parent / "data"
literal = tuple(int(line, 16) for line in (base / "words.hex").read_text().splitlines())
code = [
    (word % 16, (word >> 4) % 65536, (word >> 20) % 65536,
     (word >> 36) % 65536, word >> 52)
    for word in literal
]
source = runpy.run_path(
    str(base / "level_rule.py"),
    init_globals={"rom": lambda address: literal[address] if 0 <= address < len(literal) else 0},
)
W = 256 * source["width"](1)
N = 1 << W
label = N >> 4


def word_vm():
    registers = [0] * 65536
    registers[3:7] = [1, 1, 0, label]
    pc = 0
    for count in range(12_000_000):
        op, dest, left, right, imm = code[pc] if pc < len(code) else (0, 0, 0, 0, 0)
        a, b = registers[left], registers[right]
        if op == 0:
            return registers[2], count
        if op == 10:
            if a == 0:
                pc = imm
                continue
            # Recognize the exact four-instruction shift loop.
            tail = code[pc + 1:pc + 4]
            if len(tail) == 3:
                shift, sub, back = tail
                if (imm == pc + 4 and shift[0] in (6, 7) and shift[1] == shift[2]
                    and shift[1] != left and sub[:3] == (5, left, left)
                    and registers[sub[3]] == 1 and back == (10, 0, 1, 0, pc)):
                    dest = shift[1]
                    if shift[0] == 7:
                        registers[dest] >>= a
                    elif a >= W:
                        registers[dest] = 0
                    else:
                        registers[dest] = (registers[dest] << a) % N
                    registers[left] = 0
                    pc = imm
                    continue
        elif op == 11:
            pc = a % 65536
            continue
        elif op == 1:
            registers[dest] = imm % N
        elif op == 2:
            registers[dest] = a ^ b
        elif op == 3:
            registers[dest] = a & b
        elif op == 4:
            registers[dest] = (a + b) % N
        elif op == 5:
            registers[dest] = (a - b) % N
        elif op == 6:
            registers[dest] = (2 * a) % N
        elif op == 7:
            registers[dest] = a >> 1
        elif op == 8:
            registers[dest] = a >> (W - 1)
        elif op == 9:
            registers[dest] = literal[a % 65536] if a % 65536 < len(literal) else 0
        else:
            raise AssertionError((pc, op))
        pc = (pc + 1) % 65536
    raise AssertionError("diagnostic cutoff")


expected = source["program"](1, 1, 0, label)
actual, dispatches = word_vm()
assert expected == N and actual == 0
print(f"label=2^{W-4}, Python=2^{W}, word ROM=0 ({dispatches} dispatches)")

