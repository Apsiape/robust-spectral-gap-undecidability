#!/usr/bin/env python3
"""Check the source, JSON table and Lean's literal ROM against one another."""
import hashlib
import json
from pathlib import Path
import runpy

DATA = Path(__file__).resolve().parent.parent / "data"
DIGEST = "062ee82cb044834983cbf6c173aecbed2b8730ec8f6a310036b51185f5006b07"

table = json.loads((DATA / "level_one.table.json").read_bytes())
module = runpy.run_path(str(DATA / "level_table.py"))
if module["manifest"]() != table:
    raise SystemExit("Compiled table disagrees with level_one.table.json")

hex_words = (DATA / "words.hex").read_text(encoding="ascii").splitlines()
if hex_words != table["program"]["words_hex"]:
    raise SystemExit("The ROM read by Lean disagrees with the table")

words = [int(word, 16) for word in hex_words]
digest = hashlib.sha256(b"".join(word.to_bytes(32, "little") for word in words)).hexdigest()
if len(words) != 12757 or digest != DIGEST:
    raise SystemExit("Literal ROM instruction count or SHA-256 mismatch")

for word in words:
    op = word & 15
    dest = (word >> 4) & 65535
    if op > 11 or (1 <= op <= 9 and not 2 <= dest < 5826):
        raise SystemExit("Invalid opcode or register destination")

print(f"TABLE PASS: {len(words)} words, SHA-256 {digest}")
