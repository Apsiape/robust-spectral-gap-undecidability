#!/usr/bin/env python3
"""Compare the formal station prefix and unit tables to the paper's pinned JSON."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent.parent
TABLE_SHA256 = "7ba2a735f4c377d8f025d1012218becfec2b1b8ddc0a28304e5ffa2589203cc5"


def require_equal(label, actual, expected):
    if actual != expected:
        if isinstance(actual, list) and isinstance(expected, list):
            for address, (got, want) in enumerate(zip(actual, expected)):
                if got != want:
                    raise SystemExit(f"{label} at {address}: {got!r} differs from {want!r}")
            raise SystemExit(f"{label}: lengths {len(actual)} and {len(expected)} differ")
        raise SystemExit(f"{label}: {actual!r} differs from {expected!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    args = parser.parse_args()
    raw = args.table.read_bytes()
    require_equal("paper table SHA-256", hashlib.sha256(raw).hexdigest(), TABLE_SHA256)
    table = json.loads(raw)
    templates = sorted(key for key in table["unit"] if key.startswith(("MUL:", "DIV:", "FLOOR:")))
    rendered = subprocess.check_output(
        ["lake", "env", "lean", "--run", "scripts/printer_table.lean", *templates],
        cwd=ROOT,
    )
    formal = json.loads(rendered)
    machine = table["register_machine"]
    require_equal("clock", machine["clock"], 251)
    require_equal("seed prime", machine["primes"]["in"], 7)
    source_rom = []
    for op, register, yes, no in machine["code"]:
        operand = machine["primes"][register] if op in ("I", "D") else 0
        source_rom.append([op, operand, yes if op != "H" else 0, no if op == "D" else 0])
    require_equal("ROM", formal["rom"], source_rom)
    for j in range(3):
        name = f"job{j}"
        job = table["graphs"][name]
        require_equal(f"{name} prefix length", len(formal["prefix"]), job["labels"]["clean"])
        require_equal(f"{name} interpreter", formal["prefix"], job["rows"][:job["labels"]["clean"]])
        require_equal(f"{name} complete program", formal["jobs"][j], job["rows"])
        addresses = [job["labels"][f"r{i}"] for i in range(len(source_rom))]
        require_equal(f"{name} ROM labels", formal["entries"], addresses)
    for key in templates:
        require_equal(key, formal["templates"][key], table["unit"][key])
    require_equal("ID template", table["unit"]["ID:0"], [["J", 0, "+", "-"]])
    require_equal("DOWN template", table["unit"]["DOWN:0"], [["a", -1, "+", "-"]])
    require_equal("UP template", table["unit"]["UP:0"], [["a", 1, "+", "-"]])
    require_equal("BDEC template", table["unit"]["BDEC:0"], [["b", -1, "+", "-"]])
    print(f"PASS. {len(source_rom)} ROM rows, all macro rows of the three jobs (including "
          f"cleanup), and all {len(templates) + 4} unit templates match.")


if __name__ == "__main__":
    main()
