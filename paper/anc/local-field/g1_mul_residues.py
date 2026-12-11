"""Overflow restoration of every MUL template at every partial position s = M mod d (full residue system),
and DIV/FLOOR at every residue, read directly from table.run.json unit rows."""
import json
from pathlib import Path

SRC = Path("table.run.json")
T = json.loads(SRC.read_text(encoding="utf-8"))
U = T["unit"]
TOK = {"+": -1, "-": -2, "!": -3}


def rows_of(key):
    return [(ax, s, (p if isinstance(p, int) else TOK[p]), (f if isinstance(f, int) else TOK[f])) for ax, s, p, f in U[key]]


def run(rows, M, a, b):
    i = 0
    peak = max(a, b)
    steps = 0
    while i >= 0:
        ax, s, p, f = rows[i]
        if ax == "a":
            if 0 <= a + s <= M:
                a += s
                i = p
            else:
                i = f
        elif ax == "b":
            if 0 <= b + s <= M:
                b += s
                i = p
            else:
                i = f
        elif ax == "Z":
            i = p if a == 0 else f
        elif ax == "W":
            i = p if b == 0 else f
        else:
            i = p
        peak = max(peak, a, b)
        steps += 1
        if steps > 10 ** 7:
            raise RuntimeError
    return {-1: "+", -2: "-", -3: "!"}[i], a, b, peak


rep = {"MUL_cases": 0, "MUL_bad": 0, "DIV_cases": 0, "DIV_bad": 0, "FLOOR_cases": 0, "FLOOR_bad": 0, "peak_violations": 0,
       "partial_positions_covered": {}}
bad = []
for key in sorted(U):
    op, d = key.split(":")
    d = int(d)
    rows = rows_of(key)
    if op == "MUL":
        covered = set()
        for M in range(max(d, 2), 3 * d + 3):
            for a in sorted({1, 2, 3, max(1, M // max(d, 1)), max(1, M // max(d, 1) + 1), M}):
                if a > M:
                    continue
                got = run(rows, M, a, 0)
                exp = ("+", a * d, 0) if a * d <= M else ("-", a, 0)
                rep["MUL_cases"] += 1
                if got[:3] != exp:
                    rep["MUL_bad"] += 1
                    bad.append((key, M, a, got[:3], exp))
                lim = max(a, a * d if a * d <= M else M)
                if got[3] > lim:
                    rep["peak_violations"] += 1
                if a * d > M:
                    covered.add(M % d if d > 1 else 0)
        rep["partial_positions_covered"][key] = f"{len(covered)}/{d}" if d > 1 else "1/1 (d=1 cannot overflow)"
    elif op in ("DIV", "FLOOR"):
        for M in (3 * d + 2, 5 * d + 1):
            for a in range(1, M + 1):
                got = run(rows, M, a, 0)
                if op == "DIV":
                    exp = ("+", a // d, 0) if a % d == 0 else ("-", a, 0)
                else:
                    exp = ("+", a // d, 0)
                rep[f"{op}_cases"] += 1
                if got[:3] != exp:
                    rep[f"{op}_bad"] += 1
                    bad.append((key, M, a, got[:3], exp))
                if got[3] > max(a, M if False else a):
                    rep["peak_violations"] += 1
rep["first_bad"] = bad[:10]
rep["all_partial_positions_covered"] = all(v.split("/")[0] == v.split("/")[1].split(" ")[0] for v in rep["partial_positions_covered"].values())
rep["verified"] = rep["MUL_bad"] == 0 and rep["DIV_bad"] == 0 and rep["FLOOR_bad"] == 0 and rep["all_partial_positions_covered"]
Path("g1_mul_residues.run.json").write_text(json.dumps(rep, indent=1) + "\n", encoding="utf-8")
print(json.dumps({k: v for k, v in rep.items() if k != "partial_positions_covered"}, indent=1))
