"""Register tests: the register ROM and the macro graphs at the arithmetic level.

A. ROM lowering: every source instruction (register program semantics) against its lowered unary block in `code`
   (I increments, D decrements-or-branches, J jumps, H halts), on random register states; only the clone helper $H must return to zero.
B. Job expansion: each job graph parsed against `code`: I r -> MUL p_r, MUL 251; D r -> DIV p_r, then MUL 251 on
   both branches; J -> MUL 251; H -> cleanup.  Every MUL failure must go to N.  The clock exceeds every prime.
C. Job tails: big-integer macro-level simulation from the H exit with T, ell satisfying Section 30.4 congruences and
   random garbage exponents on every other register prime and the clock; the Y output must be (2^T - j) 2^ell and
   no value along the tail may exceed the entry value (the preflight bound).
D. count graph: macro-level simulation vs the parity formula of Section 30.3 for random huge M and u.
E. move graphs: macro-level simulation vs (22b+1+j) 7^l saturated.
F. bin graph: first phase (to the scan header, row 68) vs closed form; scan rank: from every node of the scan SCC
   and many entry values, successive visits to row 68 carry strictly increasing values after the first.
Template semantics used here were verified exhaustively in g1_check.py.
"""
import json
import random
from pathlib import Path

SRC = Path("table.run.json")
T = json.loads(SRC.read_text(encoding="utf-8"))
RM = T["register_machine"]
G = T["graphs"]
random.seed(12345)
REPORT = {"problems": []}


def problem(m):
    REPORT["problems"].append(m)
    print("PROBLEM:", m, flush=True)


# ---------------------------------------------------------------- A. ROM lowering
src = RM["source"]
code = RM["code"]
entry = RM["entry"]
labels = RM["labels"]
primes = RM["primes"]
regs = sorted(primes)
temps = [r for r in regs if r.startswith("$")]
entry_set = set(entry)
assert len(entry) == len(src)


def lit_or_reg(st, x):
    return st[x]


def src_step(st, s):
    ins = src[s]
    op = ins[0]
    st = dict(st)
    if op == "SET":
        st[ins[1]] = int(ins[2])
        return st, s + 1
    if op == "COPY":
        st[ins[1]] = st[ins[2]]
        return st, s + 1
    if op in ("ADD", "SUB", "MUL", "DIV", "MOD", "POW"):
        x, y = st[ins[2]], st[ins[3]]
        if op == "ADD":
            v = x + y
        elif op == "SUB":
            v = max(0, x - y)
        elif op == "MUL":
            v = x * y
        elif op == "DIV":
            v = x // y
        elif op == "MOD":
            v = x % y
        else:
            v = x ** y
        st[ins[1]] = v
        return st, s + 1
    if op == "JZ":
        return st, (labels[ins[2]] if st[ins[1]] == 0 else s + 1)
    if op == "JMP":
        return st, labels[ins[1]]
    if op == "HALT":
        return st, None
    raise ValueError(op)


def code_run(st, pc0, cap=5_000_000):
    st = dict(st)
    pc = pc0
    steps = 0
    while True:
        ins = code[pc]
        if ins[0] == "H":
            return st, ("H", pc)
        if ins[0] == "I":
            st[ins[1]] += 1
            pc = ins[2]
        elif ins[0] == "D":
            if st[ins[1]] > 0:
                st[ins[1]] -= 1
                pc = ins[2]
            else:
                pc = ins[3]
        elif ins[0] == "J":
            pc = ins[2]
        else:
            raise ValueError(ins)
        steps += 1
        if pc in entry_set and pc != pc0:
            return st, ("E", pc)
        if steps > cap:
            raise RuntimeError("cap")


inv_entry = {e: k for k, e in enumerate(entry)}
romA = {"source_instructions": len(src), "code_instructions": len(code), "cases": 0, "mismatches": 0,
        "cases_with_nonzero_temporaries_at_entry": 0, "temporaries_left_nonzero": {}}
for s, ins in enumerate(src):
    if ins[0] == "HALT":
        if code[entry[s]][0] != "H":
            problem(f"HALT at source {s} not lowered to H")
        continue
    for trial in range(16):
        st = {r: 0 for r in regs}
        for r in regs:
            if not r.startswith("$"):
                st[r] = random.randint(0, 5) if trial % 3 else random.choice([0, 1])
            elif trial >= 8 and r != "$H":
                st[r] = random.randint(0, 4)  # leftover temporaries other than the clone helper $H
        if trial >= 8:
            romA["cases_with_nonzero_temporaries_at_entry"] += 1
        if ins[0] in ("DIV", "MOD"):
            if st[ins[3]] == 0:
                st[ins[3]] = random.randint(1, 4)
        if ins[0] == "POW":
            st[ins[2]] = random.randint(0, 4)
            st[ins[3]] = random.randint(0, 4)
        # aliasing cases are part of the program text; keep as is
        exp_st, exp_next = src_step(st, s)
        got_st, where = code_run(st, entry[s])
        romA["cases"] += 1
        exp_pc = entry[exp_next] if exp_next is not None and exp_next < len(entry) else None
        named = [r for r in regs if not r.startswith("$")]
        ok = all(got_st[r] == exp_st[r] for r in named) and got_st["$H"] == 0
        ok = ok and where == ("E", exp_pc)
        for r in temps:
            if got_st[r] != 0:
                romA["temporaries_left_nonzero"][r] = romA["temporaries_left_nonzero"].get(r, 0) + 1
        if not ok:
            romA["mismatches"] += 1
            if romA["mismatches"] <= 5:
                problem(f"ROM source {s} {ins}: expected next {exp_next}, got {where}; diff "
                        f"{[(r, st[r], exp_st[r], got_st[r]) for r in regs if got_st[r] != exp_st[r]][:6]}")
REPORT["A_rom_lowering"] = romA
print("A", romA, flush=True)

# ---------------------------------------------------------------- B. job expansion vs code
CLOCK = RM["clock"]
if not all(p < CLOCK for p in primes.values()):
    problem("clock not larger than every register prime")
if len(set(primes.values())) != len(primes):
    problem("register primes not injective")
if primes.get("in") != 7 or primes.get("T") != 2 or primes.get("ell") != 19:
    problem("input/output/aux primes not 7/2/19")
expB = {}
for j in range(3):
    rows = G[f"job{j}"]["rows"]
    start = {}
    m = 0
    for c, ins in enumerate(code):
        start[c] = m
        if ins[0] == "I":
            m += 2
        elif ins[0] == "D":
            m += 3
        elif ins[0] == "J":
            m += 1
        elif ins[0] == "H":
            m += 1
    interp_end = m
    lab = G[f"job{j}"]["labels"]
    clean = lab["clean"]

    def blk(c):
        return start[c]

    bad = 0
    for c, ins in enumerate(code):
        b0 = start[c]
        if ins[0] == "H":
            if list(rows[b0]) != ["ID", 0, clean, "N"]:
                bad += 1
                problem(f"job{j} H at code {c}: row {rows[b0]} is not ID -> clean")
            continue
        if ins[0] == "I":
            p = primes[ins[1]]
            want = [["MUL", p, b0 + 1, "N"], ["MUL", CLOCK, blk(ins[2]), "N"]]
            got = rows[b0:b0 + 2]
        elif ins[0] == "D":
            p = primes[ins[1]]
            want = [["DIV", p, b0 + 1, b0 + 2], ["MUL", CLOCK, blk(ins[2]), "N"], ["MUL", CLOCK, blk(ins[3]), "N"]]
            got = rows[b0:b0 + 3]
        elif ins[0] == "J":
            want = [["MUL", CLOCK, blk(ins[2]), "N"]]
            got = rows[b0:b0 + 1]
        else:
            continue
        if [list(x) for x in got] != want:
            bad += 1
            if bad <= 3:
                problem(f"job{j} code {c} {ins}: rows {got} != {want}")
    expB[f"job{j}"] = {"interpreter_macros": interp_end, "cleanup_start": clean, "total_macros": len(rows), "mismatched_instructions": bad}
    # all MUL failure branches inside the interpreter go to N
    for i in range(interp_end):
        if rows[i][0] == "MUL" and rows[i][3] != "N":
            problem(f"job{j} interpreter MUL row {i} failure not N")
REPORT["B_job_expansion"] = expB
print("B", expB, flush=True)


# ---------------------------------------------------------------- macro-level semantic simulator
def sem_run(rows, a, M, start=0, cap=10_000_000, visit=None):
    """Simulate macro rows at the arithmetic level from row `start` with value a and b=0.
    Returns (stop drain, column, peak, steps). M=None means no capacity bound."""
    i = start
    peak = a
    steps = 0
    while isinstance(i, int):
        if visit is not None:
            visit(i, a)
        op, d, y, n = rows[i]
        tok = None
        if op == "MUL":
            if a == 0:
                tok = "!"
            elif M is None or a * d <= M:
                a, tok = a * d, "+"
            else:
                tok = "-"
        elif op == "DIV":
            if a == 0:
                tok = "!"
            elif a % d == 0:
                a, tok = a // d, "+"
            else:
                tok = "-"
        elif op == "FLOOR":
            if a == 0:
                tok = "!"
            else:
                a, tok = a // d, "+"
        elif op == "ID":
            tok = "+"
        elif op == "UP":
            if M is None or a < M:
                a, tok = a + 1, "+"
            else:
                tok = "-"
        elif op == "DOWN":
            if a > 0:
                a, tok = a - 1, "+"
            else:
                tok = "-"
        else:
            raise ValueError(op)
        peak = max(peak, a)
        i = y if tok == "+" else (n if tok == "-" else "N")
        steps += 1
        if steps > cap:
            raise RuntimeError("cap")
    return i, a, peak, steps


# ---------------------------------------------------------------- C. job tails
def solve_T(ell, lower):
    m5, r5 = 4 * 5 ** ell, 4 * 5 ** (ell - 1)
    m7, r7 = 3 * 7 ** ell, 1 + 3 * 7 ** (ell - 1)
    t = r5
    while t <= lower or t % m7 != r7 % m7:
        t += m5
    return t


def vp(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


tailC = {"cases": 0, "mismatches": 0, "peak_exceeds_entry": 0}
for ell in range(1, 4):
    Tv = solve_T(ell, 4)
    assert vp(2 ** Tv - 1, 5) == ell and (2 ** Tv - 1) % 7 != 0
    assert vp(2 ** Tv - 2, 7) == ell and (2 ** Tv - 2) % 5 != 0
    for trial in range(4):
        val = 2 ** Tv * 19 ** ell
        for r, p in primes.items():
            if r in ("T", "ell"):
                continue
            val *= p ** random.randint(0, 3)
        val *= CLOCK ** random.randint(0, 6)
        for j in range(3):
            rows = G[f"job{j}"]["rows"]
            clean = G[f"job{j}"]["labels"]["clean"]
            stop, col, peak, steps = sem_run(rows, val, None, start=clean)
            want = (2 ** Tv - j) * 2 ** ell
            tailC["cases"] += 1
            if stop != "Y" or col != want:
                tailC["mismatches"] += 1
                problem(f"job{j} tail ell={ell} T={Tv}: got {stop} at {col}, want Y at {want}")
            if peak > val:
                tailC["peak_exceeds_entry"] += 1
                problem(f"job{j} tail peak {peak} exceeds entry {val}")
            # with capacity exactly the entry value the tail must still succeed (preflight bound)
            stop2, col2, _, _ = sem_run(rows, val, val, start=clean)
            if stop2 != "Y" or col2 != want:
                problem(f"job{j} tail fails at capacity = entry value")
REPORT["C_job_tails"] = tailC
print("C", tailC, flush=True)


# ---------------------------------------------------------------- D. count
def count_parity(u, M):
    r = 1 + 22 * u
    if r > M:
        return None
    n = 0
    i = 1
    while r * 11 ** (16 * i) <= M:
        n += 1
        i += 1
    return n % 2


cntD = {"cases": 0, "mismatches": 0}
rows = G["count"]["rows"]
for trial in range(400):
    M = random.randint(10 ** 18, 10 ** 60)
    u = random.choice([random.randint(1, 50), random.randint(1, M // 23), (M // 11 ** 16 - 1) // 22 + random.randint(-3, 3)])
    if u < 1:
        u = 1
    stop, col, peak, steps = sem_run(rows, u, M)
    par = count_parity(u, M)
    cntD["cases"] += 1
    want = ("Y" if par == 1 else "N") if par is not None else "N"
    if stop != want or (want == "Y" and col != u) or peak > M:
        cntD["mismatches"] += 1
        problem(f"count u={u} M={M}: got {stop} at {col}, parity {par}")
REPORT["D_count"] = cntD
print("D", cntD, flush=True)

# ---------------------------------------------------------------- E. move j
movE = {"cases": 0, "mismatches": 0}
for j in range(3):
    rows = G[f"move{j}"]["rows"]
    for trial in range(200):
        M = random.randint(10 ** 10, 10 ** 50)
        b = random.randint(1, M // 30)
        stop, col, peak, steps = sem_run(rows, b, M)
        x = 22 * b + 1 + j
        if 22 * b > M or x > M:
            want = ("N", None)
        else:
            while x * 7 <= M:
                x *= 7
            want = ("Y", x)
        movE["cases"] += 1
        if (stop, col if stop == "Y" else None) != want:
            movE["mismatches"] += 1
            problem(f"move{j} b={b} M={M}: got {stop} {col}, want {want}")
REPORT["E_move"] = movE
print("E", movE, flush=True)

# ---------------------------------------------------------------- F. bin
rows = G["bin"]["rows"]
binF = {"phase1_cases": 0, "phase1_mismatches": 0, "scan_rank_cases": 0, "scan_rank_violations": 0, "scan_outputs_checked": 0,
        "scan_output_mismatches": 0}
for trial in range(300):
    M = random.randint(10 ** 40, 10 ** 120)
    i_ = random.randint(1, 5)
    if (1 + 22) * 11 ** (16 * i_) > M:
        continue
    r_i = 1 + 22 * ((M // 11 ** (16 * i_) - 1) // 22)
    u = (r_i - 1) // 22
    if u < 1:
        continue
    seen = []
    try:
        sem_run(rows, u, M, visit=lambda node, a: seen.append(a) if node == 68 else None, cap=5000)
    except RuntimeError:
        pass
    # closed form of the scan start: u' = r_i * 11^(15 i), header = floor((u'-1)/22)
    up = r_i * 11 ** (15 * i_)
    want = (up - 1) // 22
    binF["phase1_cases"] += 1
    if not seen or seen[0] != want:
        binF["phase1_mismatches"] += 1
        problem(f"bin phase1 M={M} i={i_}: header {seen[:1]} want {want}")
# scan rank from stray entries at every node of the scan SCC
scc_nodes = list(range(68, 100))
for trial in range(600):
    M = random.randint(10 ** 6, 10 ** 30)
    node = random.choice(scc_nodes)
    a = random.randint(1, M)
    heads = []
    try:
        stop, col, peak, steps = sem_run(rows, a, M, start=node, visit=lambda nd, val: heads.append(val) if nd == 68 else None,
                                         cap=20000)
    except RuntimeError:
        stop = "cap"
    binF["scan_rank_cases"] += 1
    if any(heads[k + 1] != heads[k] + 1 for k in range(len(heads) - 1)):
        binF["scan_rank_violations"] += 1
        problem(f"bin scan rank violated from node {node}: heads {heads[:6]}")
# scan output: from a header value just below a parity change, the output is the first change position
for trial in range(300):
    M = random.randint(10 ** 30, 10 ** 80)
    i_ = random.randint(1, 3)
    b_i = (M // 11 ** i_ - 1) // 22
    u0 = b_i - random.randint(0, 5)
    if u0 < 1:
        continue
    # expected: first w >= u0 where the stride-one count parity of 22w+1 differs from that of 22(w+1)+1
    def par(w):
        x = 22 * w + 1
        s = 0
        while x * 11 <= M:
            x *= 11
            s += 1
        return s % 2
    w = u0
    steps_ok = True
    while par(w) == par(w + 1):
        w += 1
        if w > u0 + 50:
            steps_ok = False
            break
    if not steps_ok:
        continue
    stop, col, peak, steps = sem_run(rows, u0, M, start=68, cap=100000)
    binF["scan_outputs_checked"] += 1
    if stop != "Y" or col != w:
        binF["scan_output_mismatches"] += 1
        problem(f"bin scan M={M} from {u0}: got {stop} {col}, want Y {w}")
REPORT["F_bin"] = binF
print("F", binF, flush=True)
REPORT["verified"] = not REPORT["problems"]
Path("g1_pipeline.run.json").write_text(json.dumps(REPORT, indent=1) + "\n", encoding="utf-8")
print("verified", REPORT["verified"], flush=True)
