"""Independent role-graph checker for the emitted table (table.run.json), using the role graph and bank rules.

The test reads only the factored table.

Parts
 1. Parse: unit templates, macro graphs, role counts (vs published table), site inventory and qubit total.
 2. Template termination for ALL M: per strongly connected component of the row graph, find a linear potential
    phi = alpha*a + beta*b with Delta phi <= 0 on every internal edge (success and blocked) and the Delta phi = 0
    subgraph acyclic.  Since phi is bounded on [0,M]^2, every walk leaves every SCC.  Blocked edges have zero
    displacement, tests have zero displacement.
 3. Template exhaustive termination for small M: every row, every (a,b) in [0,M]^2 (stray entries included).
 4. Template arithmetic semantics on normal and abnormal entries for many M (all a in [0,M], b in {0,1,2}).
 5. Macro-level termination for ALL M under the verified template semantics: per SCC of the macro graph a
    certificate (log a strictly monotone on every cycle, a p-adic valuation strictly monotone on every cycle,
    b strictly decreasing, or additive a); SCCs needing a hand argument are listed.
 6. Full exhaustive termination for small M of every graph (roles x [0,M]^2 including stray roles and drains),
    composed from template exit maps and macro transitions.
 7. Bank list: tiers form a DAG, read multiplicities per tier, comparison banks have no free outputs.
"""
import json
import math
import sys
from collections import defaultdict
from pathlib import Path

import numpy as np

SRC = Path("table.run.json")
T = json.loads(SRC.read_text(encoding="utf-8"))
U = T["unit"]
G = T["graphs"]
REPORT = {"problems": []}


def problem(msg):
    REPORT["problems"].append(msg)
    print("PROBLEM:", msg, flush=True)


# ---------------------------------------------------------------- part 1: parse and counts
TOK = {"+": -1, "-": -2, "!": -3}


def parse_template(rows):
    out = []
    for r in rows:
        axis, s, p, f = r
        if axis not in ("a", "b", "Z", "W", "J"):
            problem(f"bad axis {axis}")
        if axis in ("a", "b") and s not in (-1, 1):
            problem(f"bad displacement {r}")
        if axis in ("Z", "W", "J") and s != 0:
            problem(f"test with displacement {r}")
        pp = p if isinstance(p, int) else TOK[p]
        ff = f if isinstance(f, int) else TOK[f]
        for x in (pp, ff):
            if isinstance(x, int) and x >= len(rows):
                problem(f"target out of range {r}")
        out.append((axis, s, pp, ff))
    return out


TEMPL = {k: parse_template(v) for k, v in U.items()}
used_keys = set()
role_counts = {}
FINAL_ROLES = {"count": 1543, "bin": 3629, "direct": 3, "take_y": 3, "plus0": 3, "minus0": 3, "plus1": 4, "minus1": 4,
               "plus2": 5, "minus2": 5, "move0": 102, "move1": 103, "move2": 104, "job0": 3878839, "job1": 3878945,
               "job2": 3878952}
FINAL_MACROS = {"count": 40, "bin": 101, "direct": 1, "take_y": 1, "plus0": 1, "minus0": 1, "plus1": 2, "minus1": 2,
                "plus2": 3, "minus2": 3, "move0": 3, "move1": 4, "move2": 5, "job0": 6630, "job1": 6634, "job2": 6635}
for g, gd in G.items():
    rows = gd["rows"]
    n = 0
    for (op, d, y, nn) in rows:
        key = f"{op}:{d}"
        if key not in TEMPL:
            problem(f"{g}: missing template {key}")
            continue
        used_keys.add(key)
        n += len(TEMPL[key])
        for x in (y, nn):
            if not (isinstance(x, int) and 0 <= x < len(rows)) and x not in ("Y", "N"):
                problem(f"{g}: bad successor {x}")
    role_counts[g] = n + 2
    if role_counts[g] != gd["roles"]:
        problem(f"{g}: role count {role_counts[g]} != JSON {gd['roles']}")
    if role_counts[g] != FINAL_ROLES.get(g):
        problem(f"{g}: role count {role_counts[g]} != published table {FINAL_ROLES.get(g)}")
    if len(rows) != FINAL_MACROS.get(g):
        problem(f"{g}: macro rows {len(rows)} != published table {FINAL_MACROS.get(g)}")
REPORT["role_counts"] = role_counts
REPORT["templates_total"] = len(TEMPL)
REPORT["templates_used"] = len(used_keys)
REPORT["unit_rows_total"] = sum(len(v) for v in TEMPL.values())
REPORT["unit_rows_used"] = sum(len(TEMPL[k]) for k in used_keys)
site = T["box"]["site"]
REPORT["site_factor_families"] = len(site)
REPORT["qubits_sum_of_site_factors"] = sum(site.values())
if REPORT["qubits_sum_of_site_factors"] != T["box"]["qubits"]:
    problem(f"qubit total {REPORT['qubits_sum_of_site_factors']} != {T['box']['qubits']}")
# each bank has H = 2*roles, V = roles, Y, N
for b in T["banks"]:
    nm, g = b["name"], b["graph"]
    r = role_counts[g]
    if site.get(nm + ".H") != 2 * r or site.get(nm + ".V") != r or site.get(nm + ".Y") != 1 or site.get(nm + ".N") != 1:
        problem(f"site slots for bank {nm} do not match roles {r}")
print("part1 done", REPORT["role_counts"], REPORT["qubits_sum_of_site_factors"], flush=True)


# ---------------------------------------------------------------- part 2: template termination for all M
def sccs(nodes, succ):
    """Tarjan, iterative."""
    index = {}
    low = {}
    on = set()
    stack = []
    out = []
    counter = [0]
    for v0 in nodes:
        if v0 in index:
            continue
        work = [(v0, iter(succ[v0]))]
        index[v0] = low[v0] = counter[0]
        counter[0] += 1
        stack.append(v0)
        on.add(v0)
        while work:
            v, it = work[-1]
            adv = False
            for w in it:
                if w not in index:
                    index[w] = low[w] = counter[0]
                    counter[0] += 1
                    stack.append(w)
                    on.add(w)
                    work.append((w, iter(succ[w])))
                    adv = True
                    break
                elif w in on:
                    low[v] = min(low[v], index[w])
            if adv:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                comp = []
                while True:
                    w = stack.pop()
                    on.discard(w)
                    comp.append(w)
                    if w == v:
                        break
                out.append(comp)
    return out


def acyclic(nodes, edges):
    indeg = {v: 0 for v in nodes}
    adj = defaultdict(list)
    for u, v in edges:
        adj[u].append(v)
        indeg[v] += 1
    q = [v for v in nodes if indeg[v] == 0]
    seen = 0
    while q:
        u = q.pop()
        seen += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return seen == len(nodes)


def template_edges(rows):
    """Internal edges with displacement (da, db). Both outcomes of every move/test are possible a priori."""
    E = []
    for i, (axis, s, p, f) in enumerate(rows):
        if axis in ("a", "b"):
            d = (s, 0) if axis == "a" else (0, s)
            if p >= 0:
                E.append((i, p, d))
            if f >= 0:
                E.append((i, f, (0, 0)))
        elif axis in ("Z", "W"):
            if p >= 0:
                E.append((i, p, (0, 0)))
            if f >= 0:
                E.append((i, f, (0, 0)))
        else:  # J
            if p >= 0:
                E.append((i, p, (0, 0)))
    return E


POTENTIALS = [(1, 0), (-1, 0), (0, 1), (0, -1)] + [(x, y) for x in range(-3, 4) for y in range(-3, 4)
                                                     if (x, y) != (0, 0) and abs(x) + abs(y) > 1]


def certify_template(rows):
    E = template_edges(rows)
    succ = defaultdict(list)
    for u, v, d in E:
        succ[u].append(v)
    nodes = list(range(len(rows)))
    for v in nodes:
        succ.setdefault(v, [])
    comps = sccs(nodes, succ)
    certs = []
    for comp in comps:
        cs = set(comp)
        inner = [(u, v, d) for (u, v, d) in E if u in cs and v in cs]
        if not inner:
            continue
        found = None
        for (al, be) in POTENTIALS:
            ok = True
            zero = []
            for u, v, d in inner:
                dphi = al * d[0] + be * d[1]
                if dphi > 0:
                    ok = False
                    break
                if dphi == 0:
                    zero.append((u, v))
            if ok and acyclic(comp, zero):
                found = (al, be)
                break
        certs.append((len(comp), found))
    return certs


tmpl_cert = {}
for key, rows in TEMPL.items():
    c = certify_template(rows)
    bad = [x for x in c if x[1] is None]
    tmpl_cert[key] = {"nontrivial_sccs": len(c), "potentials": sorted({str(x[1]) for x in c}), "uncertified": len(bad)}
    if bad:
        problem(f"template {key}: SCC without linear potential certificate {bad}")
REPORT["template_all_M_certificates"] = {
    "templates": len(tmpl_cert),
    "all_certified": all(v["uncertified"] == 0 for v in tmpl_cert.values()),
    "potentials_used": sorted({p for v in tmpl_cert.values() for p in v["potentials"]}),
    "nontrivial_sccs_total": sum(v["nontrivial_sccs"] for v in tmpl_cert.values()),
}
print("part2 done", REPORT["template_all_M_certificates"], flush=True)


# ---------------------------------------------------------------- part 3: exhaustive template termination
def template_exit_map(rows, M):
    """Return arrays over (row,a,b): exit token (-1,-2,-3) and exit (a,b); raises if a cycle exists."""
    R = len(rows)
    S = (M + 1) * (M + 1)
    N = R * S
    nodes = N + 3 * S
    nxt = np.empty(nodes, dtype=np.int64)
    A = np.repeat(np.arange(M + 1), M + 1)
    B = np.tile(np.arange(M + 1), M + 1)
    ab = A * (M + 1) + B

    def target(t, a_new, b_new):
        if t >= 0:
            return t * S + a_new * (M + 1) + b_new
        return N + (-t - 1) * S + a_new * (M + 1) + b_new

    for i, (axis, s, p, f) in enumerate(rows):
        base = i * S
        if axis in ("a", "b"):
            if axis == "a":
                an = A + s
                ok = (an >= 0) & (an <= M)
                a2 = np.where(ok, an, A)
                b2 = B
            else:
                bn = B + s
                ok = (bn >= 0) & (bn <= M)
                a2 = A
                b2 = np.where(ok, bn, B)
            tp = target(p, 0, 0)
            tf = target(f, 0, 0)
            tgt = np.where(ok, tp + a2 * (M + 1) + b2, tf + A * (M + 1) + B)
        elif axis == "Z":
            cond = A == 0
            tgt = np.where(cond, target(p, 0, 0), target(f, 0, 0)) + ab
        elif axis == "W":
            cond = B == 0
            tgt = np.where(cond, target(p, 0, 0), target(f, 0, 0)) + ab
        else:
            tgt = target(p, 0, 0) + ab
        nxt[base:base + S] = tgt
    nxt[N:] = np.arange(N, nodes)
    k = 0
    while (1 << k) < nodes + 1:
        nxt = nxt[nxt]
        k += 1
    nxt = nxt[nxt]
    term = nxt[:N]
    if (term < N).any():
        bad = np.nonzero(term < N)[0][:5]
        raise RuntimeError(f"cycle from states {[(int(x)//S, int(x)%S//(M+1), int(x)%(M+1)) for x in bad]}")
    off = term - N
    tok = -(off // S) - 1
    rest = off % S
    return tok.reshape(R, M + 1, M + 1), (rest // (M + 1)).reshape(R, M + 1, M + 1), (rest % (M + 1)).reshape(R, M + 1, M + 1)


SMALL_M = list(range(0, 13)) + [17, 24]
exh = {"M_values": SMALL_M, "templates": 0, "states": 0, "cycles": 0}
for key in sorted(used_keys):
    rows = TEMPL[key]
    for M in SMALL_M:
        try:
            template_exit_map(rows, M)
        except RuntimeError as e:
            exh["cycles"] += 1
            problem(f"template {key} M={M}: {e}")
        exh["states"] += len(rows) * (M + 1) ** 2
    exh["templates"] += 1
REPORT["template_exhaustive_termination"] = exh
print("part3 done", exh, flush=True)


# ---------------------------------------------------------------- part 4: arithmetic semantics
def run_template(rows, M, a, b, cap):
    i = 0
    steps = 0
    while i >= 0:
        axis, s, p, f = rows[i]
        if axis == "a":
            if 0 <= a + s <= M:
                a += s
                i = p
            else:
                i = f
        elif axis == "b":
            if 0 <= b + s <= M:
                b += s
                i = p
            else:
                i = f
        elif axis == "Z":
            i = p if a == 0 else f
        elif axis == "W":
            i = p if b == 0 else f
        else:
            i = p
        steps += 1
        if steps > cap:
            raise RuntimeError("cap")
    return {-1: "+", -2: "-", -3: "!"}[i], a, b


def expected(op, d, M, a, b):
    if op in ("MUL", "DIV", "FLOOR"):
        if b != 0 or a == 0:
            return ("!", None, None)
        if op == "MUL":
            return ("+", a * d, 0) if a * d <= M else ("-", a, 0)
        if op == "DIV":
            return ("+", a // d, 0) if a % d == 0 else ("-", a, 0)
        return ("+", a // d, 0)
    if op == "ID":
        return ("+", a, b)
    if op == "UP":
        return ("+", a + 1, b) if a < M else ("-", a, b)
    if op == "DOWN":
        return ("+", a - 1, b) if a > 0 else ("-", a, b)
    if op == "BDEC":
        return ("+", a, b - 1) if b > 0 else ("-", a, b)
    raise ValueError(op)


sem = {"cases": 0, "mismatches": 0, "max_coordinate_exceeds_inputs_and_result": 0}
mismatch_examples = []
for key in sorted(used_keys):
    op, d = key.split(":")
    d = int(d)
    rows = TEMPL[key]
    Ms = sorted(set(list(range(0, 9)) + [max(d - 1, 0), d, d + 1, 2 * d - 1, 2 * d, 2 * d + 1, 3 * d + 2]))
    for M in Ms:
        for a in range(M + 1):
            for b in (0, 1, 2):
                if b > M:
                    continue
                got = run_template(rows, M, a, b, 50 * (M + 2) * (d + 2) + 1000)
                exp = expected(op, d, M, a, b)
                sem["cases"] += 1
                if exp[0] == "!":
                    if got[0] != "!":
                        sem["mismatches"] += 1
                        mismatch_examples.append((key, M, a, b, got, exp))
                elif got != exp:
                    sem["mismatches"] += 1
                    mismatch_examples.append((key, M, a, b, got, exp))
if mismatch_examples:
    problem(f"semantic mismatches (first 10): {mismatch_examples[:10]}")
REPORT["template_semantics"] = sem
print("part4 done", sem, flush=True)


# ---------------------------------------------------------------- part 5: macro-level certificates for all M
def factor(n):
    f = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def macro_edges(rows):
    """Edges (u, v, op, d, branch) between macro rows (drains excluded)."""
    E = []
    for i, (op, d, y, n) in enumerate(rows):
        for br, tgt in (("+", y), ("-", n)):
            if isinstance(tgt, int):
                E.append((i, tgt, op, d, br))
    return E


def has_nonpositive_cycle(nodes, wedges, eps):
    """Bellman-Ford on weights (w - eps): True iff some cycle has total weight <= len*eps, i.e. <= ~0."""
    idx = {v: k for k, v in enumerate(nodes)}
    if not wedges:
        return False
    us = np.array([idx[u] for u, v, w in wedges])
    vs = np.array([idx[v] for u, v, w in wedges])
    ws = np.array([w - eps for u, v, w in wedges])
    dist = np.zeros(len(nodes))
    for _ in range(len(nodes) + 1):
        cand = dist[us] + ws
        new = dist.copy()
        np.minimum.at(new, vs, cand)
        if np.array_equal(new, dist):
            return False
        dist = new
    return True


def macro_certificates(gname, rows):
    E = macro_edges(rows)
    succ = defaultdict(list)
    for u, v, *_ in E:
        succ[u].append(v)
    nodes = list(range(len(rows)))
    for v in nodes:
        succ.setdefault(v, [])
    comps = sccs(nodes, succ)
    results = []
    for comp in comps:
        cs = set(comp)
        inner = [e for e in E if e[0] in cs and e[1] in cs]
        if not inner:
            continue
        ops = sorted({e[2] for e in inner})
        cert = None
        if set(ops) <= {"MUL", "DIV", "ID"}:
            def lw(e):
                op, d, br = e[2], e[3], e[4]
                if br == "-" or op == "ID":
                    return 0.0
                return math.log(d) if op == "MUL" else -math.log(d)
            wl = [(e[0], e[1], lw(e)) for e in inner]
            if not has_nonpositive_cycle(comp, wl, 1e-7):
                cert = "log a strictly increases on every cycle"
            elif not has_nonpositive_cycle(comp, [(u, v, -w) for u, v, w in wl], 1e-7):
                cert = "log a strictly decreases on every cycle"
            else:
                primes = set()
                for e in inner:
                    primes |= set(factor(e[3]).keys()) if e[3] > 1 else set()
                for p in sorted(primes):
                    def vw(e, p=p):
                        op, d, br = e[2], e[3], e[4]
                        if br == "-" or op == "ID":
                            return 0.0
                        v = factor(d).get(p, 0)
                        return float(v) if op == "MUL" else -float(v)
                    wv = [(e[0], e[1], vw(e)) for e in inner]
                    if not has_nonpositive_cycle(comp, [(u, v, -w) for u, v, w in wv], 1e-7):
                        cert = f"v_{p}(a) strictly decreases on every cycle"
                        break
                    if not has_nonpositive_cycle(comp, wv, 1e-7):
                        cert = f"v_{p}(a) strictly increases on every cycle"
                        break
        elif set(ops) <= {"BDEC", "UP", "DOWN", "ID"}:
            wb = [(e[0], e[1], (-1.0 if (e[2] == "BDEC" and e[4] == "+") else 0.0)) for e in inner]
            if not has_nonpositive_cycle(comp, [(u, v, -w) for u, v, w in wb], 1e-7):
                cert = "b strictly decreases on every cycle"
            else:
                wa = [(e[0], e[1], (1.0 if (e[2] == "UP" and e[4] == "+") else (-1.0 if (e[2] == "DOWN" and e[4] == "+") else 0.0))) for e in inner]
                if not has_nonpositive_cycle(comp, wa, 1e-7):
                    cert = "a strictly increases on every cycle"
                elif not has_nonpositive_cycle(comp, [(u, v, -w) for u, v, w in wa], 1e-7):
                    cert = "a strictly decreases on every cycle"
        results.append({"size": len(comp), "min_node": min(comp), "max_node": max(comp), "ops": ops, "certificate": cert})
    return results


macro_report = {}
hand = []
for gname, gd in G.items():
    res = macro_certificates(gname, gd["rows"])
    certs = defaultdict(int)
    for r in res:
        certs[str(r["certificate"])] += 1
        if r["certificate"] is None:
            hand.append({"graph": gname, **r})
    macro_report[gname] = {"nontrivial_sccs": len(res), "certificates": dict(certs)}
REPORT["macro_all_M_certificates"] = macro_report
REPORT["macro_sccs_needing_hand_argument"] = hand
print("part5 done", json.dumps(macro_report)[:2000], "hand:", hand, flush=True)


# ---------------------------------------------------------------- part 6: full exhaustive termination, small M
def graph_exhaustive(gname, M):
    rows = G[gname]["rows"]
    S = (M + 1) * (M + 1)
    nm = len(rows)
    # macro-level nodes: macro i at (a,b) = i*S + ab ; drains Y,N: nm*S + {0,1}*S + ab ; stop nodes absorbing
    N = nm * S
    nodes = N + 2 * S + 2 * S  # drains + stops
    nxt = np.empty(nodes, dtype=np.int64)
    A = np.repeat(np.arange(M + 1), M + 1)
    B = np.tile(np.arange(M + 1), M + 1)
    cache = {}
    stray_states = 0
    for i, (op, d, y, n) in enumerate(rows):
        key = f"{op}:{d}"
        if key not in cache:
            cache[key] = template_exit_map(TEMPL[key], M)  # raises on cycle (covers stray rows)
        tok, ea, eb = cache[key]
        stray_states += tok.size
        t0 = tok[0].reshape(-1)
        a0 = ea[0].reshape(-1)
        b0 = eb[0].reshape(-1)
        def dest(x):
            if isinstance(x, int):
                return x * S
            return N + (0 if x == "Y" else 1) * S
        dy, dn, dfault = dest(y), dest(n), dest("N")
        base = np.where(t0 == -1, dy, np.where(t0 == -2, dn, dfault))
        nxt[i * S:(i + 1) * S] = base + a0 * (M + 1) + b0
    # drains: decrease b if possible else go to stop node
    for k in range(2):
        start = N + k * S
        stop = N + 2 * S + k * S
        nxt[start:start + S] = np.where(B > 0, start + A * (M + 1) + (B - 1), stop + A * (M + 1) + B)
        nxt[stop:stop + S] = np.arange(stop, stop + S)
    kk = 0
    while (1 << kk) < nodes + 1:
        nxt = nxt[nxt]
        kk += 1
    nxt = nxt[nxt]
    bad = int((nxt < N + 2 * S).sum())
    return bad, nodes, stray_states


full = {}
for gname in G:
    Ms = [0, 1, 2, 3, 5, 8, 13, 24, 40] if not gname.startswith("job") else [0, 1, 2, 3, 5, 8, 13]
    tot_bad = 0
    tot_nodes = 0
    tot_stray = 0
    for M in Ms:
        bad, nn, st = graph_exhaustive(gname, M)
        tot_bad += bad
        tot_nodes += nn
        tot_stray += st
        if bad:
            problem(f"{gname} M={M}: {bad} nonterminating macro states")
    full[gname] = {"M_values": Ms, "macro_and_drain_states": tot_nodes, "template_row_states": tot_stray, "nonterminating": tot_bad}
REPORT["full_exhaustive_small_M"] = full
print("part6 done", flush=True)


# ---------------------------------------------------------------- part 7: bank list
banks = T["banks"]
names = [b["name"] for b in banks]
tier = {b["name"]: b["tier"] for b in banks}
reads = defaultdict(lambda: defaultdict(int))  # source bit -> tier -> count
bank_rep = []
for b in banks:
    srcs = []
    for x in b["xor"]:
        base = x.split("@")[0]
        srcs.append(base)
        if base in tier and tier[base] >= b["tier"]:
            problem(f"bank {b['name']} reads {base} from tier >= own")
        reads[base][b["tier"]] += 1
    if b["compare"]:
        if tier[b["compare"]] >= b["tier"]:
            problem(f"bank {b['name']} compares with {b['compare']} from tier >= own")
        reads[b["compare"]][b["tier"]] += 1
        if b["no_face"] is not None:
            problem(f"comparison bank {b['name']} has a free N face")
    else:
        if b["no_face"] != "M":
            problem(f"ordinary bank {b['name']} N face {b['no_face']} not M")
    bank_rep.append((b["tier"], b["name"], b["graph"], b["abc"], b["source_domain"], b["xor"], b["compare"], b["yes_face"], b["no_face"]))
# point bits are read by up/ordinate (rear) and down (front)
max_reads = max(c for v in reads.values() for c in v.values())
REPORT["banks"] = {"count": len(banks), "tiers": sorted(set(tier.values())), "max_reads_of_one_bit_at_one_tier": max_reads,
                   "reads": {k: dict(v) for k, v in reads.items()}, "rows": bank_rep}
if max_reads > 6:
    problem("a bit is read more than six times at one tier")
# reading a right neighbour adds one more read of the same bit at the same tier
REPORT["verified"] = not REPORT["problems"]
Path("g1_check.run.json").write_text(json.dumps(REPORT, indent=1, default=str) + "\n", encoding="utf-8")
print("DONE verified =", REPORT["verified"], "problems:", len(REPORT["problems"]), flush=True)
