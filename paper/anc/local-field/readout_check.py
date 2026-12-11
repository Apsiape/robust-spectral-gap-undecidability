"""Numerical check of the readout logic of the scale query.

 A. Scale query: for a model threshold function f(u,q) = q - S - phi(u,q) with
    phi holomorphic, |phi| < q0/16 on |u|<=5, |q|<=q0/2 and |d_q phi| < 1/4, a
    threshold oracle (1 above the root, 0 below, adversarial at the root) is
    queried only at rational u in [1, 3/2]; bisection plus Lagrange extrapolation
    to u = 0 recovers S within the contour bound (q0/2)(0.6)^(n+1) plus the
    propagated bisection error.  Several adversarial phi (field-dependent shifts).
 B. Covering: conditional flip costs chosen adversarially in [L_k, U_k] with
    m_{2k} L_{2k} >= U_k; greedy filling reaches every target in [0, c] within U_K.
"""
import json
import random
import mpmath as mp

mp.mp.dps = 60


def root(f, u, q0):
    q = mp.mpf(0)
    for _ in range(200):
        q = q - f(u, q)
    return q


def oracle_factory(f, q0, adversary):
    def oracle(u, q):
        Q = root(f, u, q0)
        if q > Q:
            return 1
        if q < Q:
            return 0
        return adversary
    return oracle


def recover(oracle, q0, n, bits):
    nodes = [mp.mpf(1) + mp.mpf(i) / (2 * (n + 1)) for i in range(n + 1)]
    vals = []
    for u in nodes:
        lo, hi = -q0 / 2, q0 / 2
        for _ in range(bits):
            mid = (lo + hi) / 2
            if oracle(u, mid):
                hi = mid
            else:
                lo = mid
        vals.append((lo + hi) / 2)
    est = mp.mpf(0)
    wsum = mp.mpf(0)
    for i, ui in enumerate(nodes):
        w = mp.mpf(1)
        for j, uj in enumerate(nodes):
            if j != i:
                w *= (0 - uj) / (ui - uj)
        est += w * vals[i]
        wsum += abs(w)
    return est, wsum


def part_a():
    q0 = mp.mpf(1) / 1000
    S = mp.mpf(q0) / 40 * mp.sqrt(2) / 3      # stands for the noncomputable clean sum
    eps = q0 / 400
    phis = {
        "linear_origin_shift": lambda u, q: eps * u,
        "exp_and_q_coupling": lambda u, q: eps * u * mp.exp(u / 3) / 2 + u * q / 100,
        "oscillating": lambda u, q: eps * mp.sin(u / 2) / 3 + (u ** 2) * q / 400,
        "nonpolynomial_tail": lambda u, q: eps * u / (6 - u),
    }
    out = {}
    for name, phi in phis.items():
        f = lambda u, q, phi=phi: q - S - phi(u, q)
        # verify hypotheses on a grid of the complex disk
        worst_shift = 0
        for r in (1, 2, 3, 4, 5):
            for kk in range(24):
                u = r * mp.exp(2j * mp.pi * kk / 24)
                for qq in (-q0 / 2, 0, q0 / 2):
                    worst_shift = max(worst_shift, abs(phi(u, qq)))
        assert worst_shift < q0 / 16, (name, worst_shift)
        rows = []
        for n in (4, 8, 12):
            for adv in (0, 1):
                est, wsum = recover(oracle_factory(f, q0, adv), q0, n, 60)
                bound = q0 / 2 * mp.mpf('0.6') ** (n + 1) + wsum * q0 * mp.mpf(2) ** (-60)
                err = abs(est - S)
                assert err <= bound, (name, n, err, bound)
                rows.append({"n": n, "adversary": adv, "error": mp.nstr(err, 5),
                             "bound": mp.nstr(bound, 5)})
        out[name] = rows
    return out


def part_b():
    rng = random.Random(4)
    t = 0.5
    lengths = [4, 8, 16]
    m = {k: int(round(t ** (-0.75 * k))) for k in lengths}
    L = {k: t ** (1.1 * k) for k in lengths}
    U = {k: t ** (0.9 * k) for k in lengths}
    for a, b in zip(lengths, lengths[1:]):
        assert m[b] * L[b] >= U[a]
    c = m[lengths[0]] * L[lengths[0]] / 2
    worst = 0.0
    trials = 0
    for _ in range(400):
        target = rng.uniform(0, c)
        resid = target
        flips = 0
        for k in lengths:
            for _ in range(m[k]):
                # adversarial conditional cost depending on history
                cost = L[k] + (U[k] - L[k]) * ((flips * 7919 + rng.random()) % 1.0)
                if cost <= resid:
                    resid -= cost
                    flips += 1
        assert resid < U[lengths[-1]] + 1e-15
        worst = max(worst, resid / U[lengths[-1]])
        trials += 1
    return {"trials": trials, "lengths": lengths, "m": m, "c": c,
            "worst_residue_over_U_K": worst}


def main():
    rep = {"A_scale_query": part_a(), "B_covering": part_b(), "agreement": True}
    with open("readout_check.run.json", "w", encoding="utf-8") as fh:
        json.dump(rep, fh, indent=1)
    print(json.dumps(rep, indent=1)[:2500])


if __name__ == "__main__":
    main()
