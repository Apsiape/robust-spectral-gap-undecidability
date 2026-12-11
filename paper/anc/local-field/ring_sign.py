"""Stress test of the uniform-in-k sign claim (the conditional flip bounds) in a
solvable surrogate: one carrier species, charge pair reduced to one qubit tau.

Reduced single-species row (sector Pi = tau^z prod Z_j = +1):
  H = sum_j mu_j (1 - Z_j)/2
      - sum_j [ t_j X_j X_{j+1} + u_j (X_j Y_{j+1} - Y_j X_{j+1})/2
                + v_j Y_j Y_{j+1} + w_j (X_j Y_{j+1} + Y_j X_{j+1})/2 ]
      - tau^x (tL X_0 + eL Y_0) + s tau^x (tR X_k + eR Y_k).
s = +-1 is the channel sign.  Clean model: mu=1, t_j=t, tL=tR=t, rest 0.
The registered claim (paper): the s-coefficient c(k) = (E(+)-E(-))/2 keeps the
sign of the clean value 2^(k+1) t^(k+2) for every k when site-dependent
perturbations are small relative to t (multiplicative control (1 +- 3t^nu)^k).
The danger scenario tested here: a uniform imaginary hopping (DM term u) could
accumulate a phase k*theta and flip the sign at large k.

Engine 1: Jordan-Wigner -> real antisymmetric Majorana matrix; parity of the
quasiparticle vacuum from a real Schur form (float64); single-particle energies
in mpmath high precision from eig(-A^2).  Engine 2 (validation, small k): exact
diagonalisation of the spin Hamiltonian in the Pi=+1 sector (float64).
"""
import json
import numpy as np
import scipy.linalg as sla
import mpmath as mp
from fractions import Fraction as Fr
import random


def build_terms(k, par):
    """Return list of (coef, p, q) meaning coef * i * g_p g_q, plus constant."""
    # JW order: tau = site 0, row site j = JW site j+1.  a_m = 2m, b_m = 2m+1.
    a = lambda m: 2 * m
    b = lambda m: 2 * m + 1
    terms = []
    const = Fr(0)
    for j in range(k + 1):
        m = j + 1
        mu = par['mu'][j]
        const += mu / 2
        terms.append((mu / 2, a(m), b(m)))           # -(mu/2) Z = i (mu/2) a b
    for j in range(k):
        m = j + 1
        tj, uj, vj, wj = par['t'][j], par['u'][j], par['v'][j], par['w'][j]
        # -t XX = -t(-i b_m a_{m+1}) = i t b_m a_{m+1}
        terms.append((tj, b(m), a(m + 1)))
        # XY = -i b b ; YX = i a a
        # -u (XY - YX)/2 = -u/2 (-i b b - i a a) = i u/2 (b b + a a)
        terms.append((uj / 2, b(m), b(m + 1)))
        terms.append((uj / 2, a(m), a(m + 1)))
        # -v YY = -v (i a_m b_{m+1}) = i (-v) a b
        terms.append((-vj, a(m), b(m + 1)))
        # -w (XY + YX)/2 = -w/2 (-i b b + i a a) = i (w/2) b b - i (w/2) a a
        terms.append((wj / 2, b(m), b(m + 1)))
        terms.append((-wj / 2, a(m), a(m + 1)))
    s = par['s']
    mk = k + 1
    # -tL tau^x X_0 : tau^x X_0 = -i b_tau a_1  -> i tL b_tau a_1
    terms.append((par['tL'], b(0), a(1)))
    # -eL tau^x Y_0 : tau^x Y_0 = -i b_tau b_1 -> i eL b_tau b_1
    terms.append((par['eL'], b(0), b(1)))
    # + s tR tau^x X_k : tau^x X_k = -i a_tau b_mk on Pi=+1 (verified in jw_debug.py)
    terms.append((-s * par['tR'], a(0), b(mk)))
    # + s eR tau^x Y_k : tau^x Y_k = +i a_tau a_mk on Pi=+1 (verified in jw_debug.py)
    terms.append((s * par['eR'], a(0), a(mk)))
    return terms, const


def majorana_matrix(k, terms, conv):
    n = 2 * (k + 2)
    if conv is float:
        A = np.zeros((n, n))
        for c, p, q in terms:
            A[p, q] += 2 * float(c)
            A[q, p] -= 2 * float(c)
        return A
    A = mp.zeros(n, n)
    for c, p, q in terms:
        cc = mp.mpf(c.numerator) / mp.mpf(c.denominator)
        A[p, q] += 2 * cc
        A[q, p] -= 2 * cc
    return A


def vacuum_parity(A):
    T, Q = sla.schur(A, output='real')
    det = np.linalg.det(Q)
    sign = 1 if det > 0 else -1
    n = A.shape[0]
    i = 0
    lam = []
    while i < n:
        bval = T[i, i + 1]
        assert abs(T[i + 1, i] + bval) < 1e-9 and abs(T[i, i]) < 1e-9
        if bval < 0:
            sign = -sign
        lam.append(abs(bval))
        i += 2
    return sign, min(lam)


def pfaffian_sign(Am):
    """Sign of the Pfaffian by skew-symmetric Gaussian elimination with pivoting (mpmath)."""
    n = Am.rows
    A = [[Am[i, j] for j in range(n)] for i in range(n)]
    sign = 1
    for k in range(0, n - 1, 2):
        kp = max(range(k + 1, n), key=lambda j: abs(A[k][j]))
        if kp != k + 1:
            A[k + 1], A[kp] = A[kp], A[k + 1]
            for row in A:
                row[k + 1], row[kp] = row[kp], row[k + 1]
            sign = -sign
        piv = A[k][k + 1]
        assert piv != 0
        if piv < 0:
            sign = -sign
        if k + 2 < n:
            tau = [A[k][j] / piv for j in range(k + 2, n)]
            r1 = [A[k + 1][j] for j in range(k + 2, n)]
            for ii, i in enumerate(range(k + 2, n)):
                ti, ri = tau[ii], r1[ii]
                row = A[i]
                for jj, j in enumerate(range(k + 2, n)):
                    row[j] += ri * tau[jj] - ti * r1[jj]
    return sign


def sector_energy(k, par):
    terms, const = build_terms(k, par)
    Af = majorana_matrix(k, terms, float)
    parity_f, lam_min_f = vacuum_parity(Af)
    Am = majorana_matrix(k, terms, 'mp')
    parity = pfaffian_sign(Am)
    if lam_min_f > 1e-9:
        assert parity == parity_f, "Pfaffian sign disagrees with Schur parity"
    M = -(Am * Am)
    ev = mp.eigsy(M, eigvals_only=True)
    ev = sorted([e if e > 0 else mp.mpf(0) for e in ev])
    lam = [mp.sqrt(e) for e in ev]
    evac = -sum(lam) / 4 + mp.mpf(const.numerator) / mp.mpf(const.denominator)
    if parity == 1:
        return evac
    return evac + lam[0]


def spin_ed(k, par):
    """Exact diagonalisation, qubits: tau then row 0..k; Pi=+1 sector."""
    n = k + 2
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]])
    Z = np.diag([1.0, -1.0]).astype(complex)
    I2 = np.eye(2, dtype=complex)

    def op(d):
        out = np.array([[1.0 + 0j]])
        for q in range(n):
            out = np.kron(out, d.get(q, I2))
        return out
    H = np.zeros((2 ** n, 2 ** n), dtype=complex)
    f = float
    for j in range(k + 1):
        H += f(par['mu'][j]) * (np.eye(2 ** n) - op({j + 1: Z})) / 2
    for j in range(k):
        q1, q2 = j + 1, j + 2
        H -= f(par['t'][j]) * op({q1: X, q2: X})
        H -= f(par['u'][j]) * (op({q1: X, q2: Y}) - op({q1: Y, q2: X})) / 2
        H -= f(par['v'][j]) * op({q1: Y, q2: Y})
        H -= f(par['w'][j]) * (op({q1: X, q2: Y}) + op({q1: Y, q2: X})) / 2
    s = par['s']
    H -= op({0: X, 1: X}) * f(par['tL']) + op({0: X, 1: Y}) * f(par['eL'])
    H += s * (op({0: X, k + 1: X}) * f(par['tR']) + op({0: X, k + 1: Y}) * f(par['eR']))
    Pi = op({q: Z for q in range(n)})
    d = np.real(np.diag(Pi))
    idx = np.where(d > 0)[0]
    Hs = H[np.ix_(idx, idx)]
    return np.linalg.eigvalsh(Hs)[0]


def params(k, t, s, mode, rel=Fr(0), seed=0):
    rng = random.Random(seed)
    par = {'mu': [Fr(1)] * (k + 1), 't': [t] * k, 'u': [Fr(0)] * k, 'v': [Fr(0)] * k,
           'w': [Fr(0)] * k, 'tL': t, 'tR': t, 'eL': Fr(0), 'eR': Fr(0), 's': s}
    if mode == 'dm':
        par['u'] = [rel * t] * k
    elif mode == 'random':
        def r():
            return Fr(rng.randint(-1000, 1000), 1000) * rel
        par['mu'] = [Fr(1) + r() for _ in range(k + 1)]
        par['t'] = [t * (1 + r()) for _ in range(k)]
        par['u'] = [t * r() for _ in range(k)]
        par['v'] = [t * r() for _ in range(k)]
        par['w'] = [t * r() for _ in range(k)]
        par['tL'] = t * (1 + r())
        par['tR'] = t * (1 + r())
        par['eL'] = t * r()
        par['eR'] = t * r()
    return par


def c_of_k(k, t, mode, rel=Fr(0), seed=0):
    ep = sector_energy(k, params(k, t, 1, mode, rel, seed))
    em = sector_energy(k, params(k, t, -1, mode, rel, seed))
    return (ep - em) / 2


def main():
    mp.mp.dps = 100
    report = {"validation": [], "runs": {}}
    # validation of the JW mapping against spin ED on random parameters
    for k in range(1, 6):
        for seed in range(3):
            for s in (1, -1):
                par = params(k, Fr(1, 4), s, 'random', Fr(1, 2), seed)
                e1 = float(sector_energy(k, par))
                e2 = spin_ed(k, par)
                report["validation"].append({"k": k, "seed": seed, "s": s,
                                             "free_fermion": e1, "spin_ed": e2})
                assert abs(e1 - e2) < 1e-10, (k, seed, s, e1, e2)
    t = Fr(1, 5)
    ks = list(range(1, 13)) + [16, 20, 25, 30, 40, 60]
    configs = [("clean", 'clean', Fr(0), 0),
               ("dm_0.5t_uniform", 'dm', Fr(1, 2), 0),
               ("dm_0.9t_uniform", 'dm', Fr(9, 10), 0),
               ("dm_1.5t_uniform", 'dm', Fr(3, 2), 0),
               ("random_0.3_seed1", 'random', Fr(3, 10), 1),
               ("random_0.3_seed2", 'random', Fr(3, 10), 2),
               ("random_0.6_seed3", 'random', Fr(3, 5), 3)]
    for name, mode, rel, seed in configs:
        rows = []
        for k in ks:
            c = c_of_k(k, t, mode, rel, seed)
            clean_lead = mp.mpf(2) ** (k + 1) * (mp.mpf(1) / 5) ** (k + 2)
            rows.append({"k": k, "c": mp.nstr(c, 12), "c_over_clean_leading": mp.nstr(c / clean_lead, 10)})
        signs = [mp.sign(mp.mpf(r["c"])) for r in rows]
        report["runs"][name] = {"rows": rows, "all_positive": all(x > 0 for x in signs)}
        print(name, "all_positive:", report["runs"][name]["all_positive"],
              [r["c_over_clean_leading"] for r in rows])
    assert report["runs"]["clean"]["all_positive"]
    with open("ring_sign.run.json", "w", encoding="utf-8") as fh:
        json.dump(report, fh, indent=1)


if __name__ == "__main__":
    main()
