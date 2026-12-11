"""Independent engine for the clean front-row exchange (the exchange calculation).

Model (potential basis): two charges (2-dim each), two carriers (X, Z) at every
row site 0..n-1, carrier price 1 each. Bonds -t S_P S_P on (y, y+1), end letters
-t S_P P on charge 1 at site 0, +t S_P P on charge 2 at site k.  Sector labels
(s_X, s_Z) = eigenvalues of X1X2(-1)^{N_Z}, Z1Z2(-1)^{N_X}.

Engine A: exact Rayleigh-Schroedinger in Fractions on explicit basis states,
          reference = unnormalised Bell vector times carrier vacuum.
Engine B: float64 exact diagonalisation of the sector-projected Hamiltonian at
          several small t, fitted to recover the leading Fourier coefficients.

Registered expectations (from paper): energy Fourier coefficient on s_P vanishes
below order k+2 and equals +2^(k+1) at order k+2; the s_X s_Z coefficient
vanishes below order 2k+2 (at least two selected bonds at every section).
"""
from fractions import Fraction
from collections import defaultdict
import itertools
import json
import numpy as np

SIGNS = list(itertools.product((1, -1), repeat=2))


def bit_x(j):
    return 2 + 2 * j


def bit_z(j):
    return 3 + 2 * j


def pauli_on_charge(state, c, which):
    """Return (new_state, amplitude) for Pauli `which` in {'X','Z'} on charge c."""
    b = (state >> c) & 1
    if which == 'X':
        return state ^ (1 << c), 1
    return state, (1 if b == 0 else -1)


def letters(n, k, t_ends=(-1, 1)):
    """List of letters as functions state -> list[(state', amp)], with t factored out."""
    out = []
    for P, bitf in (('X', bit_x), ('Z', bit_z)):
        for y in range(n - 1):
            m = (1 << bitf(y)) | (1 << bitf(y + 1))
            out.append(('bond', P, y, lambda s, m=m: [(s ^ m, -1)]))
        # end letters
        for c, site, sign in ((0, 0, t_ends[0]), (1, k, t_ends[1])):
            m = 1 << bitf(site)
            def f(s, m=m, c=c, P=P, sign=sign):
                s2, a = pauli_on_charge(s, c, P)
                return [(s2 ^ m, sign * a)]
            out.append(('end', P, site, f))
    return out


def ncarriers(s):
    return bin(s >> 2).count('1')


def bell(sx, sz):
    # charge basis bits: bit0 = charge1, bit1 = charge2
    if sz == 1:
        return {0b00: Fraction(1), 0b11: Fraction(sx)}
    return {0b10: Fraction(1), 0b01: Fraction(sx)}


def rs_energy(n, k, sx, sz, order):
    let = letters(n, k)
    ref = bell(sx, sz)
    norm = sum(v * v for v in ref.values())
    psi = [dict(ref)]
    E = [Fraction(0)]

    def applyV(vec):
        out = defaultdict(Fraction)
        for s, a in vec.items():
            for _, _, _, f in let:
                for s2, b in f(s):
                    out[s2] += a * b
        return out

    for m in range(1, order + 1):
        vpsi = applyV(psi[m - 1])
        Em = sum(ref.get(s, 0) * a for s, a in vpsi.items()) / norm
        E.append(Em)
        rhs = defaultdict(Fraction, vpsi)
        for j in range(1, m + 1):
            if E[j] != 0:
                for s, a in psi[m - j].items():
                    rhs[s] -= E[j] * a
        new = {}
        # zero-carrier part must be proportional to the reference; project it out
        zero = {s: a for s, a in rhs.items() if ncarriers(s) == 0 and a != 0}
        if zero:
            coef = sum(ref.get(s, 0) * a for s, a in zero.items()) / norm
            for s in set(zero) | set(ref):
                resid = zero.get(s, 0) - coef * ref.get(s, 0)
                assert resid == 0, "sector leak"
        for s, a in rhs.items():
            nc = ncarriers(s)
            if nc and a != 0:
                new[s] = a / (-nc)
        psi.append(new)
    return E


def fourier(Es):
    out = {}
    for name, f in (('X', lambda a, b: a), ('Z', lambda a, b: b), ('XZ', lambda a, b: a * b)):
        out[name] = [sum(f(*s) * Es[s][m] for s in SIGNS) / 4 for m in range(len(Es[SIGNS[0]]))]
    return out


def engine_a(k, ext, order):
    n = k + 1 + ext
    Es = {s: rs_energy(n, k, s[0], s[1], order) for s in SIGNS}
    return fourier(Es)


def sector_hamiltonian(n, k, sx, sz, t):
    """Dense H restricted to the (sx, sz) sector, float64."""
    let = letters(n, k)
    dim = 1 << (2 + 2 * n)
    # sector projector via symmetry eigenvalues on basis: build basis of sector by twirling
    # U_X = X1 X2 (-1)^{N_Z}, U_Z = Z1 Z2 (-1)^{N_X}
    def nz(s):
        return sum((s >> bit_z(j)) & 1 for j in range(n))

    def nx(s):
        return sum((s >> bit_x(j)) & 1 for j in range(n))
    # U_Z is diagonal; U_X maps s -> s ^ 0b11 with sign (-1)^{N_Z}
    basis = []
    seen = set()
    for s in range(dim):
        if s in seen:
            continue
        uz = (1 if ((s & 1) ^ ((s >> 1) & 1)) == 0 else -1) * (-1) ** nx(s)
        if uz != sz:
            seen.add(s)
            continue
        s2 = s ^ 0b11
        seen.add(s); seen.add(s2)
        ph = (-1) ** nz(s)
        # vector (|s> + sx*ph |s2>)/sqrt2 is U_X eigenvector with eigenvalue sx
        basis.append((s, s2, sx * ph))
    index = {}
    for i, (s, s2, c) in enumerate(basis):
        index[s] = (i, 1.0)
        index[s2] = (i, float(c))  # |s2> = c * (component) since c = +-1
    D = len(basis)
    H = np.zeros((D, D))
    for i, (s, s2, c) in enumerate(basis):
        H[i, i] += ncarriers(s)
        # apply V to normalised vector v_i = (|s> + c|s2>)/sqrt2 and project
        for src, amp0 in ((s, 1.0), (s2, float(c))):
            for _, _, _, f in let:
                for d, b in f(src):
                    j, cj = index[d]
                    # <v_j|d> = cj/sqrt2 ; <src|v_i> = amp0/sqrt2
                    H[j, i] += t * b * amp0 * cj / 2.0
    return H


def engine_b(k, ext, ts):
    n = k + 1 + ext
    res = {}
    for t in ts:
        e = {}
        for s in SIGNS:
            H = sector_hamiltonian(n, k, s[0], s[1], t)
            e[s] = np.linalg.eigvalsh(H)[0]
        cx = sum(s[0] * e[s] for s in SIGNS) / 4
        cz = sum(s[1] * e[s] for s in SIGNS) / 4
        cxz = sum(s[0] * s[1] * e[s] for s in SIGNS) / 4
        res[t] = (cx, cz, cxz)
    return res


def main():
    report = {"engine_a": {}, "engine_b": {}, "checks": []}
    for k in range(1, 5):
        for ext in (0, 1):
            order = min(2 * k + 4, 10) if k <= 3 else k + 4
            if k == 4 and ext == 1:
                order = k + 3
            f = engine_a(k, ext, order)
            key = f"k={k},ext={ext}"
            report["engine_a"][key] = {nm: [str(x) for x in f[nm]] for nm in f}
            for P in ('X', 'Z'):
                assert all(f[P][m] == 0 for m in range(k + 2)), (key, P)
                assert f[P][k + 2] == 2 ** (k + 1), (key, P, f[P][k + 2])
            first_xz = next((m for m, x in enumerate(f['XZ']) if x != 0), None)
            report["checks"].append({"case": key, "order_max": order,
                                     "leading_single_sign": str(f['X'][k + 2]),
                                     "first_nonzero_XZ_order": first_xz})
            if first_xz is not None:
                assert first_xz >= 2 * k + 2, (key, first_xz)
    # Engine B: floating ED, fit c_X(t)/t^(k+2) -> 2^(k+1)
    for k in (1, 2, 3):
        ts = [0.02, 0.01, 0.005]
        r = engine_b(k, 1, ts)
        ratios = [r[t][0] / t ** (k + 2) for t in ts]
        # Richardson: ratio(t) = c0 + c1 t + ..., eliminate linear term
        rich = [2 * ratios[i + 1] - ratios[i] for i in range(2)]
        report["engine_b"][f"k={k},ext=1"] = {"t": ts, "cX_over_t^(k+2)": ratios,
                                             "richardson": rich,
                                             "cXZ": [r[t][2] for t in ts]}
        assert abs(rich[-1] - 2 ** (k + 1)) < 0.02 * 2 ** (k + 1), (k, rich)
        assert all(r[t][0] > 0 for t in ts)
    report["agreement"] = True
    with open("exchange_rs.run.json", "w", encoding="utf-8") as fh:
        json.dump(report, fh, indent=1)
    print(json.dumps(report["checks"], indent=1))
    print(json.dumps(report["engine_b"], indent=1))


if __name__ == "__main__":
    main()
