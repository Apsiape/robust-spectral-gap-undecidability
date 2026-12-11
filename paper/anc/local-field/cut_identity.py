"""Independent test of the clean-cut identity c = 2 c_L c_R (the cut calculation).

Exact multi-index Rayleigh-Schroedinger in Gaussian rationals (own class, no
modular arithmetic).  Whole row: charges at sites 0 and k, X/Z carriers at all
row sites, carrier price 1.  The two bonds at the cut vertex j carry marker
variables x (bond j-1,j) and y (bond j,j+1); everything else has grading lambda.
Dirty letters: random Hermitian Pauli strings (real coefficients, Y allowed, so
complex matrices) on charge 1 plus carriers of a left region, and on carriers of a
right region plus charge 2, each filtered to be covariant (commute with the
regional charge-character operators).  Halves replace the cut carrier by a probe
charge with matrix P.  Registered expectation (paper): whole coefficient of
lambda^r x y in the s_P Fourier coefficient of -E equals 2 sum_i cL_i cR_(r-i)
when both marked bonds are species P, and all Fourier coefficients at x y vanish
for mixed species.  Negative control: a letter on the cut carrier must break it.
"""
from fractions import Fraction as F
from collections import defaultdict
import itertools
import json
import random


class G:
    __slots__ = ("r", "i")

    def __init__(self, r, i=0):
        self.r = F(r)
        self.i = F(i)

    def __add__(self, o):
        o = o if isinstance(o, G) else G(o)
        return G(self.r + o.r, self.i + o.i)
    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, G) else G(o)
        return G(self.r - o.r, self.i - o.i)

    def __neg__(self):
        return G(-self.r, -self.i)

    def __mul__(self, o):
        o = o if isinstance(o, G) else G(o)
        return G(self.r * o.r - self.i * o.i, self.r * o.i + self.i * o.r)
    __rmul__ = __mul__

    def div_real(self, q):
        return G(self.r / q, self.i / q)

    def conj(self):
        return G(self.r, -self.i)

    def iszero(self):
        return self.r == 0 and self.i == 0

    def __repr__(self):
        return f"({self.r}+{self.i}i)"


ZERO = G(0)
I_UNIT = G(0, 1)


def bx(j):
    return 2 + 2 * j


def bz(j):
    return 3 + 2 * j


def pauli_apply(state, ops):
    """ops: list of (bit, letter). Returns (state', G amplitude)."""
    amp = G(1)
    s = state
    for bit, L in ops:
        b = (s >> bit) & 1
        if L == 'X':
            s ^= 1 << bit
        elif L == 'Z':
            if b:
                amp = -amp
        elif L == 'Y':
            s ^= 1 << bit
            amp = amp * (I_UNIT if b == 0 else -I_UNIT)
    return s, amp


class Letter:
    def __init__(self, ops, coef, var):
        self.ops = ops          # list of (bit, 'X'|'Y'|'Z')
        self.coef = G(coef) if not isinstance(coef, G) else coef
        self.var = var          # 'l', 'x' or 'y'

    def act(self, s):
        s2, a = pauli_apply(s, self.ops)
        return s2, a * self.coef


def clean_letters(sites, charges, var='l'):
    """sites: list of row sites present (consecutive); charges: dict site->(bit, endsign)."""
    out = []
    for y in sites:
        if y + 1 in sites:
            for P, bf in (('X', bx), ('Z', bz)):
                out.append(Letter([(bf(y), 'X'), (bf(y + 1), 'X')], -1, var))
    for site, (cbit, sign) in charges.items():
        for P, bf in (('X', bx), ('Z', bz)):
            out.append(Letter([(cbit, P), (bf(site), 'X')], sign, var))
    return out


def ncar(s):
    return bin(s >> 2).count('1')


def bell(sx, sz, b0, b1):
    if sz == 1:
        return {0: G(1), (1 << b0) | (1 << b1): G(sx)}
    return {1 << b0: G(1), 1 << b1: G(sx)}


def rs(letters, ref, maxl):
    """Multi-index RS: returns dict E[(a, ex, ey)] for a<=maxl, ex,ey in {0,1}."""
    norm = sum((v * v.conj()).r for v in ref.values())
    idx = sorted([(a, ex, ey) for a in range(maxl + 1) for ex in (0, 1) for ey in (0, 1)],
                 key=lambda t: (sum(t), t))
    shift = {'l': (1, 0, 0), 'x': (0, 1, 0), 'y': (0, 0, 1)}
    psi = {(0, 0, 0): dict(ref)}
    E = {(0, 0, 0): ZERO}
    for al in idx[1:]:
        W = defaultdict(lambda: G(0))
        for L in letters:
            d = shift[L.var]
            prev = (al[0] - d[0], al[1] - d[1], al[2] - d[2])
            if min(prev) < 0 or prev not in psi:
                continue
            for s, a in psi[prev].items():
                s2, b = L.act(s)
                W[s2] = W[s2] + a * b
        Ea = G(0)
        for s, v in ref.items():
            if s in W:
                Ea = Ea + v.conj() * W[s]
        Ea = Ea.div_real(norm)
        E[al] = Ea
        rhs = W
        for be, Eb in E.items():
            if be == (0, 0, 0) or Eb.iszero():
                continue
            rem = (al[0] - be[0], al[1] - be[1], al[2] - be[2])
            if min(rem) < 0 or rem not in psi:
                continue
            for s, a in psi[rem].items():
                rhs[s] = rhs[s] - Eb * a
        new = {}
        zero_part = {s: a for s, a in rhs.items() if ncar(s) == 0 and not a.iszero()}
        if zero_part:
            c = G(0)
            for s, v in ref.items():
                if s in zero_part:
                    c = c + v.conj() * zero_part[s]
            c = c.div_real(norm)
            for s in set(zero_part) | set(ref):
                res = zero_part.get(s, G(0)) - c * ref.get(s, G(0))
                assert res.iszero(), "sector leak"
        for s, a in rhs.items():
            n = ncar(s)
            if n and not a.iszero():
                new[s] = a.div_real(-n)
        psi[al] = new
    for v in E.values():
        assert v.i == 0, "energy not real"
    return {k: v.r for k, v in E.items()}


SIGNS = list(itertools.product((1, -1), repeat=2))


def fourier_negE(Es, name):
    f = {'X': lambda a, b: a, 'Z': lambda a, b: b, 'XZ': lambda a, b: a * b}[name]
    keys = Es[SIGNS[0]].keys()
    return {kk: -sum(f(*s) * Es[s][kk] for s in SIGNS) / 4 for kk in keys}


def regional_ops(rng, cbit, sites, count, coefs=(1, -1, 2, -2, 3)):
    """Random covariant Hermitian Pauli strings on charge bit cbit (or None) and given sites."""
    bits = ([cbit] if cbit is not None else []) + [b for y in sites for b in (bx(y), bz(y))]
    out = []
    tries = 0
    while len(out) < count:
        tries += 1
        assert tries < 100000
        ops = [(b, rng.choice('IXYZ')) for b in bits]
        ops = [(b, L) for b, L in ops if L != 'I']
        if not ops:
            continue
        # covariance: commute with A_X = X_c * prod Z on Z-carriers, A_Z = Z_c * prod Z on X-carriers
        ax = az = 0
        for b, L in ops:
            if b == cbit:
                ax += L in 'YZ'
                az += L in 'XY'
            elif (b - 2) % 2 == 1:   # Z-carrier
                ax += L in 'XY'
            else:                    # X-carrier
                az += L in 'XY'
        if ax % 2 == 0 and az % 2 == 0:
            out.append((ops, F(rng.choice(coefs), rng.choice((1, 2, 3)))))
    return out


def run_case(k, j, P, Pp, maxl, seed, dirtyL_sites, dirtyR_sites, control=None):
    rng = random.Random(seed)
    sites = list(range(k + 1))
    DL = regional_ops(rng, 0, dirtyL_sites, 3)
    DR = regional_ops(rng, 1, dirtyR_sites, 3)
    bf = {'X': bx, 'Z': bz}

    def dirty_letters(DL_, DR_):
        return [Letter(o, c, 'l') for o, c in DL_] + [Letter(o, c, 'l') for o, c in DR_]

    # whole
    let = []
    for y in sites:
        if y + 1 in sites and y not in (j - 1, j):
            for Q in ('X', 'Z'):
                let.append(Letter([(bf[Q](y), 'X'), (bf[Q](y + 1), 'X')], -1, 'l'))
    let.append(Letter([(bf[P](j - 1), 'X'), (bf[P](j), 'X')], -1, 'x'))
    let.append(Letter([(bf[Pp](j), 'X'), (bf[Pp](j + 1), 'X')], -1, 'y'))
    for Q in ('X', 'Z'):
        let.append(Letter([(0, Q), (bf[Q](0), 'X')], -1, 'l'))
        let.append(Letter([(1, Q), (bf[Q](k), 'X')], +1, 'l'))
    let += dirty_letters(DL, DR)
    if control is not None:
        let.append(Letter(control, F(1, 2), 'l'))
    Ew = {s: rs(let, bell(s[0], s[1], 0, 1), maxl) for s in SIGNS}
    # left half: charge1 = bit0, probe = bit1, carriers 0..j-1
    letL = []
    for y in range(0, j - 1):
        for Q in ('X', 'Z'):
            letL.append(Letter([(bf[Q](y), 'X'), (bf[Q](y + 1), 'X')], -1, 'l'))
    letL.append(Letter([(bf[P](j - 1), 'X'), (1, P)], -1, 'x'))
    for Q in ('X', 'Z'):
        letL.append(Letter([(0, Q), (bf[Q](0), 'X')], -1, 'l'))
    letL += [Letter(o, c, 'l') for o, c in DL]
    EL = {s: rs(letL, bell(s[0], s[1], 0, 1), maxl) for s in SIGNS}
    # right half: probe = bit0, charge2 = bit1, carriers j+1..k
    letR = []
    for y in range(j + 1, k):
        for Q in ('X', 'Z'):
            letR.append(Letter([(bf[Q](y), 'X'), (bf[Q](y + 1), 'X')], -1, 'l'))
    letR.append(Letter([(0, Pp), (bf[Pp](j + 1), 'X')], -1, 'y'))
    for Q in ('X', 'Z'):
        letR.append(Letter([(1, Q), (bf[Q](k), 'X')], +1, 'l'))
    letR += [Letter(o, c, 'l') for o, c in DR]
    ER = {s: rs(letR, bell(s[0], s[1], 0, 1), maxl) for s in SIGNS}
    out = {"k": k, "j": j, "P": P, "Pp": Pp, "seed": seed, "maxl": maxl,
           "dirtyL_sites": dirtyL_sites, "dirtyR_sites": dirtyR_sites,
           "control": control, "DL": [[o, str(c)] for o, c in DL],
           "DR": [[o, str(c)] for o, c in DR]}
    mism = 0
    nonzero = 0
    for name in ('X', 'Z', 'XZ'):
        cw = fourier_negE(Ew, name)
        whole = [cw[(r, 1, 1)] for r in range(maxl + 1)]
        if P == Pp and name == P:
            cl = fourier_negE(EL, name)
            cr = fourier_negE(ER, name)
            pred = [2 * sum(cl[(i, 1, 0)] * cr[(r - i, 0, 1)] for i in range(r + 1))
                    for r in range(maxl + 1)]
        else:
            pred = [F(0)] * (maxl + 1)
        out[f"whole_{name}"] = [str(v) for v in whole]
        out[f"pred_{name}"] = [str(v) for v in pred]
        mism += sum(1 for a, b in zip(whole, pred) if a != b)
        nonzero += sum(1 for a in whole if a != 0)
    out["mismatches"] = mism
    out["nonzero_whole_coeffs"] = nonzero
    return out


def main():
    cases = []
    # main tests: buffer respected (dirty letters not on sites j-1, j, j+1)
    for seed in (1, 2, 3):
        for P, Pp in (('X', 'X'), ('Z', 'Z'), ('X', 'Z')):
            cases.append(run_case(4, 2, P, Pp, 6, seed, [0], [4]))
    # buffer violated but cut carrier untouched (dirty on sites j-1 and j+1)
    for seed in (4, 5):
        cases.append(run_case(4, 2, 'X', 'X', 6, seed, [0, 1], [3, 4]))
    # deeper orders (two beyond-leading dirty insertions on each side)
    cases.append(run_case(4, 2, 'X', 'X', 8, 7, [0], [4]))
    cases.append(run_case(4, 2, 'Z', 'Z', 8, 8, [0, 1], [3, 4]))
    # negative control: a letter on the cut carrier (covariant price shift of the cut X-carrier)
    ctrl = [(bx(2), 'Z')]
    cases.append(run_case(4, 2, 'X', 'X', 6, 6, [0], [4], control=ctrl))
    summary = [{"k": c["k"], "j": c["j"], "P": c["P"], "Pp": c["Pp"], "seed": c["seed"],
                "dirtyL": c["dirtyL_sites"], "dirtyR": c["dirtyR_sites"],
                "control": c["control"], "mismatches": c["mismatches"],
                "nonzero_whole_coeffs": c["nonzero_whole_coeffs"]} for c in cases]
    for s in summary[:-1]:
        assert s["mismatches"] == 0, s
    assert summary[-1]["mismatches"] > 0, "negative control failed to break the identity"
    report = {"summary": summary, "cases": cases, "agreement": True}
    with open("cut_identity.run.json", "w", encoding="utf-8") as fh:
        json.dump(report, fh, indent=1)
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()
