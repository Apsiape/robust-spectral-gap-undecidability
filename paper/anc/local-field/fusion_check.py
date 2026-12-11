"""Independent check of the D-charge facts used in the sheet calculation.

D = {+-I, +-X, +-Z, +-XZ} (real 2x2), rho its defining rep.  Checks, all by
explicit linear algebra (numpy, exact small integers, ranks via SVD):
 1. invariant dimension of four charges: same factor (frame 0) = 4, split 2+2 (frame 1) = 1;
 2. rho x rho = four distinct one-dimensional characters, labelled by the joint
    signs of X x X and Z x Z; the trivial one is the Bell line (+,+);
 3. frame-0 invariants are Bell_a (front) x Bell_a (rear); ANY operator on the
    front pair (gauge-breaking included) compresses diagonally in the channel a;
 4. a single charge has reduced state I/2 in every invariant vector and every
    transition (scalar compression of one-charge operators);
 5. a one-charge matrix M with rho(g)^T M rho(g) = chi_P(g) M for all g is c*P
    (and c*I for the trivial character).
"""
import itertools
import json
import numpy as np

I2 = np.eye(2)
X = np.array([[0., 1.], [1., 0.]])
Z = np.array([[1., 0.], [0., -1.]])
XZ = X @ Z
GROUP = [s * m for m in (I2, X, Z, XZ) for s in (1, -1)]


def chi(P, g):
    lhs = g @ P @ g.T
    c = np.sum(lhs * P) / np.sum(P * P)
    assert np.allclose(lhs, c * P)
    return int(round(c))


def kron(*ms):
    out = np.array([[1.]])
    for m in ms:
        out = np.kron(out, m)
    return out


def rank(M):
    return int(np.sum(np.linalg.svd(M, compute_uv=False) > 1e-9))


def projector(factors):
    """Charges with factor labels; D x D acts, label f picks component f."""
    n = len(factors)
    P = np.zeros((2 ** n, 2 ** n))
    for g1, g2 in itertools.product(GROUP, repeat=2):
        P += kron(*[(g1 if f == 0 else g2) for f in factors])
    return P / 64


def main():
    rep = {}
    # 1
    rep["frame0_rank"] = rank(projector([0, 0, 0, 0]))
    rep["frame1_rank"] = rank(projector([0, 0, 1, 1]))
    all_ranks = {str(f): rank(projector(list(f))) for f in itertools.product((0, 1), repeat=4)}
    rep["all_assignments"] = all_ranks
    assert rep["frame0_rank"] == 4 and rep["frame1_rank"] == 1
    # 2
    lines = {}
    for sx, sz in itertools.product((1, -1), repeat=2):
        if sz == 1:
            v = np.array([1., 0., 0., sx]) / np.sqrt(2)
        else:
            v = np.array([0., 1., sx, 0.]) / np.sqrt(2)
        assert np.allclose(kron(X, X) @ v, sx * v) and np.allclose(kron(Z, Z) @ v, sz * v)
        ch = []
        for g in GROUP:
            w = kron(g, g) @ v
            c = float(v @ w)
            assert np.allclose(w, c * v)
            ch.append(int(round(c)))
        lines[(sx, sz)] = (v, tuple(ch))
    chars = [lines[s][1] for s in lines]
    assert len(set(chars)) == 4
    assert lines[(1, 1)][1] == tuple([1] * 8)
    rep["characters_by_sign"] = {str(s): lines[s][1] for s in lines}
    # 3
    inv = {s: np.kron(lines[s][0], lines[s][0]) for s in lines}
    P0 = projector([0, 0, 0, 0])
    for s, v in inv.items():
        assert np.allclose(P0 @ v, v)
    rng = np.random.default_rng(7)
    worst_offdiag = 0.0
    for _ in range(200):
        O = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        Ofull = np.kron(O, np.eye(4))
        for s, t in itertools.product(lines, repeat=2):
            val = np.conj(inv[s]) @ Ofull @ inv[t]
            if s != t:
                worst_offdiag = max(worst_offdiag, abs(val))
            else:
                assert np.isclose(val, np.conj(lines[s][0]) @ O @ lines[s][0])
    assert worst_offdiag < 1e-12
    rep["front_pair_compression_offdiag_max"] = worst_offdiag
    # 4
    worst = 0.0
    for _ in range(200):
        O = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        for pos in range(4):
            ops = [np.eye(2)] * 4
            ops[pos] = O
            Of = kron(*ops)
            for s, t in itertools.product(lines, repeat=2):
                val = np.conj(inv[s]) @ Of @ inv[t]
                target = np.trace(O) / 2 if s == t else 0
                worst = max(worst, abs(val - target))
    assert worst < 1e-12
    rep["single_charge_compression_error"] = worst
    # 5
    sol = {}
    for name, P in (("I", I2), ("X", X), ("Z", Z), ("XZ", XZ)):
        rows = []
        for g in GROUP:
            c = chi(P, g)
            # linear map M -> g^T M g - c M on vec(M)
            L = np.kron(g.T, g.T) - c * np.eye(4)   # acts on row-major vec: (g^T M g) = kron(g^T, g^T) vec(M)
            rows.append(L)
        A = np.vstack(rows)
        u, sv, vt = np.linalg.svd(A)
        null = vt[np.sum(sv > 1e-9):]
        assert null.shape[0] == 1
        M = null[0].reshape(2, 2)
        M = M / M.flat[np.argmax(abs(M))]
        Pn = P / P.flat[np.argmax(abs(P))]
        assert np.allclose(M, Pn) or np.allclose(M, -Pn)
        sol[name] = "1-dimensional, spanned by " + name
    rep["covariant_one_charge_matrices"] = sol
    rep["agreement"] = True
    with open("fusion_check.run.json", "w", encoding="utf-8") as fh:
        json.dump(rep, fh, indent=1)
    print(json.dumps(rep, indent=1))


if __name__ == "__main__":
    main()
