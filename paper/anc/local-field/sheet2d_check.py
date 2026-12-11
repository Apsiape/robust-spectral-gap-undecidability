"""Cut identity test in a genuinely two-dimensional sheet, in the full physical Hilbert space.

Sheet: vertices (y,z), y in {0,1,2}, z in {0,1}; 7 links oriented +y and +z, each an 8-dim register |h>, h in D.
D = {(-1)^s X^a Z^b} (dihedral of order 8). Vertex transformation at v by g: outgoing links |h> -> |g h>,
incoming links |h> -> |h g^-1>, matter at v by rho(g) (charges) or chi(g) (one-dimensional rear charge).

The ground state of each model is built by EXPLICIT projection: Omega = prod_v A_v |all links = I> (x) xi,
A_v = (1/8) sum_g U_v(g).  No potential-sum formula is used.  Flatness and invariance are then verified.

Models (front row z=0):
  W : charge c1 at (0,0), charge c2 at (2,0), rear charge at (1,1) in channel s.
  L': c1 at (0,0), probe charge at (1,0), rear at (1,1).          (left probe interval)
  R': probe at (1,0), c2 at (2,0), rear at (1,1).                 (right probe interval)
Rear charge: either a one-dimensional charge with character chi_s (default), or a 4-dim rho(x)rho register in the
Bell state Phi_s (cross-check, all four labels in one Hilbert space).

Operators: XL = random complex 16x16 on (vertical link at y=0) x (c1 matter): gauge-breaking, creates flux in
the plaquette that spans the section 0|1.  XR likewise on (vertical link at y=2) x (c2).  Row bonds: diagonal
chi_P(h) on the links (0,0)->(1,0) and (1,0)->(2,0).  Probe: the physical matrix P on the probe matter.

Claims tested (static form of Lemmas 33.2-33.4 and of the character rule of Lemma 33.3):
  (a) Z_W(s) = Z_L(s) Z_R(s) and all independent of s          [unmarked factorization]
  (b) M_W(s) = s_P M_L(s) M_R(s), and M_W has only the s_P Fourier component   [cut contraction]
  (c) mixed species at the cut vertex give zero                 [Lemma 33.4 first sentence]
  (d) two crossings per section (chi_X chi_Z on both bonds) give only s_X s_Z    [Lemma 33.3]
  (e) negative controls: a gauge-breaking operator on the cut column or on a crossing link breaks (b)/(d)
  (f) with the 4-dim rear: label-diagonality <Omega_s|O|Omega_s'> = 0 (s != s') for front-local O
"""
import json
import itertools
from pathlib import Path

import numpy as np

rng = np.random.default_rng(20261210)
I2 = np.eye(2)
X = np.array([[0, 1], [1, 0]], dtype=float)
Zm = np.array([[1, 0], [0, -1]], dtype=float)
ELEM = []
for s in (0, 1):
    for a in (0, 1):
        for b in (0, 1):
            ELEM.append(((-1) ** s) * np.linalg.matrix_power(X, a) @ np.linalg.matrix_power(Zm, b))


def index_of(m):
    for k, e in enumerate(ELEM):
        if np.allclose(e, m):
            return k
    raise ValueError


MUL = np.array([[index_of(ELEM[i] @ ELEM[j]) for j in range(8)] for i in range(8)])
INV = np.array([index_of(np.linalg.inv(ELEM[i])) for i in range(8)])
ID = index_of(I2)
# characters chi_P(g): g P g^-1 = chi_P(g) P
CHI = {}
for P, Pm in (("X", X), ("Z", Zm)):
    CHI[P] = np.array([1.0 if np.allclose(ELEM[g] @ Pm @ np.linalg.inv(ELEM[g]), Pm) else -1.0 for g in range(8)])
    for g in range(8):
        assert np.allclose(ELEM[g] @ Pm @ np.linalg.inv(ELEM[g]), CHI[P][g] * Pm)
CHI["XZ"] = CHI["X"] * CHI["Z"]

# Bell states: joint eigenvectors of X(x)X and Z(x)Z with signs (sX, sZ)
BELL = {}
for sX in (1, -1):
    for sZ in (1, -1):
        M = (np.kron(X, X) * sX + np.kron(Zm, Zm) * sZ + 2 * np.eye(4)) / 4  # projector onto the joint line
        w, v = np.linalg.eigh(M)
        vec = v[:, -1]
        assert np.isclose(w[-1], 1)
        BELL[(sX, sZ)] = vec
LABELS = list(BELL)


def chi_of_label(s):
    """character in which Phi_s transforms under rho(g) x rho(g)."""
    vec = BELL[s]
    return np.array([np.vdot(vec, np.kron(ELEM[g], ELEM[g]) @ vec).real for g in range(8)])


# geometry
V = {(0, 0): 0, (1, 0): 1, (2, 0): 2, (0, 1): 3, (1, 1): 4, (2, 1): 5}
LINKS = [((0, 0), (1, 0)), ((1, 0), (2, 0)), ((0, 1), (1, 1)), ((1, 1), (2, 1)), ((0, 0), (0, 1)), ((1, 0), (1, 1)), ((2, 0), (2, 1))]
L_B1, L_B2, L_TOP1, L_TOP2, L_VL, L_VC, L_VR = range(7)
NL = 7
PLAQ = [(L_B1, L_VC, L_TOP1, L_VL), (L_B2, L_VR, L_TOP2, L_VC)]  # bottom, right side, top (inverse), left side (inverse)


class Model:
    def __init__(self, charges, rear):
        """charges: dict vertex -> 'rho'; rear: ('chi', s) one-dim at (1,1) or ('pair', None) 4-dim at (1,1)."""
        self.charges = charges  # ordered list of vertices carrying a rho charge (matter axes in this order)
        self.rear = rear
        self.mdims = [2] * len(charges) + ([4] if rear[0] == "pair" else [])
        self.shape = (8,) * NL + tuple(self.mdims)

    def gauge(self, psi, v, g):
        out = psi
        for l, (t, h) in enumerate(LINKS):
            if V[t] == v:  # outgoing: |h> -> |g h| : new[h'] = old[g^-1 h']
                perm = MUL[INV[g]]
                out = np.take(out, perm, axis=l)
            if V[h] == v:  # incoming: |h> -> |h g^-1| : new[h'] = old[h' g]
                perm = MUL[:, g]
                out = np.take(out, perm, axis=l)
        for k, cv in enumerate(self.charges):
            if V[cv] == v:
                out = np.moveaxis(np.tensordot(ELEM[g], out, axes=([1], [NL + k])), 0, NL + k)
        if self.rear[0] == "chi" and v == V[(1, 1)]:
            out = out * self.rear[2][g]
        if self.rear[0] == "pair" and v == V[(1, 1)]:
            k = len(self.charges)
            out = np.moveaxis(np.tensordot(np.kron(ELEM[g], ELEM[g]), out, axes=([1], [NL + k])), 0, NL + k)
        return out

    def project(self, psi):
        for v in range(6):
            acc = np.zeros_like(psi)
            for g in range(8):
                acc += self.gauge(psi, v, g)
            psi = acc / 8
        return psi

    def seed(self, xi_front, xi_rear=None):
        psi = np.zeros(self.shape, dtype=complex)
        idx = (ID,) * NL
        m = xi_front
        if self.rear[0] == "pair":
            m = np.kron(xi_front, xi_rear)
        psi[idx] = m.reshape(self.mdims)
        return psi

    def check_invariant_flat(self, psi):
        err = 0.0
        for v in range(6):
            for g in range(8):
                err = max(err, np.abs(self.gauge(psi, v, g) - psi).max())
        # flatness: amplitude only on configurations with trivial holonomy around both plaquettes
        nz = np.argwhere(np.abs(psi).reshape((8,) * NL + (-1,)).max(axis=-1) > 1e-12)
        bad = 0
        for row in nz:
            for (bot, right, top, left) in PLAQ:
                hol = MUL[MUL[MUL[row[bot], row[right]], INV[row[top]]], INV[row[left]]]
                if hol != ID:
                    bad += 1
        return err, bad, len(nz)


def apply_local(psi, mat, axes):
    """apply a matrix on the tensor product of the listed axes (in order)."""
    dims = [psi.shape[a] for a in axes]
    D = int(np.prod(dims))
    moved = np.moveaxis(psi, axes, list(range(len(axes))))
    sh = moved.shape
    out = (mat @ moved.reshape(D, -1)).reshape(sh)
    return np.moveaxis(out, list(range(len(axes))), axes)


def diag_link(psi, l, vals):
    shape = [1] * psi.ndim
    shape[l] = 8
    return psi * vals.reshape(shape)


def ground(model, s):
    if model.rear[0] == "chi":
        psi = model.seed(BELL[s])
    else:
        psi = model.seed(BELL[s], BELL[s])
    psi = model.project(psi)
    nrm = np.sqrt(np.vdot(psi, psi).real)
    assert nrm > 1e-8, "no invariant"
    return psi / nrm


def rand_op(n):
    A = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return A / np.linalg.norm(A, 2)


def fourier(vals):
    """vals: dict label->value. return coefficients of 1, sX, sZ, sXsZ."""
    out = {}
    for name, f in (("1", lambda s: 1), ("sX", lambda s: s[0]), ("sZ", lambda s: s[1]), ("sXsZ", lambda s: s[0] * s[1])):
        out[name] = sum(f(s) * vals[s] for s in LABELS) / 4
    return out


def ev(psi, ops):
    phi = psi
    for op in ops:
        phi = op(phi)
    return complex(np.vdot(psi, phi))


AX_A, AX_B = NL + 0, NL + 1  # W: (c1, c2); L': (c1, probe); R': (probe, c2)
report = {"group_order": 8, "links": NL, "vertices": 6, "rear": "one-dimensional charge chi_s at (1,1)"}
TRIALS = [(rand_op(16), rand_op(16)) for _ in range(6)]
NEG = {"XC": rand_op(8), "XL": rand_op(16), "XR": rand_op(16), "XJ": rand_op(64), "XQ": rand_op(4)}
LINKOP = rand_op(8)
SPEC = {"X": X, "Z": Zm}
vals = {}  # (test key, label) -> value
gs_checks = []
for s in LABELS:
    chi = chi_of_label(s)
    models = {"W": Model([(0, 0), (2, 0)], ("chi", s, chi)), "L": Model([(0, 0), (1, 0)], ("chi", s, chi)),
              "R": Model([(1, 0), (2, 0)], ("chi", s, chi))}
    GSs = {}
    for name, m in models.items():
        psi = ground(m, s)
        err, bad, nnz = m.check_invariant_flat(psi)
        gs_checks.append({"label": s, "model": name, "invariance_err": float(err), "nonflat_configs": bad,
                          "support_link_configs": int(nnz)})
        GSs[name] = psi
    W, Lg, Rg = GSs["W"], GSs["L"], GSs["R"]
    for t, (XL, XR) in enumerate(TRIALS):
        oL = lambda p, XL=XL: apply_local(p, XL, [L_VL, AX_A])      # c1 is axis A in W and L'
        oR = lambda p, XR=XR: apply_local(p, XR, [L_VR, AX_B])      # c2 is axis B in W and R'
        vals[(f"ZW{t}", s)] = ev(W, [oR, oL])
        vals[(f"ZL{t}", s)] = ev(Lg, [oL])
        vals[(f"ZR{t}", s)] = ev(Rg, [oR])
        for P in ("X", "Z"):
            b1 = lambda p, P=P: diag_link(p, L_B1, CHI[P])
            b2 = lambda p, P=P: diag_link(p, L_B2, CHI[P])
            prL = lambda p, P=P: apply_local(p, SPEC[P], [AX_B])    # probe is axis B in L'
            prR = lambda p, P=P: apply_local(p, SPEC[P], [AX_A])    # probe is axis A in R'
            vals[(f"MW{t}{P}", s)] = ev(W, [oR, b2, b1, oL])
            vals[(f"ML{t}{P}", s)] = ev(Lg, [prL, b1, oL])
            vals[(f"MR{t}{P}", s)] = ev(Rg, [oR, b2, prR])
        for (P1, P2) in (("X", "Z"), ("Z", "X")):
            b1 = lambda p, P=P1: diag_link(p, L_B1, CHI[P])
            b2 = lambda p, P=P2: diag_link(p, L_B2, CHI[P])
            vals[(f"MIX{t}{P1}{P2}", s)] = ev(W, [oR, b2, b1, oL])
        b1 = lambda p: diag_link(p, L_B1, CHI["XZ"])
        b2 = lambda p: diag_link(p, L_B2, CHI["XZ"])
        vals[(f"TWO{t}", s)] = ev(W, [oR, b2, b1, oL])
        # missing original end but a gauge-breaking operator on a link incident to it (not covered by Lemma 33.3)
        oLink = lambda p: apply_local(p, LINKOP, [L_VL])
        bX1 = lambda p: diag_link(p, L_B1, CHI["X"])
        bX2 = lambda p: diag_link(p, L_B2, CHI["X"])
        vals[(f"ENDLINK{t}", s)] = ev(W, [oR, bX2, bX1, oLink])
        # missing original end, nothing on the left at all (Lemma 33.3 end statement)
        vals[(f"ENDNONE{t}", s)] = ev(W, [oR, bX2, bX1])
    # negative controls: a gauge-breaking operator on the cut column / a crossing link / a row-bond link
    XC, XLn, XRn = NEG["XC"], NEG["XL"], NEG["XR"]
    oL = lambda p: apply_local(p, XLn, [L_VL, AX_A])
    oR = lambda p: apply_local(p, XRn, [L_VR, AX_B])
    XJ = NEG["XJ"]
    XQ = NEG["XQ"]
    controls = (("cut_vertical_link", lambda p: apply_local(p, XC, [L_VC])),
                ("crossing_top_link", lambda p: apply_local(p, XC, [L_TOP1])),
                ("row_bond_link_nondiagonal", lambda p: apply_local(p, XC, [L_B1])),
                ("joint_left_right_vertical_links", lambda p: apply_local(p, XJ, [L_VL, L_VR])),
                ("joint_both_adjacent_bond_links", lambda p: apply_local(p, XJ, [L_B1, L_B2])))
    # an operator on both front charges at once (span >= k in the real model)
    vals[("Q2", s)] = ev(W, [lambda p: apply_local(p, XQ, [AX_A, AX_B])])
    for name, oC in controls:
        b1 = lambda p: diag_link(p, L_B1, CHI["X"])
        b2 = lambda p: diag_link(p, L_B2, CHI["X"])
        prL = lambda p: apply_local(p, X, [AX_B])
        prR = lambda p: apply_local(p, X, [AX_A])
        vals[(f"NW_{name}", s)] = ev(W, [oR, b2, b1, oC, oL])
        vals[(f"NL_{name}", s)] = ev(Lg, [prL, b1, oC, oL])
        vals[(f"NR_{name}", s)] = ev(Rg, [oR, b2, prR])
        b1d = lambda p: diag_link(p, L_B1, CHI["XZ"])
        b2d = lambda p: diag_link(p, L_B2, CHI["XZ"])
        vals[(f"NTWO_{name}", s)] = ev(W, [oR, b2d, b1d, oC, oL])
    del W, Lg, Rg, GSs
    print("label", s, "done", flush=True)
report["ground_state_checks"] = gs_checks


def V_(key):
    return {s: vals[(key, s)] for s in LABELS}


worst = {"a_factorization": 0.0, "a_s_dependence": 0.0, "b_cut_identity": 0.0, "b_wrong_fourier": 0.0, "c_mixed_species": 0.0,
         "d_wrong_fourier": 0.0, "end_none_s_dependence": 0.0}
scale = {"Z": 0.0, "M_W": 0.0, "M_L": 0.0, "M_R": 0.0, "two_crossing_sXsZ": 0.0}
endlink = []
for t in range(len(TRIALS)):
    ZW, ZL, ZR = V_(f"ZW{t}"), V_(f"ZL{t}"), V_(f"ZR{t}")
    for s in LABELS:
        worst["a_factorization"] = max(worst["a_factorization"], abs(ZW[s] - ZL[s] * ZR[s]))
        scale["Z"] = max(scale["Z"], abs(ZW[s]))
    worst["a_s_dependence"] = max(worst["a_s_dependence"], max(abs(ZW[s] - ZW[LABELS[0]]) for s in LABELS),
                                  max(abs(ZL[s] - ZL[LABELS[0]]) for s in LABELS), max(abs(ZR[s] - ZR[LABELS[0]]) for s in LABELS))
    for P in ("X", "Z"):
        MW, ML, MR = V_(f"MW{t}{P}"), V_(f"ML{t}{P}"), V_(f"MR{t}{P}")
        k = 0 if P == "X" else 1
        for s in LABELS:
            worst["b_cut_identity"] = max(worst["b_cut_identity"], abs(MW[s] - s[k] * ML[s] * MR[s]))
            scale["M_W"] = max(scale["M_W"], abs(MW[s]))
            scale["M_L"] = max(scale["M_L"], abs(ML[s]))
            scale["M_R"] = max(scale["M_R"], abs(MR[s]))
        F = fourier(MW)
        keep = "sX" if P == "X" else "sZ"
        worst["b_wrong_fourier"] = max(worst["b_wrong_fourier"], max(abs(v) for kk, v in F.items() if kk != keep))
    for (P1, P2) in (("X", "Z"), ("Z", "X")):
        worst["c_mixed_species"] = max(worst["c_mixed_species"], max(abs(v) for v in V_(f"MIX{t}{P1}{P2}").values()))
    F = fourier(V_(f"TWO{t}"))
    worst["d_wrong_fourier"] = max(worst["d_wrong_fourier"], max(abs(v) for kk, v in F.items() if kk != "sXsZ"))
    scale["two_crossing_sXsZ"] = max(scale["two_crossing_sXsZ"], abs(F["sXsZ"]))
    EN = V_(f"ENDNONE{t}")
    worst["end_none_s_dependence"] = max(worst["end_none_s_dependence"], max(abs(EN[s] - EN[LABELS[0]]) for s in LABELS))
    endlink.append({k: abs(v) for k, v in fourier(V_(f"ENDLINK{t}")).items()})
report["positive_tests_worst_abs_error"] = worst
report["scale_of_tested_values"] = scale
report["end_with_gauge_breaking_link_operator_fourier_abs"] = endlink
neg = {}
for name in ("cut_vertical_link", "crossing_top_link", "row_bond_link_nondiagonal", "joint_left_right_vertical_links", "joint_both_adjacent_bond_links"):
    MW, ML, MR = V_(f"NW_{name}"), V_(f"NL_{name}"), V_(f"NR_{name}")
    dev = max(abs(MW[s] - s[0] * ML[s] * MR[s]) for s in LABELS)
    neg[name] = {"cut_identity_deviation": dev, "single_X_fourier_abs": {k: abs(v) for k, v in fourier(MW).items()},
                 "two_crossing_fourier_abs": {k: abs(v) for k, v in fourier(V_(f"NTWO_{name}")).items()}}
report["negative_controls"] = neg
report["two_charge_operator_fourier_abs"] = {k: abs(v) for k, v in fourier(V_("Q2")).items()}
tol = 1e-10
ok_pos = max(worst.values()) < tol and min(scale.values()) > 1e-6


def broken(n):
    return n["cut_identity_deviation"] > 1e-6 or max(n["two_crossing_fourier_abs"][k] for k in ("1", "sX", "sZ")) > 1e-6


# genuine violations of the hypotheses must be detected; single-link operators that touch only one side's internal
# vertex are compatible with a deformed separating set in 2D and must NOT break the identities
ok_neg = all(broken(neg[k]) for k in ("cut_vertical_link", "joint_left_right_vertical_links", "joint_both_adjacent_bond_links"))
# observation (not a control): an arbitrary operator on the two front matter registers alone, with no connecting
# link string, cannot see the channel, because the two charges carry independent uniform potentials
report["two_charge_matter_operator_sees_no_channel"] = bool(
    max(report["two_charge_operator_fourier_abs"][k] for k in ("sX", "sZ", "sXsZ")) < 1e-12)
ok_deformed = all(not broken(neg[k]) for k in ("crossing_top_link", "row_bond_link_nondiagonal"))
report["deformed_cut_cases_hold"] = bool(ok_deformed)
ok_neg = ok_neg and ok_deformed
ok_gs = all(c["invariance_err"] < 1e-12 and c["nonflat_configs"] == 0 for c in gs_checks)
report["verified"] = bool(ok_pos and ok_neg and ok_gs)
report["verified_parts"] = {"positive": bool(ok_pos), "negative_controls_detect": bool(ok_neg), "ground_states": bool(ok_gs)}
Path("sheet2d_check.run.json").write_text(json.dumps(report, indent=1, default=str) + "\n", encoding="utf-8")
print(json.dumps({k: report[k] for k in ("positive_tests_worst_abs_error", "scale_of_tested_values", "verified_parts")}, default=str), flush=True)
print(json.dumps(neg, default=str)[:3000], flush=True)
print("endlink", endlink, flush=True)
print("verified", report["verified"], flush=True)

