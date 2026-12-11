"""Independent integer checks of the stationary-address arithmetic (the address construction).

Written from the printed formulas only (closed forms, no loop simulation of the
register machine):
 A. Section 30.3: r_i, b_i, B_i, l_i, d_i = 7^{l_i}; singleton bins; the scan
    start lands below b_i and above b_{i+1}; exact saturation exponents; the
    only cross-list arithmetic progressions of the three lists (B_i+j) d_i are
    the intended ones; the projected point (B_i d_i, d_i) has stationary
    second coordinate d_i (checked across many M).
 B. Section 30.4: every T in the two congruence classes gives v_5(2^T-1)=l,
    7 does not divide 2^T-1, v_7(2^T-2)=l, 5 does not divide 2^T-2.
 C. Section 30.4 minus projection: scaled-down analogue of a_i = D_i 2^l with
    successive ratio >= 2^10 and k_i << a_i; only intended progressions.
 D. Section 30.2 Hamming inequality 3h <= 2w + f + e on a small face, all
    occupancy words, printed-list errors e <= 2, overflow given a free drain.
"""
import itertools
import json
import random

Q, p, P = 11, 7, 22


def floor_log(base, x):
    """largest l with base^l <= x (x >= 1)."""
    l, v = 0, 1
    while v * base <= x:
        v *= base
        l += 1
    return l


def lists_for(M):
    rows = []
    i = 1
    while True:
        # r_i = 1 + P*floor((M/Q^{16i} - 1)/P); use exact rational floor
        num = M - Q ** (16 * i)
        if num < 0:
            break
        c = num // (P * Q ** (16 * i))   # floor((M/Q^{16i} - 1)/P)
        if c <= 0:
            break
        r = 1 + P * c
        assert r * Q ** (16 * i) <= M < (r + P) * Q ** (16 * i) and r + P <= 2 * r
        b = (M - Q ** i) // (P * Q ** i)  # floor((M/Q^i - 1)/P)
        B = 1 + P * b
        # scan start from compressed u' = r Q^{15 i}
        u = r * Q ** (15 * i)
        assert u * Q ** i <= M < 2 * u * Q ** i
        start = (u - 1) // P
        b_next = (M - Q ** (i + 1)) // (P * Q ** (i + 1))
        assert b_next < start <= b, (i, b_next, start, b)
        l = floor_log(p, Q ** i)
        assert p ** l != Q ** i
        d = p ** l
        for j in range(3):
            # saturation exponent of (B+j) by 7 under cap M is exactly l
            assert (B + j) * d <= M < (B + j) * d * p, (M, i, j)
        rows.append((i, B, d))
        i += 1
    return rows


def progressions(L0, L1, L2):
    s2 = set(L2)
    out = set()
    for x0 in L0:
        for x1 in L1:
            if 2 * x1 - x0 in s2:
                out.add((x0, x1, 2 * x1 - x0))
    return out


def part_a():
    rng = random.Random(11)
    Ms = []
    for s in range(1, 9):
        base = (P + 1) * Q ** (16 * s)
        Ms += [base + off for off in (0, 1, 7, Q ** (s + 3), base // 3)]
    Ms += [rng.randrange(10 ** 40, 10 ** 140) for _ in range(30)]
    stats = {"M_values": len(Ms), "rows_total": 0, "max_rows": 0}
    stationary = {}
    for M in Ms:
        rows = lists_for(M)
        if not rows:
            continue
        L = [[(B + j) * d for (_, B, d) in rows] for j in range(3)]
        for lst in L:
            assert len(set(lst)) == len(lst)
        intended = {tuple((B + j) * d for j in range(3)) for (_, B, d) in rows}
        found = progressions(*L)
        assert found == intended, (M, found ^ intended)
        for (i, B, d) in rows:
            stationary.setdefault(i, set()).add(d)
        stats["rows_total"] += len(rows)
        stats["max_rows"] = max(stats["max_rows"], len(rows))
    assert all(len(v) == 1 for v in stationary.values())
    stats["stationary_d_by_i"] = {i: next(iter(v)) for i, v in sorted(stationary.items())}
    return stats


def vp(n, q):
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


def part_b():
    out = []
    for l in range(1, 9):
        m1, m2 = 4 * 5 ** l, 3 * 7 ** l
        r1, r2 = 4 * 5 ** (l - 1), 1 + 3 * 7 ** (l - 1)
        sols = [T for T in range(r1, r1 + m1 * m2 + 1, m1) if T % m2 == r2 % m2][:1]
        T0 = sols[0]
        for step in range(4):
            T = T0 + step * m1 * m2
            # valuations via modular exponentiation at sufficiently high prime powers
            assert pow(2, T, 5 ** l) == 1 and pow(2, T, 5 ** (l + 1)) != 1
            assert pow(2, T, 7) != 1
            assert pow(2, T - 1, 7 ** l) == 1 and pow(2, T - 1, 7 ** (l + 1)) != 1
            assert pow(2, T - 1, 5) != 1
            if T < 3000:
                D = 2 ** T
                assert vp(D - 1, 5) == l and (D - 1) % 7 != 0
                assert vp(D - 2, 7) == l and (D - 2) % 5 != 0
                # the exchange chains of the station list
                a = (D - 1) // 5 ** l * 7 ** l
                a = a // 7 ** l * 10 ** l if vp(a, 7) == l else None
                assert a == (D - 1) * 2 ** l
                c = (D - 2) // 7 ** l * 5 ** l
                assert vp(c, 5) == l
                c = c // 5 ** l * 14 ** l
                assert c == (D - 2) * 2 ** l
        out.append({"l": l, "least_T": T0})
    return out


def part_c():
    rng = random.Random(5)
    trials = 0
    for _ in range(300):
        n = rng.randint(2, 6)
        a, ks = [], []
        cur = rng.randint(2 ** 12, 2 ** 14)
        for _ in range(n):
            k = 2 ** rng.randint(0, 3)
            a.append(cur * k)   # a_i = D_i 2^l with D_i = cur
            ks.append(k)
            cur = cur * 2 ** rng.randint(10, 14) + rng.randint(0, 3)
        L = [[ai - j * ki for ai, ki in zip(a, ks)] for j in range(3)]
        intended = {(ai, ai - ki, ai - 2 * ki) for ai, ki in zip(a, ks)}
        assert progressions(*L) == intended
        trials += 1
    return {"random_configurations": trials}


def part_d():
    X, Y = 5, 3
    targets = [(0, 1), (3, 2)]
    pts = list(itertools.product(range(X), range(Y)))
    rng_cols = X + 2 * (Y - 1)
    ideal = [set(a + j * k for a, k in targets) for j in range(3)]
    # instance sanity: intended entries injective, only intended progressions
    for j in range(3):
        assert len(ideal[j]) == len(targets)
    occ_lists = [[a + j * k for a, k in targets] for j in range(3)]
    assert progressions(*occ_lists) == {tuple(a + j * k for j in range(3)) for a, k in targets}
    slots = [(j, c) for j in range(3) for c in range(rng_cols)]
    err_patterns = [()] + [(s,) for s in slots] + list(itertools.combinations(slots, 2))
    rng = random.Random(3)
    err_patterns = err_patterns[:1 + len(slots)] + rng.sample(err_patterns[1 + len(slots):], 150)
    checked = 0
    min_slack = None
    tset = set(targets)
    for mask in range(1 << len(pts)):
        occ = [pts[i] for i in range(len(pts)) if mask >> i & 1]
        oset = set(occ)
        h = len(tset - oset)
        w = len(oset - tset)
        par = [[0] * rng_cols for _ in range(3)]
        for x, y in occ:
            for j in range(3):
                c = x + j * y
                if c < rng_cols:
                    par[j][c] ^= 1
        mism = {(j, c): par[j][c] != (1 if c in ideal[j] else 0)
                for j in range(3) for c in range(rng_cols)}
        f0 = sum(mism.values())
        for errs in err_patterns:
            e = len(errs)
            # flipping a printed entry toggles that slot's comparison outcome
            f = f0 + sum(-1 if mism[s] else 1 for s in errs)
            assert 3 * h <= 2 * w + f + e, (occ, errs, h, w, f, e)
            lhs = w - h + 16 * f
            assert 3 * lhs >= w + 47 * f - e
            slack = 2 * w + f + e - 3 * h
            min_slack = slack if min_slack is None else min(min_slack, slack)
            checked += 1
    return {"face": [X, Y], "targets": targets, "pairs_checked": checked, "min_slack": min_slack}


def main():
    rep = {"A_section_2_3": part_a(), "B_section_2_4_congruences": part_b(),
           "C_minus_projection": part_c(), "D_section_2_2_hamming": part_d(), "agreement": True}
    with open("arith_check.run.json", "w", encoding="utf-8") as fh:
        json.dump(rep, fh, indent=1, default=str)
    print(json.dumps(rep, indent=1, default=str)[:3000])


if __name__ == "__main__":
    main()
