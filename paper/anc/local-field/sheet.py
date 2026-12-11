"""Physical 5 by 3 flat D sheet, two open corner stars and Bell indices.

First engine: sum computational-basis link matrix units, reconstruct bra on
the rectangular sheet by path integration and test all eight plaquettes.
Second engine: local character projection in explicit real matrices. All
complex values in the two paths are Gaussian integers, with no divisions.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
import json
import random

G = range(8)
SIGNS = list(product((1, -1), repeat=2))
vertices = list(product(range(5), range(3)))
edges = [((i, j), (i+di, j+dj)) for i, j in vertices
         for di, dj in [(1, 0), (0, 1)] if (i+di, j+dj) in vertices]


def mul(x, y):
    return x ^ y ^ (4 if x & 2 and y & 1 else 0)


def inv(x):
    return x ^ (4 if (x & 3) == 3 else 0)


def apply_spin(g, bit):
    return bit ^ (g & 1), (-1 if bool(g & 4) ^ bool(g & 2 and bit) else 1)


def bell(s, l, r):
    return (s[0] if l else 1) if (-1)**(l ^ r) == s[1] else 0


def spins(s, left, right):
    out = [0]*4
    for l, r in product(range(2), repeat=2):
        i, x = apply_spin(left, l)
        j, y = apply_spin(right, r)
        out[2*i+j] = x*y*bell(s, l, r)
    return out


def probe_char(g, p):
    return (-1)**(int(bool(p & 1 and g & 2)) + int(bool(p & 2 and g & 1)))


def get_link(links, v, w):
    return links[v, w] if (v, w) in links else inv(links[w, v])


def integrate(links):
    # Fix the common right constant at the middle of the front row.
    bra = {(2, 0): 0}
    for n in (1, 2):
        for x in (2-n, 2+n):
            a, b = (x, 0), (x+1 if x < 2 else x-1, 0)
            bra[a] = mul(get_link(links, a, b), bra[b])
    for x in range(5):
        for z in (1, 2):
            a, b = (x, z), (x, z-1)
            bra[a] = mul(get_link(links, a, b), bra[b])
    # One independent closure check per elementary square.
    if any(links[a, b] != mul(bra[a], inv(bra[b])) for a, b in edges):
        return None
    return bra


def options(terms):
    table = defaultdict(list)
    for a, b, c, d, matrix in terms:
        table[a, b].append((c, d, matrix))
    for endpoint, side, up in product(G, repeat=3):
        for change in table[mul(endpoint, inv(side)), mul(endpoint, inv(up))]:
            yield endpoint, side, up, change


def direct(left, right):
    moments = defaultdict(complex)
    rejected = accepted = 0
    for (l, a, b, L), (r, c, d, R) in product(options(left), options(right)):
        # Untested external potentials are free and have total measure one.
        ket = {(i, j): (3*i+5*j+2) % 8 for i, j in vertices}
        ket.update({(0, 0): l, (1, 0): a, (0, 1): b, (2, 0): 0,
                    (4, 0): r, (3, 0): c, (4, 1): d})
        links = {(v, w): mul(ket[v], inv(ket[w])) for v, w in edges}
        links[(0, 0), (1, 0)] = L[0]
        links[(0, 0), (0, 1)] = L[1]
        links[(3, 0), (4, 0)] = inv(R[0])
        links[(4, 0), (4, 1)] = R[1]
        bra = integrate(links)
        if bra is None:
            rejected += 1
            continue
        accepted += 1
        assert all(ket[v] == bra[v] for v in vertices if v not in ((0, 0), (4, 0)))
        # The opposite Bell pair at z=2 cancels by orthogonality.
        for s in SIGNS:
            before = spins(s, l, r)
            after = spins(s, bra[0, 0], bra[4, 0])
            val = sum(after[2*i+j]*L[2][2*i+k]*R[2][2*j+h]*before[2*k+h]
                      for i, j, k, h in product(range(2), repeat=4))
            if not val:
                continue
            for p, q in product(range(4), repeat=2):
                moments[p, q, s] += val*probe_char(a, p)*probe_char(c, q)
    return moments, accepted, rejected


# Independent matrix algebra. No encoded products or plaquette solver.
I, X, Z, XZ = (1,0,0,1), (0,1,1,0), (1,0,0,-1), (0,-1,1,0)
P = [I, X, Z, XZ]
rho = P + [tuple(-e for e in m) for m in P]


def trsp(A):
    return A[0], A[2], A[1], A[3]


def mm(A, D):
    a,b,c,d = A
    e,f,g,h = D
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def inner(A, D):
    return sum(a*b for a, b in zip(A, D))


def project(terms, p):
    total = 0
    for i, j, k, l, mat in terms:
        g = mm(rho[k], trsp(rho[i]))
        if mm(g, rho[j]) != rho[l]:
            continue
        phase = 1 if mm(P[p], rho[i]) == mm(rho[i], P[p]) else -1
        total += phase*inner(P[p], mm(trsp(g), mat))
    return total


def make_input(rng):
    # Physical link matrix units on both corner links with arbitrary
    # complex 2 by 2 matter blocks. Include mismatched link changes.
    result = []
    for idx in range(9):
        i, j, k = (rng.randrange(8) for _ in range(3))
        l = rho.index(mm(mm(rho[k], trsp(rho[i])), rho[j]))
        if idx in [1, 3, 6]:
            l ^= 1
        mat = tuple(complex(rng.randrange(-3, 4), rng.randrange(-3, 4)) for _ in range(4))
        result.append((i, j, k, l, mat))
    return result


def test():
    rng = random.Random(10242026)
    report = {"grid": [5,3], "plaquettes": 8, "networks": 0, "comparisons": 0,
              "accepted_bra_words": 0, "rejected_bra_words": 0,
              "nonzero_matching": [0]*4, "mixed_nonzero": 0}
    for _ in range(6):
        left, right = make_input(rng), make_input(rng)
        moments, yes, no = direct(left, right)
        assert yes == (8*6)**2 and no == (8*9)**2-yes
        report["accepted_bra_words"] += yes
        report["rejected_bra_words"] += no
        for p, q, s in product(range(4), range(4), SIGNS):
            actual = moments[p, q, s]
            # Direct denominator 2 * 8^6. Each projected half has
            # denominator 2 * 8^2. Ratio of the two conventions is 32.
            expected = 0 if p != q else (32*project(left,p)*project(right,q)
                                            * (1, s[0], s[1], s[0]*s[1])[p])
            assert actual == expected and abs(actual) < 2**45
            report["comparisons"] += 1
            if actual:
                if p == q:
                    report["nonzero_matching"][p] += 1
                else:
                    report["mixed_nonzero"] += 1
        report["networks"] += 1
    assert min(report["nonzero_matching"]) > 0 and not report["mixed_nonzero"]
    report["verified"] = True
    return report


if __name__ == "__main__":
    assert __debug__
    result = test()
    Path("sheet.run.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result))

