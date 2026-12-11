"""Exact D4 orbit checks using integer signed permutations and finite sums."""
import itertools
import json
from pathlib import Path


def matmul(a, b):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in (0, 1))
                 for i in (0, 1) for j in (0, 1))


def transpose(a):
    return (a[0], a[2], a[1], a[3])


I = (1, 0, 0, 1)
X = (0, 1, 1, 0)
Z = (1, 0, 0, -1)
BASIS = [I, X, Z, matmul(X, Z)]
GROUP = [tuple(sign*n for n in p) for p in BASIS for sign in (1, -1)]
INDICES = {a: i for i, a in enumerate(GROUP)}


def character(p, g):
    gp = matmul(g, p)
    pg = matmul(p, g)
    return sum(a*b for a, b in zip(gp, pg)) // 2


def rank_by_orbits(labels):
    # Each group pair permutes computational basis vectors with a sign.
    # Surviving signed orbits give one independent invariant each.
    states = list(itertools.product((0, 1), repeat=len(labels)))
    remaining = set(states)
    count = 0
    while remaining:
        word = min(remaining)
        orbit = set()
        for pair in itertools.product(GROUP, repeat=2):
            out, sign = [], 1
            for bit, side in zip(word, labels):
                op = pair[side]
                row = int(op[bit] == 0)
                sign *= op[2*row+bit]
                out.append(row)
            orbit.add((tuple(out), sign))
        remaining.difference_update(w for w, phase in orbit)
        if (word, -1) not in orbit:
            count += 1
    return count


def rank_by_trace(labels):
    total = 0
    for a, b in itertools.product(GROUP, repeat=2):
        total += (a[0]+a[3])**labels.count(0) * (b[0]+b[3])**labels.count(1)
    assert total % 64 == 0
    return total // 64


def matrix_unit_twirls():
    # A completely unrestricted operator on an end charge and its incident
    # link. For each matrix unit, compare raw potential sums with an
    # independent character projection in the end's two-dimensional space.
    passed = 0
    for left, right in itertools.product(GROUP, repeat=2):
        for index in range(4):
            op = tuple(int(i == index) for i in range(4))
            reduced = matmul(transpose(left), matmul(op, right))
            for p in BASIS:
                raw = [0]*4
                for outside in GROUP:
                    bra = matmul(left, outside)
                    ket = matmul(right, outside)
                    weight = character(p, outside)
                    term = matmul(transpose(bra), matmul(op, ket))
                    for j in range(4):
                        raw[j] += weight * term[j]
                projection = 4 * sum(a*b for a, b in zip(reduced, p))
                expected = [projection*x for x in p]
                assert raw == expected
                passed += 1
    return passed


def local_block(which, out_link, in_link):
    # All 16x16 matrix entries are populated, with no gauge restriction.
    r, s = INDICES[out_link], INDICES[in_link]
    return tuple(((r+3)*(s+5)*(a+2) + which*(s+1)**2 +
                  (r+which)**(a+1) + a**2) % 23 - 11 for a in range(4))


def exposed_kernel(which, ext):
    terms = [0]*4
    for old, new in itertools.product(GROUP, repeat=2):
        bra_link = matmul(new, transpose(ext))
        ket_link = matmul(old, transpose(ext))
        block = local_block(which, bra_link, ket_link)
        term = matmul(transpose(new), matmul(block, old))
        for j in range(4):
            terms[j] += term[j]
    return terms


def bell_value(left, right, pair):
    # Twice the matrix element on a normalized Bell state with coefficient
    # matrix pair/sqrt(2).
    return sum(pair[2*i+j] * left[2*i+k] * right[2*j+l] * pair[2*k+l]
               for i, j, k, l in itertools.product((0, 1), repeat=4))


def cut_network():
    # Sum all exterior frames, with a character path on either side of
    # the bridge. The second computation uses two independent probes.
    lhs = {g: exposed_kernel(1, g) for g in GROUP}
    rhs = {g: exposed_kernel(3, g) for g in GROUP}
    checks = 0
    for p, q, pair in itertools.product(BASIS, repeat=3):
        direct = 0
        for a, b, c in itertools.product(GROUP, repeat=3):
            path = character(p, matmul(a, transpose(b))) * character(q, matmul(b, transpose(c)))
            direct += path * bell_value(lhs[a], rhs[c], pair)
        probe_l = sum(character(p, g) * bell_value(lhs[g], p, I) for g in GROUP)
        probe_r = sum(character(q, g) * bell_value(q, rhs[g], I) for g in GROUP)
        predicted = 8 * probe_l * probe_r * bell_value(p, q, pair) if p == q else 0
        # The unnormalized Bell vectors have squared norm two.
        assert 4*direct == predicted, (p, q, pair, direct, predicted)
        checks += 1
    return checks


if __name__ == "__main__":
    ranks = {}
    for labels in itertools.product((0, 1), repeat=4):
        ranks[labels] = rank_by_orbits(labels)
        assert ranks[labels] == rank_by_trace(labels)
    assert ranks[0, 0, 0, 0] == 4 and ranks[0, 0, 1, 1] == 1
    report = {"four_charge_assignments": len(ranks),
              "matched_rank": ranks[0, 0, 0, 0], "unmatched_rank": ranks[0, 0, 1, 1],
              "unrestricted_matrix_unit_tests": matrix_unit_twirls(),
              "cut_network_tests": cut_network(), "agreement": True}
    Path("fusion.run.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report))

