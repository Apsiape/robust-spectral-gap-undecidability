"""Finite algebra audit: graded Lie block elimination versus resolvent moments.

There are two low states and three higher states, including a repeated
energy. All operations use exact modular arithmetic. The resolvent engine
keeps residues at the bare zero and never uses a generator.
"""
from itertools import product
from math import factorial
from pathlib import Path
import json

N = 5
E = (0, 0, 2, 2, 7)
ORDER = 9
MOD = 1000000007
ZERO = (0,) * (N * N)


def matrix(rule):
    return tuple(rule(i, j) % MOD for i, j in product(range(N), repeat=2))


def plus(a, b, factor=1):
    return tuple((v + factor * w) % MOD for v, w in zip(a, b))


def multiply(a, b):
    return matrix(lambda i, j: sum(a[i*N+k]*b[k*N+j] for k in range(N)))


def bracket(a, b):
    return plus(multiply(a, b), multiply(b, a), -1)


def add_poly(a, b, factor=1):
    return [plus(v, w, factor) for v, w in zip(a, b)]


def comm_poly(a, b):
    c = [ZERO] * (ORDER + 1)
    for i, left in enumerate(a):
        if left == ZERO:
            continue
        for j, right in enumerate(b[:ORDER-i+1]):
            if right != ZERO:
                c[i+j] = plus(c[i+j], bracket(left, right))
    return c


def solve_offdiag(a):
    def entry(i, j):
        if (E[i] == 0) == (E[j] == 0):
            return 0
        return -a[i*N+j] * pow(E[i]-E[j], -1, MOD)
    return matrix(entry)


def lie(v):
    h0 = [matrix(lambda i, j: E[i] if i == j else 0)] + [ZERO] * ORDER
    d = [ZERO] * (ORDER + 1)
    vpoly = [ZERO, v] + [ZERO] * (ORDER - 1)
    orders = []
    while any(term != ZERO for term in vpoly):
        orders.append(next(i for i, item in enumerate(vpoly) if item != ZERO))
        generator = [ZERO] * (ORDER + 1)
        # D starts in positive degree, so this fixed point stabilizes exactly.
        for _ in range(ORDER + 1):
            rhs = add_poly(vpoly, comm_poly(d, generator))
            generator = [solve_offdiag(term) for term in rhs]
        base = add_poly(h0, d)
        retained = add_poly(vpoly, comm_poly(base, generator))
        assert all(solve_offdiag(term) == ZERO for term in retained)
        term = add_poly(base, vpoly)
        result = term
        for j in range(1, ORDER + 1):
            term = comm_poly(term, generator)
            result = add_poly(result, term, pow(factorial(j), -1, MOD))
        d = add_poly(d, retained)
        vpoly = add_poly(result, add_poly(h0, d), -1)
    first = [(a[0] + a[N+1]) % MOD for a in d]
    second = [0] * (ORDER + 1)
    for n in range(ORDER + 1):
        for j in range(n+1):
            a, b = d[j], d[n-j]
            second[n] += sum(a[x*N+y] * b[y*N+x] for x, y in product(range(2), repeat=2))
        second[n] %= MOD
    return [first, second], orders


def resolvent(v):
    # Laurent coefficients of R0 (V R0)^n about z=0, R0=(z-H0)^(-1).
    # Terms above ORDER cannot return to a residue in the remaining steps.
    diag = []
    for energy in E:
        if energy == 0:
            diag.append({-1: 1})
        else:
            diag.append({j: -pow(energy, -j-1, MOD) for j in range(ORDER + 1)})
    current = [[dict(diag[i]) if i == j else {} for j in range(N)] for i in range(N)]
    answer = [[0], [0]]
    for n in range(1, ORDER + 1):
        nxt = [[{} for j in range(N)] for i in range(N)]
        for i, j in product(range(N), repeat=2):
            mixed = {}
            for k in range(N):
                for power, coeff in current[i][k].items():
                    mixed[power] = (mixed.get(power, 0) + coeff * v[k*N+j]) % MOD
            slot = nxt[i][j]
            for power, coeff in mixed.items():
                for offset, factor in diag[j].items():
                    degree = power + offset
                    if degree <= ORDER - n:
                        slot[degree] = (slot.get(degree, 0) + factor * coeff) % MOD
        for moment in (1, 2):
            answer[moment-1].append(sum(nxt[i][i].get(-1-moment, 0)
                                           for i in range(N)) % MOD)
        current = nxt
    return answer


def test(seed):
    def entry(i, j):
        a, b = sorted((i, j))
        return ((a+2)**2 * (b+seed) + seed**2 * (a+3) + 7*a*b) % 17 - 8
    v = matrix(entry)
    low, orders = lie(v)
    direct = resolvent(v)
    assert low == direct
    assert all(b >= 2*a for a, b in zip(orders, orders[1:]))
    return {"matrix_id": seed, "remainder_orders": orders, "trace_moments": low}


if __name__ == "__main__":
    cases = [test(i) for i in (1, 2, 5, 8, 12)]
    report = {"modulus": MOD, "through_degree": ORDER, "agreement": True, "cases": cases}
    Path("blocks.run.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("All block traces and squared traces agree for", len(cases), "matrices.")

