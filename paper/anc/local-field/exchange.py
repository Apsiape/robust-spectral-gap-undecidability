"""Two finite engines for the bare channels and the marked transmission rule.

A uses both charge spins explicitly, with a fixed Bell vector and the
Rayleigh eigenvector recursion. B eliminates them algebraically, enumerates
first returns, then solves the formal Schur-complement equation. Arithmetic
is in prime fields. Conjugate carrier phases are encoded using a square
root of -1. No floating point eigensolver or random tests are used.
"""
from collections import defaultdict
from pathlib import Path
import itertools
import json


SIGNS = list(itertools.product((1, -1), repeat=2))


def add(store, key, value, prime):
    store[key] = (store[key] + value) % prime


def site_energy(mask, first, last, dirty):
    total = mask.bit_count()
    if dirty:
        for j in (0, 4):
            if first <= j <= last:
                total += (1 + j) * ((mask >> (2*j)) & 1)
                total += 2 * ((mask >> (2*j + 1)) & 1)
    return total


def physical_moves(state, first, last, dirty, imag):
    mask, left, right = state
    for color in (0, 1):
        for j in range(first, last):
            mark = int(dirty and j in (1, 2))
            at_left = dirty and first == 2 and j == 2
            at_right = dirty and last == 2 and j == 1
            updated = mask
            a, b, amp = left, right, -1
            if at_left:
                if color == 0:
                    a ^= 1
                elif a:
                    amp *= -1
            else:
                updated ^= 1 << (2*j + color)
            if at_right:
                if color == 0:
                    b ^= 1
                elif b:
                    amp *= -1
            else:
                updated ^= 1 << (2*(j+1) + color)
            yield (updated, a, b), mark, amp
        for j, end in ((first, -1), (last, 1)):
            if dirty and j == 2:
                continue
            bit = 1 << (2*j + color)
            a, b = left, right
            amp = end
            if color == 0:
                a ^= int(j == first)
                b ^= int(j == last)
            elif (a if j == first else b):
                amp *= -1
            if dirty:
                amp *= 3 + end + color + imag * (1 if not mask & bit else -1)
            yield (mask ^ bit, a, b), 0, amp
    if dirty:
        # An extra diagonal letter at either physical end.
        penalty = 0
        for j in (0, 4):
            if first <= j <= last:
                bits = (mask >> (2*j)) & 3
                penalty += (0, 2, -1, 3)[bits]
        if penalty:
            yield state, 0, penalty


def explicit(first, last, signs, order, marks, dirty, prime, imag):
    x, z = signs
    b = int(z < 0)
    start = (0, 0, b)
    partner = (0, 1, 1-b)
    psi = [{(start, 0): 1, (partner, 0): x}]
    energy = [dict()]
    moves, inverses = {}, {}
    for n in range(1, order + 1):
        rhs = defaultdict(int)
        for (state, power), value in psi[-1].items():
            if state not in moves:
                moves[state] = list(physical_moves(state, first, last, dirty, imag))
            for dest, extra, amplitude in moves[state]:
                if power + extra <= marks:
                    add(rhs, (dest, power + extra), value * amplitude, prime)
        coeff = {a: rhs.get((start, a), 0) for a in range(marks + 1)}
        for (state, a), value in list(rhs.items()):
            if state[0] == 0:
                expected = coeff[a] * (1 if state == start else x if state == partner else 0)
                assert (value - expected) % prime == 0
        energy.append({a: v for a, v in coeff.items() if v})
        for i in range(1, n):
            for p, weight in energy[i].items():
                for (state, old), value in psi[n-i].items():
                    if p + old <= marks:
                        add(rhs, (state, p+old), -weight * value, prime)
        step = {}
        for (state, power), value in rhs.items():
            if state[0] and value:
                cost = site_energy(state[0], first, last, dirty)
                if cost not in inverses:
                    inverses[cost] = pow(-cost, -1, prime)
                step[state, power] = value * inverses[cost] % prime
        psi.append(step)
    return energy


def reduced_edges(word, lo, hi, dirty, imaginary, sx, sz):
    # Local packet 0,1,2,3 encodes occupied X and Z carriers. The
    # transformed left charge basis is X^u Z^v applied to the Bell line.
    u = sum(n & 1 for n in word) % 2
    v = sum(n >> 1 for n in word) % 2
    for bit in (1, 2):
        left_amp = 1 if bit == 1 or u == 0 else -1
        right_amp = sx * (-1)**v if bit == 1 else sz
        for k in range(lo, hi):
            out = list(word)
            factor = -1
            for j in (k, k+1):
                if dirty and j == 2 and j in (lo, hi):
                    factor *= left_amp if j == lo else right_amp
                else:
                    out[j-lo] ^= bit
            yield tuple(out), int(dirty and k in (1, 2)), factor
        for loc, matrix, direction in ((0, left_amp, -1), (hi-lo, right_amp, 1)):
            if dirty and lo + loc == 2:
                continue
            out = list(word)
            out[loc] ^= bit
            factor = matrix * direction
            if dirty:
                phase = -imaginary if word[loc] & bit else imaginary
                factor *= 2 + direction + bit + phase
            yield tuple(out), 0, factor
    if dirty:
        value = sum({0: 0, 1: 2, 2: -1, 3: 3}[word[j-lo]]
                    for j in (0, 4) if lo <= j <= hi)
        if value:
            yield word, 0, value


def first_returns(lo, hi, signs, order, marks, dirty, prime, imag):
    # Coefficients of t^r z^s lambda^j in the first-return self energy.
    # z is the spectral argument; a z step stays at an excited vertex.
    origin = (0,) * (hi-lo+1)
    layers = [defaultdict(int) for _ in range(order + 1)]
    layers[0][origin, 0, 0] = 1
    walk = defaultdict(int)
    cached = {}
    for degree in range(order):
        for (word, powers_z, powers_mark), value in layers[degree].items():
            if not value:
                continue
            if word not in cached:
                cached[word] = list(reduced_edges(word, lo, hi, dirty, imag, *signs))
            if word != origin:
                cost = 0
                for j, packet in enumerate(word, lo):
                    weights = (2+j, 3) if dirty and j in (0, 4) else (1, 1)
                    cost += weights[0] * (packet % 2) + weights[1] * (packet // 2)
                value = value * pow(-cost, -1, prime) % prime
                if degree + 2 < order:
                    add(layers[degree + 2], (word, powers_z + 1, powers_mark), -value, prime)
            for dest, flag, amplitude in cached[word]:
                q = powers_mark + flag
                if q > marks:
                    continue
                if dest == origin:
                    key = (degree + 1 - 2*powers_z, powers_z, q)
                    add(walk, key, value * amplitude, prime)
                else:
                    add(layers[degree + 1], (dest, powers_z, q), value * amplitude, prime)
    series = {}
    for _ in range(order // 2 + 1):
        powers = [{(0, 0): 1}]
        for _ in range(order // 2):
            nxt = defaultdict(int)
            for (r, a), c in powers[-1].items():
                for (s, b), d in series.items():
                    if r+s <= order and a+b <= marks:
                        add(nxt, (r+s, a+b), c*d, prime)
            powers.append(nxt)
        update = defaultdict(int)
        for (r, s, q), cost in walk.items():
            for (n, b), value in powers[s].items():
                if r+n <= order and q+b <= marks:
                    add(update, (r+n, q+b), cost*value, prime)
        series = {key: value for key, value in update.items() if value}
    result = [{} for _ in range(order + 1)]
    for (n, b), value in series.items():
        result[n][b] = value
    return result


def fourier(lo, hi, order, marks, dirty, prime, imag):
    energies = {}
    for signs in SIGNS:
        a = explicit(lo, hi, signs, order, marks, dirty, prime, imag)
        b = first_returns(lo, hi, signs, order, marks, dirty, prime, imag)
        assert a == b, (lo, hi, signs, a, b)
        energies[signs] = a
    out = {}
    for name, factor in (("X", lambda a, b: a), ("Z", lambda a, b: b),
                         ("XZ", lambda a, b: a*b)):
        out[name] = [sum(factor(*s) * energies[s][n].get(marks, 0)
                         for s in SIGNS) * pow(4, -1, prime) % prime
                     for n in range(order + 1)]
    return out


def check(prime):
    imag = pow(3, (prime-1)//4, prime)
    assert imag * imag % prime == prime - 1
    leading = {}
    for k in range(1, 5):
        f = fourier(0, k, k+3, 0, False, prime, imag)
        for letter in ("X", "Z"):
            assert not any(f[letter][:k+2])
            assert f[letter][k+2] == 2**(k+1)
        assert not any(f["XZ"][:k+2])
        leading[k] = f["X"][k+2]
    n = 10
    whole = fourier(0, 4, n, 2, True, prime, imag)
    left = fourier(0, 2, n, 1, True, prime, imag)
    right = fourier(2, 4, n, 1, True, prime, imag)
    for char in ("X", "Z"):
        for r in range(n+1):
            product = sum(left[char][i] * right[char][r-i] for i in range(r+1))
            assert (whole[char][r] + 2 * product) % prime == 0
        assert any(whole[char])
    assert not any(whole["XZ"])
    return {"leading": leading, "marked_second_power": whole,
            "cut_identity_through": n, "all_energy_coefficients_agree": True}


if __name__ == "__main__":
    results = {p: check(p) for p in (998244353, 1004535809)}
    Path("exchange.run.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results))

