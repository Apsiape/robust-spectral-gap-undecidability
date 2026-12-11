"""Independent integer tests of the station source and parity pricing."""
import itertools
import json
from pathlib import Path

Q, P, BASE = 11, 22, 7


def saturation(value, multiplier, cap):
    assert value > 0
    count = 0
    while value <= cap // multiplier:
        value *= multiplier
        count += 1
    return value, count


def strip_and_exchange(value, old, new):
    while value % old == 0:
        value = value // old * new
    return value


def count_parity(cap, column, step):
    raw = 1 + P * column
    if raw > cap:
        return 0
    end, power = saturation(raw, Q**step, cap)
    assert strip_and_exchange(end, Q, 1) == raw
    return power % 2


def bin_test(cap, column, step):
    return count_parity(cap, column, step) ^ count_parity(cap, column + 1, step)


def route(cap):
    # Find all parity-change positions using monotonicity of the unmodded count.
    _, count = saturation(1 + P, Q**16, cap)
    triples = []
    for threshold in range(1, count + 1):
        left, right = 1, cap
        while right - left > 1:
            mid = (left + right) // 2
            if saturation(1 + P * mid, Q**16, cap)[1] >= threshold:
                left = mid
            else:
                right = mid
        assert bin_test(cap, left, 16)
        raw, _ = saturation(1 + P * left, Q**16, cap)
        compressed = strip_and_exchange(strip_and_exchange(raw, Q**16, 2), 2, Q**15)
        start = (compressed - 1) // P
        # Skip an arbitrarily long run of empty bins by bisecting the monotone count.
        levels = saturation(1 + P * start, Q, cap)[1]
        lo, hi = start, cap
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if saturation(1 + P * mid, Q, cap)[1] >= levels:
                lo = mid
            else:
                hi = mid
        assert bin_test(cap, lo, 1)
        row = tuple(saturation(1 + P * lo + j, BASE, cap)[0] for j in range(3))
        triples.append(row)
    return triples


def definition(cap):
    rows = []
    divisor = Q
    power = 1
    while divisor**16 * (P + 1) <= cap:
        while power * BASE < divisor:
            power *= BASE
        column = (cap - divisor) // (P * divisor)
        rows.append(tuple((1 + P * column + j) * power for j in range(3)))
        divisor *= Q
    return rows


def projected_points(rows):
    first, middle, last = (set(col) for col in zip(*rows))
    return {(x, y - x) for x in first for y in middle if 2 * y - x in last}


def expected_points(rows):
    return {(x, (z - x) // 2) for x, y, z in rows}


def arithmetic():
    tests = []
    for size in (1, 2, 3, 5, 8, 12, 20, 31):
        for offset in (-1, 0, 1, 193, Q**(size + 1)):
            cap = (1 + P) * Q**(16 * size) + offset
            lhs = route(cap)
            rhs = definition(cap)
            assert lhs == rhs
            if lhs:
                assert projected_points(lhs) == expected_points(rhs)
            tests.append(len(lhs))
    return {"sizes": len(tests), "rows": sum(tests), "largest": max(tests)}


def congruences():
    # Solve by incremental stepping for small exponents, then compare to CRT
    # and the valuation formula without constructing the enormous powers.
    answers = []
    last = 0
    for ell in range(1, 7):
        lower = max(1000 * 2**ell, last + 100)
        step = 4 * 5**ell
        trial = 4 * 5**(ell - 1)
        while trial <= lower or (trial - 1) % (3 * 7**ell) != 3 * 7**(ell - 1):
            trial += step
        modulus = 3 * 7**ell
        a, b = 4 * 5**(ell - 1), 1 + 3 * 7**(ell - 1)
        direct = a + step * ((b - a) * pow(step, -1, modulus) % modulus)
        direct += ((lower - direct) // (step * modulus) + 1) * step * modulus
        assert trial == direct
        for off, q, temp in [(1, 5, 7), (2, 7, 5)]:
            assert pow(2, trial, q**ell) == off
            assert pow(2, trial, q**(ell + 1)) != off
            assert pow(2, trial, temp) != off
            # Integer exchange on an independent representative of this residue class.
            modulus2 = q**(ell + 1) * temp
            word = pow(2, trial, modulus2) - off + modulus2
            actual = strip_and_exchange(strip_and_exchange(word, q, temp), temp, 2 * q)
            assert actual == word * 2**ell
        answers.append(trial)
        last = trial
    return answers


def parity_graph():
    # Enumerate a small face with a true pair of progression triples.
    points = list(itertools.product(range(4), range(3)))
    target = {(0, 1), (3, 1)}
    paths = [[(j, x+j*y) for j in range(3)] for x, y in points]
    goals = [{x+j*y for x, y in target} for j in range(3)]
    keys = sorted(set(itertools.chain.from_iterable(paths)))
    vectors = [sum(1 << keys.index(slot) for slot in row) for row in paths]
    wanted = sum(1 << keys.index((j, val)) for j in range(3) for val in goals[j])
    minimum = None
    for mask in range(1 << len(points)):
        actual = {v for index, v in enumerate(points) if mask >> index & 1}
        syndromes = wanted
        for index, vector in enumerate(vectors):
            if mask >> index & 1:
                syndromes ^= vector
        direct = 0
        for j, val in keys:
            parity = sum(x+j*y == val for x, y in actual) % 2
            direct += parity != (val in goals[j])
        assert direct == syndromes.bit_count()
        h, w = len(target - actual), len(actual - target)
        assert 3 * h <= 2 * w + direct
        energy = w - h + 16 * direct
        if h + w:
            assert energy > 0
            minimum = energy if minimum is None else min(energy, minimum)
    return {"words": 1 << len(points), "minimum_nonzero_excess": minimum}


if __name__ == "__main__":
    report = {"addresses": arithmetic(), "successive_exponents": congruences(),
              "projection_prices": parity_graph(), "agreement": True}
    Path("routing.run.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report))

