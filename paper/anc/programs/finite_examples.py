
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json


def selector_examples():
    words = 0
    for p in range(1, 6):
        alpha = Fraction(1, 4) / (Fraction(p) + Fraction(1, 2))
        beta = Fraction(1, 4)
        kappa = alpha / (2 * (p + 1))
        for length in range(1, 10):
            target = (int(length <= p),) * length
            def energy(word):
                walls = sum(a != b for a, b in zip(word, word[1:]))
                return walls + alpha * sum(word) - beta * word[0]
            baseline = energy(target)
            for word in product((0, 1), repeat=length):
                wrong = sum(a != b for a, b in zip(word, target))
                assert energy(word) - baseline >= kappa * wrong
                words += 1
    return words


def grid(width, height):
    vertices = [(x, y) for x in range(width) for y in range(height)]
    edges = []
    for x, y in vertices:
        if x + 1 < width:
            edges.append(((x, y), (x + 1, y)))
        if y + 1 < height:
            edges.append(((x, y), (x, y + 1)))
    return vertices, edges


def signed_orbit(vertices, edges, source, particle):
    # Fix one redundant potential. Every edge word then occurs exactly once.
    index = {v: i for i, v in enumerate(vertices)}
    result = {}
    for remaining in product((0, 1), repeat=len(vertices) - 1):
        potential = (0,) + remaining
        word = sum((potential[index[a]] ^ potential[index[b]]) << k
                   for k, (a, b) in enumerate(edges))
        assert word not in result
        result[word] = (-1) ** (potential[index[source]] ^ potential[index[particle]])
    return result


def reduced_density(orbit, patch, edge_count):
    outside = [k for k in range(edge_count) if k not in patch]
    fibres = defaultdict(list)
    for word, sign in orbit.items():
        interior = sum(((word >> k) & 1) << i for i, k in enumerate(patch))
        exterior = sum(((word >> k) & 1) << i for i, k in enumerate(outside))
        fibres[exterior].append((interior, sign))
    result = defaultdict(int)
    for fibre in fibres.values():
        for a, sa in fibre:
            for b, sb in fibre:
                result[a, b] += sa * sb
    return {key: Fraction(value, len(orbit)) for key, value in result.items() if value}


def gauge_examples():
    vertices, edges = grid(3, 3)
    source = (2, 0)
    particles = [(0, j) for j in range(3)]
    orbits = [signed_orbit(vertices, edges, source, p) for p in particles]
    patch = [k for k, pair in enumerate(edges) if source in pair]
    densities = [reduced_density(orbit, patch, len(edges)) for orbit in orbits]
    assert densities[0] == densities[1] == densities[2]
    wilson = []
    for j in range(2):
        edge = edges.index((particles[j], particles[j + 1]))
        value = sum(sign * orbits[j + 1][word] * (-1) ** ((word >> edge) & 1)
                    for word, sign in orbits[j].items())
        value = Fraction(value, len(orbits[j]))
        assert value == 1
        wilson.append(str(value))
    # The source-containing patch has a common exterior diagonal as well.
    assert sum(densities[0].get((i, i), 0) for i in range(1 << len(patch))) == 1
    tree_vertices = list(range(4))
    tree_edges = [(i, i + 1) for i in range(3)]
    electric = []
    for particle in (1, 3):
        orbit = signed_orbit(tree_vertices, tree_edges, 0, particle)
        value = Fraction(sum(sign * orbit[word ^ (1 << 1)]
                             for word, sign in orbit.items()), len(orbit))
        electric.append(value)
    assert electric == [1, -1]
    return {"grid_vertices": len(vertices), "grid_edges": len(edges),
            "orbit_words": len(orbits[0]), "exterior_reductions_equal": True,
            "wilson_entries": wilson,
            "tree_electric_negative_control": [str(x) for x in electric]}


def end_example():
    vector = [Fraction(1, 2 ** k) for k in range(4)]
    norm = sum(x * x for x in vector)
    energy = -2 * vector[0] ** 2 - 2 * sum(a * b for a, b in zip(vector, vector[1:]))
    quotient = energy / norm
    assert quotient == Fraction(-212, 85) and quotient < -2
    return str(quotient)


report = {"arithmetic": "exact integers and rational numbers",
          "selector_words": selector_examples(), "gauge": gauge_examples(),
          "strong_end_rayleigh_quotient": end_example()}
print(json.dumps(report, indent=2, sort_keys=True))
