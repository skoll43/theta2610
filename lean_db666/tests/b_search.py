#!/usr/bin/env python3
"""Optional discovery of an exact cover and a matching lower bound.

Run from the project root with Python, NumPy and SciPy. The optimality
proof only needs the proposed solution in picked.json, not this solver.
"""
import argparse
import csv
import json
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp


def simplify(terms):
    minimal = []
    for term in sorted(terms, key=lambda s: (len(s), sorted(s))):
        if not any(s <= term for s in minimal):
            minimal.append(term)
    return minimal


def consensus(terms, variables):
    """Combine opposite branches on one variable, dropping subsumed cubes."""
    while True:
        result = terms.copy()
        for x in variables:
            pos = [c - {x} for c in terms if x in c]
            neg = [(c - {-x}, {-z for z in c if z != -x}) for c in terms if -x in c]
            for a in pos:
                for b, forbidden in neg:
                    if a.isdisjoint(forbidden):
                        result.add(a | b)
        cubes = simplify(result)
        if set(cubes) == terms:
            return cubes
        terms = set(cubes)


def optimize(rows, primes, pack=False):
    matrix = np.zeros((len(rows), len(primes)))
    for i, hits in enumerate(rows):
        matrix[i, list(hits)] = 1
    if pack:
        weights = -np.ones(len(rows))
        constraints = LinearConstraint(matrix.T, 0, 1)
    else:
        weights = 1 + np.array(list(map(len, primes))) * 1e-5
        constraints = LinearConstraint(matrix, 1, np.inf)
    result = milp(weights, integrality=1, bounds=Bounds(0, 1), constraints=constraints)
    if not result.success:
        raise RuntimeError(result.message)
    return [i for i, x in enumerate(result.x) if x > .5]



def compact(primes, selected, witnesses, leaves, variables):
    """Minimize total volume while keeping 64 cubes and a simple routing.

    Keep a leaf whole whenever possible. For a split leaf, both sides
    must each be covered by a single cube. Compute the literal intersections
    of groups of branches covered by the same candidate. Any exact cube in
    a minimum cover must include at least one lower-bound witness.
    """
    chosen = [primes[i] for i in selected]
    points = [frozenset(v if w >> i & 1 else -v for i, v in enumerate(variables))
              for w in witnesses]

    def fits(leaf):
        return any(c <= leaf for c in chosen)

    branches = []
    for leaf in leaves:
        if fits(leaf):
            branches.append(leaf)
        else:
            v = next(v for v in variables if fits(leaf | {v}) and fits(leaf | {-v}))
            branches.extend((leaf | {v}, leaf | {-v}))

    candidates = set()
    for p in primes:
        groups = set()
        for b in branches:
            if p <= b:
                groups.update({b & c for c in groups})
                groups.add(b)
        candidates.update(groups)
    cubes = sorted([c for c in candidates if any(c <= x for x in points)],
                   key=lambda c: (len(c), sorted(c)))
    volume = [2. ** (len(variables) - len(c)) for c in cubes]
    hits = np.array([[int(c <= b) for c in cubes] for b in branches])
    n = len(chosen)
    result = milp(volume, integrality=1, bounds=Bounds(0, 1),
                  constraints=[LinearConstraint(hits, 1, np.inf),
                               LinearConstraint(np.ones(len(cubes)), n, n)])
    if not result.success:
        raise RuntimeError(result.message)
    tight = [c for c, v in zip(cubes, result.x) if v > .5]
    for family in (chosen, tight):
        print('volume with multiplicity', sum(1 << (len(variables)-len(c)) for c in family))
    # Keep each index associated with its initial packing point.
    order = [next(x for x in points if c <= x) for c in chosen]
    return [sorted(next(c for c in tight if c <= x), key=abs) for x in order]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dest', type=Path)
    dest = parser.parse_args().dest
    dest.mkdir(parents=True, exist_ok=True)
    with open('tests/audit-23/pendientes.csv', newline='') as f:
        leaves = [frozenset(map(int, r['unidades'].split())) for r in csv.DictReader(f)]
    variables = sorted({abs(x) for c in leaves for x in c})
    primes = consensus(set(leaves), variables)
    print(len(primes), 'candidates', flush=True)
    whole = [{i for i, p in enumerate(primes) if p <= c} for c in leaves]
    print(len(optimize(whole, primes)), 'cubes if every leaf must fit in one cube')

    # Bit j represents assignment j in increasing variable order.
    full = (1 << (1 << len(variables))) - 1
    lit = {}
    for i, v in enumerate(variables):
        lit[-v] = full // ((1 << (1 << i)) + 1)
        lit[v] = full ^ lit[-v]

    def bits(c):
        mask = full
        for x in c:
            mask &= lit[x]
        return mask

    region = 0
    for c in leaves:
        region |= bits(c)
    masks = [bits(p) for p in primes]
    if any(m & ~region for m in masks):
        raise ValueError('unexpected assignment in candidate')

    def hits(t):
        return frozenset(i for i, m in enumerate(masks) if m >> t & 1)

    def union(indices):
        mask = 0
        for i in indices:
            mask |= masks[i]
        return mask

    # Seed constraints with one point from each mandatory candidate.
    at_least_one = at_least_two = 0
    for m in masks:
        at_least_two |= at_least_one & m
        at_least_one |= m
    rows = {}
    mandatory = []
    for i, m in enumerate(masks):
        private = m & ~at_least_two
        if private:
            mandatory.append(i)
            rows[frozenset([i])] = (private & -private).bit_length() - 1

    missing = region & ~union(mandatory)
    while True:
        while missing:
            t = (missing & -missing).bit_length() - 1
            h = hits(t)
            if not h:
                raise ValueError('uncovered assignment')
            rows[h] = t
            missing &= ~union(h)
        selected = optimize(rows, primes)
        missing = region & ~union(selected)
        print(len(rows), 'constraints,', len(selected), 'cubes,', missing.bit_count(), 'missing')
        if not missing:
            break
    packing = optimize(rows, primes, pack=True)
    points = list(rows.values())
    print(len(packing), 'lower bound witnesses')
    witnesses = [points[i] for i in packing]
    data = [compact(primes, selected, witnesses, leaves, variables), witnesses]
    (dest/'picked.json').write_text(json.dumps(data, indent=1))


if __name__ == '__main__':
    main()
