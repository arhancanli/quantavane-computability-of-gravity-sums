#!/usr/bin/env python3
"""Toy check for "The mean volume in simplicial quantum gravity on an unrecognisable four-manifold is not a computable number".

Part 1. The decision procedures of the paper on finite toy models, in exact rational arithmetic.
  The numbers 0..23 play the role of the triangulations, S is the set of triangulations of one manifold, given as a list in random
  order, w are the weights and O is the volume. The procedures see the list step by step and the exact value of one number.
  (a) Lemma 3 with the partition function; (b) Lemma 3 with the mean of O; (c) Theorem 13: each class counted once.
  Control: procedure (b) without the fixed number s0 of Lemma 3 must give wrong answers.
Part 2. N_2 = 2(N_0 - chi) + 2 N_4 and R = 4 pi (N_0 - chi) + (4 pi - 10 a) N_4 on triangulations of the 4-sphere (chi = 2)
  that are made by random bistellar moves; R is summed triangle by triangle.
  Control: the same identity with chi = 0 must fail.
This checks the logic and the counting on small examples. No proof in the paper depends on it.
"""
import math
import random
from fractions import Fraction
from itertools import combinations

SIZE, TRIALS = 24, 300
failures = []


def decide(i, listing, v, sigma, s0):
    """List until the missing sum is smaller than v(i), then answer whether i has appeared (Lemma 3)."""
    z, s = Fraction(0), 0
    while s < s0 or not sigma - z < v(i):
        z += v(listing[s])      # IndexError: the procedure asks for more members than exist
        s += 1
    return i in listing[:s]


def shuffled(rng, members):
    members = list(members)
    rng.shuffle(members)
    return members


def force_integer_mean(O, w, S):
    """Change some weights so that the mean of O over S is exactly 2, if this is possible."""
    low = sum((2 - O[i]) * w[i] for i in S if O[i] < 2)
    high = sum((O[i] - 2) * w[i] for i in S if O[i] > 2)
    if low > 0 and high > 0 and any(O[i] == 2 for i in S):
        for i in S:
            if O[i] > 2:
                w[i] *= low / high


def part1():
    rng = random.Random(7)
    decisions = wrong = integer_means = control = 0
    universe = range(SIZE)
    for trial in range(TRIALS):
        O = [1 + i // 3 for i in universe]
        w = [Fraction(rng.randint(1, 9), 4 ** (1 + i // 2)) for i in universe]
        S = sorted(rng.sample(universe, rng.randint(4, 18)))
        listing = shuffled(rng, S)
        if trial % 3 == 0:
            force_integer_mean(O, w, S)
        Z = sum(w[i] for i in S)
        mean = sum(O[i] * w[i] for i in S) / Z
        integer_means += mean in O
        # (a) partition function
        for i in universe:
            decisions += 1
            wrong += decide(i, listing, lambda j: w[j], Z, 0) != (i in S)
        # (b) mean: the sum of (O - mean) w over S is 0; s0 = the step after which all members with O <= mean have appeared
        v = lambda j: (O[j] - mean) * w[j]
        s0 = max([listing.index(i) + 1 for i in S if O[i] <= mean], default=0)
        for i in universe:
            decisions += 1
            answer = i in listing[:s0] if O[i] <= mean else decide(i, listing, v, Fraction(0), s0)
            wrong += answer != (i in S)
            if O[i] > mean:     # control: the same procedure without s0
                try:
                    control += decide(i, listing, v, Fraction(0), 0) != (i in S)
                except IndexError:
                    control += 1
        # (c) each class once: list the members that are not the first of their class; their sum is X - W
        cls = [rng.randrange(7) for _ in universe]
        first = [i for i in universe if cls[i] not in cls[:i]]
        others = shuffled(rng, [i for i in universe if i not in first])
        W, X = sum(w[i] for i in first), sum(w)
        is_first = [not decide(i, others, lambda j: w[j], X - W, 0) for i in universe]
        rep = [next(j for j in universe if cls[j] == cls[i] and is_first[j]) for i in universe]
        for i in universe:
            for j in universe:
                decisions += 1
                wrong += (rep[i] == rep[j]) != (cls[i] == cls[j])
    print(f"part 1: {decisions} decisions, {wrong} wrong; {integer_means} means equal to a value of O; "
          f"control without s0: {control} wrong")
    if wrong or not integer_means:
        failures.append("part 1")
    if not control:
        failures.append("control of part 1 did not detect the missing s0")


def bistellar_step(rng, facets):
    """One random bistellar move: replace A * bd(B) by bd(A) * B, where A is a face with link bd(B) and B is not a face."""
    vertices = set().union(*facets)
    for _ in range(1000):
        A = frozenset(rng.sample(sorted(rng.choice(sorted(facets, key=sorted))), rng.randint(2, 5)))
        star = [F for F in facets if A <= F]
        if len(A) == 5:
            B = frozenset([max(vertices) + 1])
        else:
            B = frozenset().union(*star) - A
            if len(B) != 6 - len(A) or len(star) != len(B) or any(B <= F for F in facets):
                continue
        return (facets - set(star)) | {(A | B) - {a} for a in A}
    raise RuntimeError("no move found")


def part2():
    rng = random.Random(11)
    a = math.acos(0.25)
    facets = {frozenset(c) for c in combinations(range(6), 5)}
    bad = control = 0
    steps = 120
    seen = set()
    for _ in range(steps):
        facets = bistellar_step(rng, facets)
        n0, n4 = len(set().union(*facets)), len(facets)
        in_facets = {}
        for F in facets:
            for t in combinations(sorted(F), 3):
                in_facets[t] = in_facets.get(t, 0) + 1
        n2 = len(in_facets)
        R = math.fsum(2 * math.pi - q * a for q in in_facets.values())
        formula = lambda chi: 4 * math.pi * (n0 - chi) + (4 * math.pi - 10 * a) * n4
        bad += n2 != 2 * (n0 - 2) + 2 * n4 or abs(R - formula(2)) > 1e-7 or n0 > n4
        control += n2 != 2 * n0 + 2 * n4 and abs(R - formula(0)) > 1
        seen.add((n0, n4))
    print(f"part 2: {steps} triangulations of the 4-sphere, {len(seen)} pairs (N_0,N_4), last pair {(n0, n4)}, {bad} wrong; "
          f"control with chi = 0: {control} wrong")
    if bad:
        failures.append("part 2")
    if control != steps:
        failures.append("control of part 2")


part1()
part2()
for f in failures:
    print("FAILED:", f)
print("RESULT ALL CHECKS PASSED" if not failures else "RESULT NOT PASSED")
raise SystemExit(bool(failures))
