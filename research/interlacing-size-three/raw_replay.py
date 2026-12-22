from collections import Counter
from functools import cache
from itertools import product
from interlacing_screen import coefficients

def build_pairing(profile):
    pairing = {}
    cursor = 1
    for block in profile:
        vertices = range(cursor, cursor + 2 * block)
        for x in vertices:
            pairing[x] = x + 1 if x % 2 == 0 else x - 1
        pairing[cursor] = cursor + 2 * block - 1
        pairing[cursor + 2 * block - 1] = cursor
        cursor += 2 * block
    return tuple(pairing[i] for i in range(1, cursor))

def identity_partner(label):
    return label + 1 if label % 2 else label - 1

def transitive(length, factors):
    reached = {1}
    while True:
        previous = len(reached)
        reached.update(identity_partner(v) for v in tuple(reached))
        for a, b in factors:
            if a in reached or b in reached:
                reached.update((a, b))
        if len(reached) == previous:
            return len(reached) == length

@cache
def algebraic_coloring(pairing):
    size = len(pairing)
    unseen = set(range(1, size + 1))
    positive = set()
    while unseen:
        seed = max(unseen)
        pending = [(seed, True)]
        while pending:
            vertex, sign = pending.pop()
            if vertex not in unseen:
                assert (vertex in positive) == sign
                continue
            unseen.remove(vertex)
            if sign:
                positive.add(vertex)
            pending.append((identity_partner(vertex), not sign))
            pending.append((pairing[vertex - 1], not sign))
    return positive

def reverse_step(pairing, left, right):
    permutation = list(range(1, len(pairing) + 1))
    permutation[left - 1], permutation[right - 1] = right, left
    return tuple(permutation[pairing[value - 1] - 1] for value in permutation)

def direct(profile, length):
    k = sum(profile)
    pattern = build_pairing(profile)
    identity = tuple(map(identity_partner, range(1, 2 * k + 1)))
    possible = tuple((a, b) for b in range(3, 2 * k, 2) for a in range(1, b))
    by_weight = Counter()
    for word in product(possible, repeat=length):
        larger = [y for _, y in word]
        if larger != sorted(larger) or not transitive(2 * k, word):
            continue
        current = pattern
        flips = 0
        for a, b in reversed(word):
            signs = algebraic_coloring(current)
            flips += (a in signs) != (b in signs)
            current = reverse_step(current, a, b)
        if current == identity:
            by_weight[len(set(larger)), flips] += 1
    return len(possible) ** length, by_weight

cases = [((2,), 3), ((3,), 2), ((4,), 3), ((1, 2), 3),
         ((2, 2), 4), ((1, 3), 4), ((1, 1, 1), 4), ((1, 1, 2), 5)]
for profile, length in cases:
    candidates, observed = direct(profile, length)
    table = coefficients(sum(profile), length)
    expected = table[length][profile]
    assert observed == expected, (profile, length, observed, expected)
    print(profile, "length", length, "raw", candidates, "retained", sum(observed.values()),
          "weight counts", sorted(observed.items()))
