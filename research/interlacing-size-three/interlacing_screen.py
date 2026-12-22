from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from fractions import Fraction

def swap_value(value, a, b):
    if value == a:
        return b
    if value == b:
        return a
    return value

def matching_after_swap(matching, a, b):
    return tuple(swap_value(matching[swap_value(vertex, a, b)], a, b)
                 for vertex in range(len(matching)))

@cache
def charges(matching):
    values = {}
    for start in reversed(range(len(matching))):
        if start in values:
            continue
        values[start] = True
        queue = [start]
        while queue:
            vertex = queue.pop()
            for neighbor in (vertex ^ 1, matching[vertex]):
                if neighbor not in values:
                    values[neighbor] = not values[vertex]
                    queue.append(neighbor)
                else:
                    assert values[neighbor] != values[vertex]
    return tuple(values[vertex] for vertex in range(len(matching)))

@cache
def coset_type(matching):
    unseen = set(range(len(matching)))
    sizes = []
    while unseen:
        probe = [unseen.pop()]
        size = 0
        while probe:
            vertex = probe.pop()
            size += 1
            for neighbor in (vertex ^ 1, matching[vertex]):
                if neighbor in unseen:
                    unseen.remove(neighbor)
                    probe.append(neighbor)
        assert size % 2 == 0
        sizes.append(size // 2)
    return tuple(sorted(sizes))

@cache
def connected(k, joining):
    components = [{i} for i in range(k)]
    for bit, (a, b) in enumerate(combinations(range(k), 2)):
        if (joining >> bit) & 1:
            first = next(component for component in components if a in component)
            second = next(component for component in components if b in component)
            if first is not second:
                first.update(second)
                components.remove(second)
    return len(components) == 1

def all_matchings(size):
    def match_remaining(unmatched, pairing):
        if not unmatched:
            yield tuple(pairing)
            return
        first, *partners = unmatched
        for partner in partners:
            after = [label for label in partners if label != partner]
            pairing[first] = partner
            pairing[partner] = first
            yield from match_remaining(after, pairing)
    return tuple(match_remaining(list(range(size)), [-1] * size))

def coefficients(k, last_length):
    pair_bits = {edge: 1 << index for index, edge in enumerate(combinations(range(k), 2))}
    starts = tuple(vertex ^ 1 for vertex in range(2 * k))
    # State records matching, last larger endpoint, used labels, graph edges and flips.
    states = Counter({(starts, 0, 0, 0, 0): 1})
    found = {}
    all_pairings = all_matchings(2 * k)
    for length in range(last_length + 1):
        by_matching = defaultdict(Counter)
        for (matching, previous, used, joined, flips), count in states.items():
            if connected(k, joined):
                by_matching[matching][used.bit_count(), flips] += count
        by_profile = {}
        for matching in all_pairings:
            coeff = by_matching[matching]
            profile = coset_type(matching)
            if profile in by_profile:
                assert coeff == by_profile[profile], (profile, length, coeff, by_profile[profile])
            by_profile[profile] = coeff
        found[length] = {profile: coeff for profile, coeff in by_profile.items() if coeff}
        if length == last_length:
            break
        next_states = Counter()
        for (matching, previous, used, joined, flips), count in states.items():
            for b in range(max(previous, 2), 2 * k, 2):
                for a in range(b):
                    changed = matching_after_swap(matching, a, b)
                    pairing = tuple(sorted((a // 2, b // 2)))
                    bit = pair_bits.get(pairing, 0)
                    colors = charges(changed)
                    state = (changed, b, used | (1 << b), joined | bit,
                             flips + (colors[a] != colors[b]))
                    next_states[state] += count
        states = next_states
    return found

parameters = [Fraction(p, q) for q in range(1, 7) for p in range(-12, 7)
              if p not in (0, -q)]
def evaluation(weights, parameter):
    result = defaultdict(Fraction)
    for (degree, flips), count in weights.items():
        result[degree] += count * parameter ** flips
    return {degree: coeff for degree, coeff in result.items() if coeff}

if __name__ == '__main__':
    tables = {k: coefficients(k, k + 7) for k in range(1, 5)}
    all_checks = 0
    for k in range(1, 4):
        for length, result in tables[k].items():
            for profile, data in result.items():
                genus_twice = length + 2 - k - len(profile)
                if genus_twice < 0:
                    continue
                for i in range(len(profile)):
                    increment = list(profile)
                    increment[i] += 1
                    increment.sort()
                    second = tables[k + 1][length + 1].get(tuple(increment), {})
                    for parameter in parameters:
                        first_at = evaluation(data, parameter)
                        second_at = evaluation(second, parameter)
                        all_checks += 1
                        if max(second_at, default=0) != 1 + max(first_at, default=0):
                            print('degree exception', length, profile, increment, parameter,
                                  first_at, second_at)
                            raise SystemExit(1)
    print('Exact degree checks passed', all_checks)
    for g in range(5):
        print('twice genus', g, 'pair size two', tables[2][g + 1].get((2,), {}),
              'pair size three', tables[3][g + 2].get((3,), {}))
