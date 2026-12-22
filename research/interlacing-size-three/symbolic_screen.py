from sympy import Poly, Symbol, oo
from interlacing_screen import coefficients

b = Symbol("b")

def group_by_hive(weights, hive):
    return Poly(sum(count * b ** flips for (degree, flips), count in weights.items()
                    if degree == hive), b)

def unexpected_root(polynomial):
    for (lo, hi), multiplicity in polynomial.intervals():
        if lo == hi and lo in (-1, 0):
            continue
        return (lo, hi), multiplicity

def has_positive_value(polynomial):
    if polynomial.is_zero:
        return False
    _, factors = polynomial.factor_list()
    if any(exponent % 2 and factor.count_roots(-oo, oo) > 0
           for factor, exponent in factors):
        return True
    probe = next(value for value in range(1, polynomial.degree() + 2)
                 if polynomial.eval(value) != 0)
    return polynomial.eval(probe) > 0

firsts, seconds = coefficients(3, 24), coefficients(4, 25)
checks = set()
for length, table in firsts.items():
    for profile, data in table.items():
        genus_twice = length + 2 - 3 - len(profile)
        if genus_twice < 0:
            continue
        for part in sorted(set(profile)):
            increment = list(profile)
            increment.remove(part)
            increment = tuple(sorted(increment + [part + 1]))
            next_data = seconds[length + 1][increment]
            assert all(1 <= hive <= 2 for hive, _ in data)
            assert all(1 <= hive <= 3 for hive, _ in next_data)
            p1, p2 = [group_by_hive(data, j) for j in (1, 2)]
            q1, q2, q3 = [group_by_hive(next_data, j) for j in (1, 2, 3)]
            for lead in (p2, q3):
                assert not lead.is_zero
                error = unexpected_root(lead)
                if error is not None:
                    raise ValueError(("degree", profile, increment, genus_twice, lead, error))
            score = q3 * (q1 * p2 ** 2 - q2 * p1 * p2 + q3 * p1 ** 2)
            if has_positive_value(score):
                raise ValueError(("interlacing", profile, increment, genus_twice,
                                  (p1, p2), (q1, q2, q3)))
            checks.add((profile, increment, genus_twice))
            if genus_twice <= 1:
                print(profile, increment, genus_twice, "normalized sign polynomial", score.factor_list())
expected = {
    (profile, increment, genus_twice)
    for profile, increment, limit in (
        ((3,), (4,), 22),
        ((1, 2), (2, 2), 21),
        ((1, 2), (1, 3), 21),
        ((1, 1, 1), (1, 1, 2), 20),
    )
    for genus_twice in range(limit + 1)
}
assert checks == expected
print("All-real sign screens", len(checks))
print("Screens at G >= 10", sum(genus_twice >= 10 for _, _, genus_twice in checks))
