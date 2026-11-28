"""Exact arithmetic discovery checks; this is not a Lean kernel verdict."""

from itertools import product
from math import gcd, isqrt, prod

R = 69
TOKENS = [3, 3, 139, 2796203, 168749965921]


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def admissible(q, positions):
    ds = [1] * R
    for i, token in enumerate(TOKENS):
        if i not in positions:
            assert token % q == 1
        else:
            j = positions[i]
            assert 0 <= j < R
            ds[j] = ds[j] * token % q
    seed, power = 0, 1
    for d in ds:
        seed = (d * seed + power) % q
        power = 2 * power % q
    x = seed
    for d in ds:
        if gcd(x, q) != 1:
            return False
        x = ((d * x - 1) * ((q + 1) // 2)) % q
    assert x == seed
    return True


def main():
    assert prod(TOKENS) == 2**R + 1
    for p in [2, 3, 5, 23, 139, 2796203, 15285323]:
        assert trial_prime(p), p
    large = TOKENS[-1]
    assert large - 1 == 2**5 * 3 * 5 * 23 * 15285323
    assert pow(17, large - 1, large) == 1
    witnesses = {q: pow(17, (large - 1) // q, large)
                 for q in [2, 3, 5, 23, 15285323]}
    assert all(x != 1 for x in witnesses.values())
    print("factorization:", TOKENS)
    print("Lucas residues:", witnesses)

    stage3 = [(a, c) for a, c in product(range(R), repeat=2)
              if admissible(3, {0: 0, 1: a, 3: c})]
    assert stage3 == [(0, 1), (1, 2), (68, 1)]
    stage5 = [(a, b, c) for a, c in stage3 for b in range(R)
              if admissible(5, {0: 0, 1: a, 2: b, 3: c})]
    assert stage5 == [(1, 4, 2), (68, 3, 1)]
    rows = [(a, b, c, d) for a, b, c in stage5 for d in range(R)]
    assert len(rows) == 138
    stage7 = [(a, b, c, d) for a, b, c, d in rows
              if admissible(7, {0: 0, 1: a, 2: b, 3: c, 4: d})]
    assert stage7 == [(1, 4, 2, 3), (1, 4, 2, 68),
                      (68, 3, 1, 2), (68, 3, 1, 67)]
    stage11 = [(a, b, c, d) for a, b, c, d in stage7
               if admissible(11, {0: 0, 1: a, 2: b, 3: c, 4: d})]
    assert not stage11
    print("mod 3:", stage3)
    print("mod 5:", stage5)
    print("full candidates:", len(rows))
    print("mod 7:", stage7)
    print("mod 11:", stage11)


if __name__ == "__main__":
    main()
