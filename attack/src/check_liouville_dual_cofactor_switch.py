#!/usr/bin/env python3
"""Exact finite checks for the B-012 cofactor switch and the large-e tail."""
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt


def is_prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def arithmetic(limit):
    mu = [1] * (limit + 1)
    phi = list(range(limit + 1))
    for p in range(2, limit + 1):
        if phi[p] != p:
            continue
        for n in range(p, limit + 1, p):
            mu[n] *= -1
            phi[n] -= phi[n] // p
        for n in range(p * p, limit + 1, p * p):
            mu[n] = 0
    return mu, phi


def check_switch(t, lower, upper, M, D, E):
    """Compare rational coefficients of each prime before any twist is applied."""
    primes = {p for p in range(lower, upper + 1) if is_prime(p)}
    mu, phi = arithmetic(2 * M)
    K = 2 * M // (D + 1)
    direct = defaultdict(Fraction)
    switched = defaultdict(Fraction)
    large_e_mass = Fraction(0)
    above_sqrt = 0
    terms = 0

    for k in range(1, K + 1):
        for d in range(max(D + 1, (M + k - 1) // k), 2 * M // k + 1):
            if not mu[d] or not mu[k] or gcd(d, k * t) != 1:
                continue
            weight = Fraction(mu[d] * d, phi[d] * phi[k])
            for p in primes:
                if (t - p) % d == 0:
                    direct[p] += weight

    # Independent loop order: enumerate q=e*m*k, then the signed r interval.
    for e in range(1, 2 * M + 1):
        if not mu[e]:
            continue
        for m in range(1, 2 * M // e + 1):
            d = e * m
            if d <= D or not mu[m] or gcd(e, m) != 1 or gcd(d, t) != 1:
                continue
            for k in range((M + d - 1) // d, 2 * M // d + 1):
                if not mu[k] or gcd(k, d) != 1:
                    continue
                weight = Fraction(mu[e] * mu[m], phi[e] * phi[k])
                for r in range(-((upper - t) // d), (t - lower) // d + 1):
                    p = t - d * r
                    if p in primes:
                        terms += 1
                        switched[p] += weight
                        if e > E:
                            large_e_mass += abs(weight)
                        if e == 1 and r > 0 and r * r > t:
                            above_sqrt += 1

    for p in direct.keys() | switched.keys():
        if direct[p] != switched[p]:
            raise AssertionError((t, p, direct[p], switched[p]))
    harmonic = sum((Fraction(1, k) for k in range(1, K + 1)), Fraction())
    upper_bound = 36 * (upper - lower + M) * harmonic / E
    if large_e_mass > upper_bound:
        raise AssertionError((t, E, large_e_mass, upper_bound))
    return terms, above_sqrt


def check_family():
    # For the finite examples B=1. The exact inequality 2^(2k) < N implies
    # log N > k since 2 log 2 > 1; sqrt(N) < kd then gives D < d.
    for k, d in [(3, 17), (5, 53), (7, 127), (11, 521)]:
        p = next(p for p in range(d + 1, 2 * d) if is_prime(p))
        r = (k * k - 2) * d
        N = d * r + p
        q = k * d
        checks = (
            is_prime(k), is_prime(d), d > k * k, N % 2 == 0,
            p ** 3 >= N, p < N, N < q * q <= 4 * N,
            gcd(d, k * N) == 1, gcd(r, N) == 1,
            2 ** (2 * k) < N, r * r > (k - 1) ** 2 * N,
        )
        if not all(checks):
            raise AssertionError((k, d, p, r, N, checks))
        print(f"family k={k}, d={d}, p={p}, N={N}, r={r} > {k-1} sqrt(N)")


def main():
    # Unit, prime-window and dyadic conditions for the small example in the audit.
    if not (360 == 19 + 11 * 31 and is_prime(19) and 19 ** 3 >= 360
            and gcd(11, 2 * 360) == 1 and 360 <= 22 ** 2 <= 4 * 360
            and 31 ** 2 > 360):
        raise AssertionError("small witness")
    total = crossings = 0
    for t in (360, 1024, 2310, 4096, 8192, 10000):
        M = isqrt(t)
        lower = next(i for i in range(2, M + 1) if i ** 3 >= t)
        # Deliberately include a few primes above t to test signed endpoints.
        terms, count = check_switch(t, lower, t + 19, M, max(1, M // 6), 5)
        total += terms
        crossings += count
    # Empty and exact endpoints, an empty tail, and a zero cofactor at a prime target.
    check_switch(13, 13, 13, 4, 1, 12)
    check_switch(20, 18, 18, 4, 1, 1)
    check_switch(50, 2, 60, 7, 14, 3)
    if not crossings:
        raise AssertionError("expected an above-square-root cofactor with e=1")
    print(f"Six even targets: {total} expanded terms; {crossings} with e=1 and r^2>t.")
    print("Per-prime coefficients, large-e bounds and endpoint checks passed.")
    check_family()


if __name__ == "__main__":
    main()