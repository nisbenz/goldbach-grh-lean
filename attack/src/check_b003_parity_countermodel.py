#!/usr/bin/env python3
"""Exact rational & numerical verification for B-003 Wave 1 (ParityCountermodelCore)."""
from fractions import Fraction
from math import gcd, isqrt, log


def sieve_arith(limit):
    is_prime = [True] * (limit + 1)
    is_prime[0] = is_prime[1] = False
    spf = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if is_prime[p]:
            for m in range(p * p, limit + 1, p):
                is_prime[m] = False
                if spf[m] == m:
                    spf[m] = p
    lam = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    phi = [0] * (limit + 1)
    lam[1] = mu[1] = phi[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        if m % p == 0:
            mu[n] = 0
            phi[n] = phi[m] * p
        else:
            mu[n] = -mu[m]
            phi[n] = phi[m] * (p - 1)
    return is_prime, spf, lam, mu, phi


def check_exact_local_factor_identity(limit=5000):
    """Exact Fraction verification of prod_{p|d} (1+h(p))/(1+h(p)/p) = d/phi(d)."""
    _, spf, _, mu, phi = sieve_arith(limit)
    checked = 0
    for d in range(1, limit + 1, 2):
        if mu[d] == 0:
            continue
        x = d
        prod_ratio = Fraction(1, 1)
        while x > 1:
            p = spf[x]
            while x % p == 0:
                x //= p
            hp = Fraction(1, p - 2)
            prod_ratio *= (1 + hp) / (1 + hp / p)
        expected = Fraction(d, phi[d])
        if prod_ratio != expected:
            raise AssertionError(f"mismatch at d={d}: {prod_ratio} != {expected}")
        checked += 1
    print(f"Exact rational local-factor identity verified on all {checked} odd squarefree d <= {limit}.")


def check_countermodel_levels(X=100000):
    """Test B-003 countermodel a^+ vs a^- across divisor levels theta in [0.5, 0.95]."""
    is_prime, spf, lam, mu, phi = sieve_arith(X)
    # Compute Euler product K up to P=X
    N = X  # 100000 = 2^5 * 5^5
    K = phi[N] / N
    for p in range(3, X + 1):
        if is_prime[p] and N % p != 0:
            K *= 1.0 + 1.0 / (p * (p - 2))
    # Compute base weights w(n)
    w = [0.0] * (X + 1)
    for n in range(1, X + 1):
        if gcd(n, N) != 1:
            continue
        val = 1.0
        x = n
        while x > 1:
            p = spf[x]
            while x % p == 0:
                x //= p
            val *= 1.0 + 1.0 / (p - 2)
        w[n] = val / K
    a_plus = [0.0] * (X + 1)
    a_minus = [0.0] * (X + 1)
    for n in range(1, X + 1):
        a_plus[n] = w[n] * (1 + lam[n])
        a_minus[n] = w[n] * (1 - lam[n])

    # 1. Exact prime-freeness of a_plus
    prime_sum_plus = sum(a_plus[p] for p in range(2, X + 1) if is_prime[p])
    assert prime_sum_plus == 0.0, f"expected 0, got {prime_sum_plus}"

    # 2. Exact bilinear parity lock on d, k <= isqrt(X)
    h = isqrt(X)
    U_plus = B_plus = U_minus = B_minus = 0.0
    for d in range(1, h + 1):
        if mu[d] == 0 or gcd(d, N) != 1:
            continue
        for k in range(1, h + 1):
            if mu[k] == 0 or gcd(k, N) != 1:
                continue
            m = d * k
            U_plus += a_plus[m]
            B_plus += a_plus[m] * lam[d] * lam[k]
            U_minus += a_minus[m]
            B_minus += a_minus[m] * lam[d] * lam[k]
    assert abs(B_plus - U_plus) < 1e-12 and abs(B_minus + U_minus) < 1e-12
    print(f"X={X}: prime_sum_plus={prime_sum_plus}, B+/U+={B_plus/U_plus:.15f}, B-/U-={B_minus/U_minus:.15f}")

    # 3. Relative discrepancy across divisor levels theta -> 1
    print("theta | D=floor(X^theta) | tests | mean |S+-S-|/(X/phi) | max |S+-S-|/(X/phi) | sum|err+| / (X log D)")
    for theta in (0.50, 0.60, 0.70, 0.80, 0.90, 0.95):
        D = int(X ** theta)
        tests = 0
        sum_rel_diff = 0.0
        max_rel_diff = 0.0
        sum_abs_err_plus = 0.0
        for d in range(1, D + 1):
            if mu[d] == 0 or gcd(d, N) != 1:
                continue
            sp = sum(a_plus[m] for m in range(d, X + 1, d))
            sm = sum(a_minus[m] for m in range(d, X + 1, d))
            main = X / phi[d]
            rel = abs(sp - sm) / main
            tests += 1
            sum_rel_diff += rel
            if rel > max_rel_diff:
                max_rel_diff = rel
            sum_abs_err_plus += abs(sp - main)
        print(f"{theta:5.2f} | {D:16d} | {tests:5d} | {sum_rel_diff/tests:20.6f} | {max_rel_diff:19.6f} | {sum_abs_err_plus/(X*log(D)):21.6f}")


if __name__ == "__main__":
    check_exact_local_factor_identity(5000)
    check_countermodel_levels(100000)
