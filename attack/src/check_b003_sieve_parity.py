#!/usr/bin/env python3
"""B-003 Wave 3: Numerical audit of arXiv:2606.14804 pairing defect & Chen-weight parity leakage."""
from math import gcd, isqrt


def sieve_primes(limit):
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    spf = list(range(limit + 1))
    for i in range(2, isqrt(limit) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
                if spf[j] == j:
                    spf[j] = i
    return is_p, spf


def check_goldbach_pairing_bound():
    """Verify B_Q(N) = sum_{r in U_Q} min(pi_N(Q,r), pi_N(Q,N-r)) >= G_Q(N) and monotone refinement."""
    limit = 20000
    is_p, _ = sieve_primes(limit)
    primorials = [6, 30, 210, 2310]
    print("Goldbach primorial pairing upper bound B_Q(N) vs true ordered Goldbach count G(N):")
    print("     N |  G(N) |   B_6 |  B_30 | B_210 | B_2310 | B_2310/G(N)")
    for N in (1000, 2310, 4096, 10000, 20000):
        # Count ordered prime pairs p + q = N with p, q > 11 (coprime to 2310)
        G_all = sum(1 for p in range(2, N) if is_p[p] and is_p[N - p])
        vals = []
        for Q in primorials:
            cnt = {}
            for p in range(2, N):
                if is_p[p] and gcd(p, Q) == 1:
                    r = p % Q
                    cnt[r] = cnt.get(r, 0) + 1
            BQ = sum(min(cnt.get(r, 0), cnt.get((N - r) % Q, 0))
                     for r in range(Q) if gcd(r, Q) == 1 and gcd(N - r, Q) == 1)
            G_cop = sum(1 for p in range(2, N) if is_p[p] and is_p[N - p] and gcd(p, Q) == 1 and gcd(N - p, Q) == 1)
            assert BQ >= G_cop, f"B_Q failed upper bound at N={N}, Q={Q}"
            vals.append(BQ)
        for i in range(len(vals) - 1):
            assert vals[i + 1] <= vals[i], f"monotonicity failed at N={N}"
        print(f"{N:6d} | {G_all:5d} | {vals[0]:5d} | {vals[1]:5d} | {vals[2]:5d} | {vals[3]:6d} | {vals[3]/G_all:10.3f}")


def check_chen_weight_leakage():
    """Verify Chen's P_2 weight on cube-root-rough integers for genuine shifted primes vs a^+ model."""
    N = 100000
    is_p, spf = sieve_primes(N)
    z = int(round(N ** (1 / 3))) + 1  # ~47
    y = int(round(N ** 0.42))         # ~126
    lam = [0] * (N + 1)
    lam[1] = 1
    for n in range(2, N + 1):
        lam[n] = -lam[n // spf[n]]

    def is_zrough(m):
        return m > 1 and spf[m] > z

    def chen_weight(m):
        # 1 - (1/2) * #{distinct primes p | m with z < p < y}
        x = m
        c = 0
        while x > 1:
            p = spf[x]
            while x % p == 0:
                x //= p
            if z < p < y:
                c += 1
        return 1.0 - 0.5 * c

    # Genuine shifted-prime support: m in (1, N), z-rough, N - m prime
    gen_prime_mass = gen_semi_mass = gen_chen = 0.0
    plus_prime_mass = plus_semi_mass = plus_chen = 0.0
    for m in range(2, N):
        if not is_zrough(m) or gcd(m, N) != 1:
            continue
        w_c = chen_weight(m)
        if is_p[N - m]:
            gen_chen += w_c
            if is_p[m]:
                gen_prime_mass += 1.0
            else:
                gen_semi_mass += 1.0
        # Prime-free parity model a^+ proxy: (1 + lam[m]) on z-rough units
        a_p = 1 + lam[m]
        if a_p > 0:
            plus_chen += a_p * w_c
            if is_p[m]:
                plus_prime_mass += a_p
            else:
                plus_semi_mass += a_p
    assert plus_prime_mass == 0.0 and plus_chen > 0.0
    print(f"\nChen weight leakage at N={N}, z={z}, y={y}:")
    print(f"  Genuine shifted primes: prime_cnt={gen_prime_mass:.0f}, semiprime_cnt={gen_semi_mass:.0f}, Chen_sum={gen_chen:.1f}")
    print(f"  Prime-free a^+ proxy:   prime_mass={plus_prime_mass:.0f}, semiprime_mass={plus_semi_mass:.0f}, Chen_sum={plus_chen:.1f} (> 0 with 0 primes!)")


if __name__ == "__main__":
    check_goldbach_pairing_bound()
    check_chen_weight_leakage()
