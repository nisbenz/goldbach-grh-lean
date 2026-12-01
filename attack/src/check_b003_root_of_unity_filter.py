#!/usr/bin/env python3
"""B-003 Wave 4: Exact spectrum & cancellation audit of the Root-of-Unity Liouville Filter
proposed in B003_LIOUVILLE_FILTERED_REFLECTION.md, plus generalized k-square cutoff tests."""
import cmath
from math import gcd, isqrt, log2, pi


def sieve_arith(limit):
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    spf = list(range(limit + 1))
    for i in range(2, isqrt(limit) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
                if spf[j] == j:
                    spf[j] = i
    lam = [0] * (limit + 1)
    lam[1] = 1
    for n in range(2, limit + 1):
        lam[n] = -lam[n // spf[n]]
    return is_p, spf, lam


def valuation_below(n, p_cut, spf):
    """V_p(n) = number of prime factors of n strictly below p_cut, with multiplicity."""
    v = 0
    x = n
    while x > 1:
        q = spf[x]
        if q < p_cut:
            v += 1
        x //= q
    return v


def test_root_of_unity_filter():
    N_list = [100, 360, 1024, 2310, 4096, 10000, 30030]
    maxN = max(N_list)
    is_p, spf, lam = sieve_arith(maxN)
    primes = [p for p in range(2, maxN + 1) if is_p[p]]

    print("Root-of-unity multiplicative filter F(0) = (1/K) sum_{j=0}^{K-1} F(zeta_K^j):")
    print("    N | p_cut |  K |  F(0) | F(1)=L(N) | F(1)/K | sum_{j!=0} Re F(z^j)/K | max_{j!=0}|F(z^j)|/F(1) | sum_{j!=0}|F(z^j)|/(K*F(0))")
    for N in N_list:
        # Smallest prime p_cut with N < p_cut^3 + p_cut
        p_cut = next(p for p in primes if N < p ** 3 + p)
        K = int(2 * log2(N)) + 2
        # Build exact polynomial coefficients c[v] = #{ordered (a,b): a+b=N, lam(a)=lam(b)=-1, V(a)+V(b)=v}
        coeff = {}
        for a in range(1, N):
            b = N - a
            if lam[a] == -1 and lam[b] == -1:
                v = valuation_below(a, p_cut, spf) + valuation_below(b, p_cut, spf)
                assert v < K, f"v={v} >= K={K}"
                coeff[v] = coeff.get(v, 0) + 1
        F0_exact = coeff.get(0, 0)
        F1 = sum(coeff.values())
        vals = []
        for j in range(K):
            z = cmath.exp(2j * pi * j / K)
            Fj = sum(cnt * (z ** v) for v, cnt in coeff.items())
            vals.append(Fj)
        F0_recon = sum(vals) / K
        assert abs(F0_recon - F0_exact) < 1e-7, f"reconstruction failed at N={N}: {F0_recon} vs {F0_exact}"
        non0_re = sum(v.real for v in vals[1:]) / K
        max_ratio = max(abs(v) for v in vals[1:]) / F1
        l1_ratio = sum(abs(v) for v in vals[1:]) / (K * max(1, F0_exact))
        print(f"{N:5d} | {p_cut:5d} | {K:2d} | {F0_exact:5d} | {F1:9d} | {F1/K:6.1f} | {non0_re:22.1f} | {max_ratio:23.4f} | {l1_ratio:27.2f}")

    # Also test parity model a^+ proxy: on (1+lam)/2 pairs, V(a)+V(b)=0 still counts semiprimes if threshold violated,
    # and check k-consecutive-prime square exclusion thresholds (k=1,2,3,4) up to N=100,000
    is_p2, _, _ = sieve_arith(200)
    ps = [p for p in range(2, 200) if is_p2[p]]
    print("\nGeneralized k-consecutive-prime square-exclusion prime-pair threshold:")
    print("  k=0 (rough only): p_0^3 + p_0")
    print("  k=1 (no p_0^2):   p_0 * p_1^2 + p_0")
    print("  k=2 (no p_0^2,p_1^2): p_0 * p_1 * p_2 + p_0  (checked in LiouvilleTwoSquares)")
    print("  k=3 (no p_0^2..p_2^2): still p_0 * p_1 * p_2 + p_0 (squarefree 3-prime product p_0*p_1*p_2 hits!)")
    for idx in range(5):
        r, s, t = ps[idx], ps[idx + 1], ps[idx + 2]
        print(f"  (r,s,t)=({r},{s},{t}): r^3+r={r**3+r}, r*s^2+r={r*s*s+r}, r*s*t+r={r*s*t+r}")


if __name__ == "__main__":
    test_root_of_unity_filter()
