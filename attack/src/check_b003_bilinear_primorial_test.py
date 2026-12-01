#!/usr/bin/env python3
"""B-003 Wave 5: Test balanced vs asymmetric bilinear boxes across powers of 2,
twice-prime-squares, and primorials (30030, 510510, 1021020) against the a^+ parity model."""
from math import gcd, isqrt, log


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
    mu = [0] * (limit + 1)
    mang = [0.0] * (limit + 1)
    lam[1] = mu[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if m % p == 0 else -mu[m]
    for p in range(2, limit + 1):
        if is_p[p]:
            lp = log(p)
            q = p
            while q <= limit:
                mang[q] = lp
                q *= p
    return is_p, spf, lam, mu, mang


def eval_box(N, d_lo, d_hi, k_lo, k_hi, lam, mu, mang):
    """Evaluate genuine raw bilinear B/U and parity-model B+/U+ on a (d, k) box with dk < N, (d,N)=1, mu(d)!=0."""
    U_gen = B_gen = 0.0
    U_plus = B_plus = 0.0
    neg_terms = pos_terms = 0
    for d in range(d_lo, d_hi + 1):
        if mu[d] == 0 or gcd(d, N) != 1:
            continue
        k_max = min(k_hi, (N - 1) // d)
        for k in range(k_lo, k_max + 1):
            if gcd(k, N) != 1:
                continue
            m = d * k
            w = mang[N - m]
            if w > 0.0:
                U_gen += w
                B_gen += w * lam[d] * lam[k]
                if lam[m] == -1:
                    neg_terms += 1
                else:
                    pos_terms += 1
            # Plus model weight proxy (1 + lam[m]) on unit support
            ap = 1 + lam[m]
            if ap > 0:
                U_plus += ap
                B_plus += ap * lam[d] * lam[k]
    return U_gen, B_gen, U_plus, B_plus, neg_terms, pos_terms


def main():
    targets = [
        ("pow2", 16384),
        ("pow2", 65536),
        ("pow2", 262144),
        ("2p^2", 2 * 97 * 97),
        ("2p^2", 2 * 191 * 191),
        ("2p^2", 2 * 353 * 353),
        ("primorial", 30030),
        ("primorial", 60060),
        ("primorial", 510510),
        ("primorial", 1021020),
    ]
    maxN = max(N for _, N in targets)
    _, _, lam, mu, mang = sieve_arith(maxN)

    print("Comparison of BALANCED box (h/2, h]^2 vs ASYMMETRIC box (N^0.20, N^0.35] x (N^0.45, N^0.65]:")
    print("   family |       N | bal B/U (gen) | bal neg/pos | asym B/U (gen) | asym neg/pos | asym B+/U+")
    for fam, N in targets:
        h = isqrt(N - 1)
        Ug_b, Bg_b, Up_b, Bp_b, neg_b, pos_b = eval_box(N, h // 2 + 1, h, h // 2 + 1, h, lam, mu, mang)
        d_lo, d_hi = max(2, int(N ** 0.20)), max(3, int(N ** 0.35))
        k_lo, k_hi = max(2, int(N ** 0.45)), max(3, int(N ** 0.65))
        Ug_a, Bg_a, Up_a, Bp_a, neg_a, pos_a = eval_box(N, d_lo, d_hi, k_lo, k_hi, lam, mu, mang)
        assert abs(Bp_b - Up_b) < 1e-12 and abs(Bp_a - Up_a) < 1e-12
        r_bal = Bg_b / Ug_b if Ug_b > 0 else float("nan")
        r_asym = Bg_a / Ug_a if Ug_a > 0 else float("nan")
        r_plus = Bp_a / Up_a if Up_a > 0 else float("nan")
        print(f"{fam:>9s} | {N:7d} | {r_bal:13.6f} | {neg_b:5d}/{pos_b:<5d} | {r_asym:14.6f} | {neg_a:5d}/{pos_a:<5d} | {r_plus:10.6f}")


if __name__ == "__main__":
    main()
