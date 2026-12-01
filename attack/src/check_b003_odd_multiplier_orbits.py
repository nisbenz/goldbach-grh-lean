#!/usr/bin/env python3
"""B-003 Wave 2: Census of invariant odd/rough central-representative subsets under centered multiplication."""
from math import isqrt


def primes_up_to(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            for j in range(i * i, n + 1, i):
                s[j] = False
    return [i for i in range(2, n + 1) if s[i]]


def centered_mul(P, c, x):
    """Absolute central representative of c*x mod P in (0, P/2)."""
    r = (c * x) % P
    return r if 2 * r < P else P - r


def max_invariant_subset(P, mults, allowed):
    """Greatest subset of `allowed` closed under centered multiplication by all c in `mults`."""
    S = set(allowed)
    while True:
        nxt = {x for x in S if all(centered_mul(P, c, x) in S for c in mults)}
        if len(nxt) == len(S):
            return sorted(S)
        S = nxt


def main():
    ps = [p for p in primes_up_to(500) if p > 3]
    # 1. Verify centered tripling (c=3) has ZERO nonempty odd invariant subsets
    for P in ps:
        odds = [x for x in range(1, P // 2 + 1, 2)]
        inv3 = max_invariant_subset(P, [3], odds)
        if inv3:
            raise AssertionError(f"Unexpected nonempty c=3 odd invariant subset at P={P}: {inv3}")
    print(f"Verified c=3: 0 nonempty odd invariant subsets across all {len(ps)} primes 5 <= P <= 500.")

    # 2. Verify c=5 witness at P=13: {1, 5}
    inv5_13 = max_invariant_subset(13, [5], [1, 3, 5])
    assert inv5_13 == [1, 5], f"expected [1, 5], got {inv5_13}"
    print(f"Verified c=5 witness at P=13: max odd invariant subset = {inv5_13}")

    # 3. Census for single odd multipliers c in {5, 7, 9, 11, 13}
    print("\nSingle odd multiplier census on odd central reps (5 <= P <= 500, P > c):")
    for c in (5, 7, 9, 11, 13):
        hits = []
        max_frac = 0.0
        max_example = None
        for P in ps:
            if P <= c:
                continue
            odds = [x for x in range(1, P // 2 + 1, 2)]
            inv = max_invariant_subset(P, [c], odds)
            if inv:
                frac = len(inv) / len(odds)
                hits.append((P, len(inv), len(odds)))
                if frac > max_frac:
                    max_frac = frac
                    max_example = (P, inv[:10], len(inv), len(odds))
        if max_example is None:
            print(f"  c={c:2d}: nonempty at   0/{sum(P>c for P in ps)} primes")
        else:
            print(f"  c={c:2d}: nonempty at {len(hits):3d}/{sum(P>c for P in ps)} primes; "
                  f"max |S|/|odds|={max_frac:.4f} at P={max_example[0]} (|S|={max_example[2]}/{max_example[3]}, sample={max_example[1]})")

    # 4. Pairs of commuting odd multipliers (c1, c2)
    print("\nCommuting odd multiplier pairs (c1, c2) census on odd central reps (P <= 500):")
    for c1, c2 in [(3, 5), (5, 7), (5, 11), (7, 11), (5, 13), (7, 13)]:
        hits = []
        for P in ps:
            if P <= max(c1, c2):
                continue
            odds = [x for x in range(1, P // 2 + 1, 2)]
            inv = max_invariant_subset(P, [c1, c2], odds)
            if inv:
                hits.append((P, len(inv), inv[:8]))
        print(f"  ({c1},{c2}): nonempty at {len(hits)} primes; examples={hits[:5]}")

    # 5. Census on 5-rough central reps (coprime to 6) for c=5, 7
    print("\n6-coprime (odd and 3-free) central reps census (7 <= P <= 500):")
    for c in (5, 7, 11):
        hits = []
        for P in ps:
            if P <= max(6, c):
                continue
            rough = [x for x in range(1, P // 2 + 1) if x % 2 != 0 and x % 3 != 0]
            inv = max_invariant_subset(P, [c], rough)
            if inv:
                hits.append((P, len(inv), inv[:6]))
        print(f"  c={c:2d}: nonempty at {len(hits)} primes; examples={hits[:5]}")


if __name__ == "__main__":
    main()
