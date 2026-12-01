# B-003 Wave 2 — Centered Tripling Impossibility & Odd-Multiplier Phase Transition

This audit accompanies the Lean 4.36.0 theorem `Goldbach.LiouvilleTriplingSupport` and the reproducible orbit census script [`attack/src/check_b003_odd_multiplier_orbits.py`](../src/check_b003_odd_multiplier_orbits.py). It directly extends [`B003_LIOUVILLE_DOUBLING_SUPPORT.md`](B003_LIOUVILLE_DOUBLING_SUPPORT.md) by testing the remaining arm ($c = 3$) of CaptainSude's $(2, 3)$ commuting square and arbitrary odd multipliers $c \ge 5$ on odd/rough central representatives. **B-003 and Binary Goldbach remain OPEN.**

## Checked Lean Theorem (`Goldbach.LiouvilleTriplingSupport`)

Using only `[propext, Classical.choice, Quot.sound]`, the theorem proves three sharp results simultaneously:

1. **Centered tripling impossibility ($c = 3$, unconditional):** For every odd integer modulus $P$ with $3 \nmid P$, no nonempty subset of odd central representatives $\{x \in \mathbb{Z} : 0 < x < P/2,\ \mathrm{Odd}\, x\}$ is closed under centered tripling ($x \mapsto 3x$ if $6x < P$, $P - 3x$ if $P/6 < x < P/3$, $3x - P$ if $P/3 < x < P/2$).
   - **Why:** Both wrapped branches ($P - 3x$ and $3x - P$) are differences of two odd integers, hence even. Any invariant odd subset must therefore stay in $(0, P/6)$ forever under $x \mapsto 3x$, which crosses $P/2$ in at most $P$ steps.
   - **Consequence:** Together with `Goldbach.LiouvilleDoublingSupport` ($c = 2$), **neither** arm of CaptainSude's $(2, 3)$ commuting square can be localized to ANY nonempty odd central subset.
2. **Exact parity-window law for general odd multipliers:** For every odd $P, c, x \in \mathbb{Z}$ and integer wrap quotient $k \in \mathbb{Z}$,
   $$\mathrm{Odd}\,|cx - kP| \iff \mathrm{Even}\,k.$$
   This pinpoints the exact mechanism behind the $c = 3 \to c = 5$ transition: for $c = 3$ and $0 < x < P/2$, $0 < 3x < \frac{3}{2}P$ restricts $k \in \{0, 1\}$, so the only wrap $k = 1$ is odd and always leaves the odd support. Starting at $c = 5$, $cx \in (\frac{3}{2}P, \frac{5}{2}P)$ unlocks the first nonzero even wrap $k = 2$.
3. **Sharp phase transition at $c = 5$ (explicit witness):** At $P = 13$, the nonempty odd subset $\{1, 5\} \subset \{1, 3, 5\}$ IS closed under centered multiplication by $5$: $5 \cdot 1 = 5$ ($k = 0$) and $|5 \cdot 5 - 2 \cdot 13| = 1$ ($k = 2$).

## Independent Python Orbit Census ($5 \le P \le 2000$)

Running `python3 attack/src/check_b003_odd_multiplier_orbits.py` (and extending to $P \le 2000$) confirmed:

| Odd multiplier(s) | Nonempty odd invariant subsets ($P \le 2000$) | Examples $(P, |S|, \text{sample})$ |
|---|---:|---|
| $c = 3$ | **0 / 301** | none (proved impossible for all $P$) |
| $c = 5$ | 7 / 300 | $(13, 2, [1,5])$, $(31, 3, [3,13,15])$, $(71, 5, \dots)$, $(313, 20, \dots)$ |
| $c = 7$ | 1 / 299 | $(1201, 20, [1,7,41,43,49,55,\dots])$ — note $1201 = (7^4+1)/2$ |
| $c = 11$ | 1 / 298 | $(61, 6, [1,9,11,13,21,23])$ — note $61 = (11^2+1)/2$ |
| Commuting pairs $(5,7), (5,11), (7,11), (5,13), (7,13)$ | **0 / ~298** | none found up to $P = 2000$ |

Even when a single odd multiplier $c \ge 5$ admits a nonempty odd orbit (only at sparse primes where $c^{2m} \equiv \pm 1 \pmod{2P}$ or similar small cycles), **no commuting odd pair $(c_1, c_2)$ tested** admitted any nonempty common odd invariant subset across all primes $P \le 2000$, and single-multiplier orbits fail to cover generic primes needed for a pointwise Goldbach proof.

## Verification & Open Obstacle

```sh
(cd attack/lean && lake build Goldbach.LiouvilleTriplingSupport)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleTriplingSupport.lean \
  attack/audit/B003_LIOUVILLE_TRIPLING_SUPPORT.statement check \
  --statement-import Mathlib.Algebra.Order.Ring.Abs \
  --statement-import Mathlib.Tactic.Ring
```

- **Strict verdict:** `ACCEPTED` (`exit 0`, run `3477faa0b4024747b2fc833dae4b35d5`, 14 replayed constants, `defs=[]`, axioms `[propext, Classical.choice, Quot.sound]`, SHA-256 `6c887d34e5180f9b552e4c0f447074eb6e2f71cd05fdd30eb795a8b30f0d1465`).
- **Remaining open obstacle:** Both arms of the $(2,3)$ commuting square are unconditionally dead on filtered odd support, and higher odd pairs $(c_1, c_2)$ empirically vanish on odd support for all $P \le 2000$. Any transfer of CaptainSude's Liouville-Goldbach proof to rough integers must therefore replace exact multiplicative invariance on a filtered subset with an approximate/signed estimate.
