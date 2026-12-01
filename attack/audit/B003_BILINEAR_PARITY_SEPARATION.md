# B-003 Wave 5 — Target-Uniform Bilinear Parity Separation, Primorial Asymmetry, and Left-Prime Erasure Boundary

This audit accompanies the Lean 4.36.0 theorem `Goldbach.BilinearParitySeparation` and the reproducible Python comparison script [`attack/src/check_b003_bilinear_primorial_test.py`](../src/check_b003_bilinear_primorial_test.py). It resolves the pending Lean v4.36.0 strict-check of the weighted cube-root-rough prime-mass and dispersion framework from [`B003_B012_ASTRA_DISPERSION_PROJECTION.md`](B003_B012_ASTRA_DISPERSION_PROJECTION.md) and tests asymmetric three-factor boxes across primorials, powers of 2, and twice-prime-squares. **B-003 and Binary Goldbach remain OPEN.**

## Checked Lean Theorem (`Goldbach.BilinearParitySeparation`)

Using only `[propext, Quot.sound, Classical.choice]`, the kernel-verified theorem proves five exact results:

1. **Exact cube-root-rough weighted prime-mass identity (strict-checked on v4.36.0):** For any cutoff $z$, finite $z$-rough set $S \subset (1, z^3)$, and real weight $A : \mathbb{N} \to \mathbb{R}$,
   $$2 \sum_{\substack{m \in S \\ m\text{ prime}}} A(m) = \sum_{m \in S} A(m) - \sum_{m \in S} A(m)\,\lambda(m).$$
2. **Exact dispersion decomposition & Cauchy–Schwarz bound:** For any finite row set $I$, column set $J$, array $X(d, k)$, $Y(k) = \sum_{d\in I} X(d, k)$, $G = \sum_{k\in J} Y(k)^2$, $D = \sum_{k\in J}\sum_{d\in I} X(d, k)^2$, $O = G - D$, and arbitrary column weight $b(k)$,
   $$O \ge -D \qquad\text{and}\qquad \Big(\sum_{k\in J} b(k) Y(k)\Big)^2 \le \Big(\sum_{k\in J} b(k)^2\Big)(D + O).$$
3. **Liouville-projection dispersion bound:** When $k > 0$ on $J$, taking $b(k) = \lambda(k)$ yields $V^2 \le |J|(D + O)$.
4. **Exact left-prime-erasure invisibility on composite-product boxes:** For ANY finite box $P \subseteq \mathbb{N}^2$ with $d > 1$ and $k > 1$ on $P$, erasing $A$ on all primes ($A_{\mathrm{comp}}(m) = 0$ if $m$ is prime else $A(m)$) leaves **every** bilinear observable $\sum_{(d,k)\in P} K(d, k) A(dk)$ identically unchanged.
5. **Exact Vaughan-recombination prime-existence bridge:** If $R_{\mathrm{prime}} + R_{\mathrm{pp}} = M_{\mathrm{I}} + M_{\mathrm{II}} + M_{\mathrm{small}}$ and $M_{\mathrm{I}} + M_{\mathrm{small}} - |M_{\mathrm{II}}| > R_{\mathrm{pp}}$, then $R_{\mathrm{prime}} > 0$.

## Independent Python Comparison: Balanced vs. Asymmetric Boxes on Primorials

In Wave 2 (`B003_B012_ASTRA_DISPERSION_PROJECTION.md`), the balanced box $(h/2, h]^2$ ($h = \lfloor\sqrt{N-1}\rfloor$) suffered total parity collapse ($B/U = +1.000000$, zero $\lambda = -1$ entries) at primorials such as $N = 30030$, because all coprime-to-$N$ integers in $(86, 173]$ are prime. Running `python3 attack/src/check_b003_bilinear_primorial_test.py` (exit 0) shows that switching to an **asymmetric box** $(N^{0.20}, N^{0.35}] \times (N^{0.45}, N^{0.65}]$ (which admits $\Omega(dk) = 3$ products even on primorials) restores genuine cancellation $B/U < 1$ across **all 10 tested targets** while $a^+$ stays locked at $B^+/U^+ = +1.000000$:

| Family | $N$ | Balanced $B/U$ (gen) | Balanced neg/pos | Asymmetric $B/U$ (gen) | Asymmetric neg/pos | Asymmetric $B^+/U^+$ |
|---|---:|---:|---:|---:|---:|---:|
| pow2 | 16,384 | 0.057889 | 107 / 121 | 0.008036 | 287 / 288 | 1.000000 |
| pow2 | 65,536 | −0.006021 | 433 / 419 | 0.011387 | 1132 / 1155 | 1.000000 |
| pow2 | 262,144 | 0.030654 | 1366 / 1449 | −0.003159 | 4292 / 4272 | 1.000000 |
| $2p^2$ | 18,818 | 0.166961 | 103 / 142 | −0.021690 | 344 / 332 | 1.000000 |
| $2p^2$ | 72,962 | 0.036471 | 415 / 446 | −0.026091 | 1223 / 1165 | 1.000000 |
| $2p^2$ | 249,218 | 0.018083 | 1346 / 1397 | −0.023952 | 4233 / 4044 | 1.000000 |
| primorial | 30,030 | **1.000000** | 0 / 172 | **0.736140** | 48 / 305 | 1.000000 |
| primorial | 60,060 | **1.000000** | 0 / 278 | **0.574622** | 216 / 783 | 1.000000 |
| primorial | 510,510 | 0.582686 | 399 / 1483 | **0.390496** | 2128 / 4835 | 1.000000 |
| primorial | 1,021,020 | 0.425792 | 985 / 2426 | **0.317657** | 4504 / 8658 | 1.000000 |

**Structural boundary (Part 4 of the Lean theorem):** Although an asymmetric box cleanly separates genuine $\Lambda(N-m)$ from $a^+$ numerically on all families including primorials, Part 4 proves that **no** statistic restricted to $d, k > 1$ boxes can detect left primes in isolation (erasing all primes leaves every $d, k > 1$ box sum unchanged). Separating $a^+$ on composite boxes only addresses the Type II component $M_{\mathrm{II}}$; proving prime existence still requires either cube-root-rough strict domination (Part 1, including $d = 1$) or complete Vaughan recombination (Part 5).

## Verification & Open Obstacle

```sh
(cd attack/lean && lake build Goldbach.BilinearParitySeparation)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/BilinearParitySeparation.lean \
  attack/audit/B003_BILINEAR_PARITY_SEPARATION.statement check \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Liouville \
  --statement-import Mathlib.Basic.Real.Basic \
  --statement-import Mathlib.Algebra.BigOperators.Ring.Finset \
  --statement-import Mathlib.Algebra.Order.BigOperators.Ring.Finset \
  --statement-import Mathlib.Tactic.Ring \
  --statement-import Mathlib.Tactic.Linarith \
  --statement-import Mathlib.Tactic.NormNum
```

- **Strict verdict:** `ACCEPTED` (`exit 0`, run `aef74b26c7b848aa9ad7313896b5b796`, 12 replayed constants, `defs=[]`, axioms `[propext, Quot.sound, Classical.choice]`, SHA-256 `13b56fa422ee5708818ee08f2946e652ccbbad472d9b3e3e6a51ceb61006d6c5`).
- **Remaining open obstacle:** An unconditional or ERH-conditional pointwise upper bound on the genuine shifted-Mangoldt Type II bilinear sum $M_{\mathrm{II}}$ (or strict domination $B < U$ on cube-root-rough support) remains open.
