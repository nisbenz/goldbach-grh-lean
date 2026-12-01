# B-003 Wave 4 — Root-of-Unity Multiplicative Filter, Low-Frequency Concentration Obstruction, and Squarefree Threshold Saturation

This audit accompanies the Lean 4.36.0 theorem `Goldbach.LiouvilleRootOfUnityFilter` and the reproducible Python spectrum script [`attack/src/check_b003_root_of_unity_filter.py`](../src/check_b003_root_of_unity_filter.py). It directly tests the exact root-of-unity filter proposed in [`B003_LIOUVILLE_FILTERED_REFLECTION.md`](B003_LIOUVILLE_FILTERED_REFLECTION.md) §3 and the square-exclusion threshold of [`B003_LIOUVILLE_TWO_SQUARES.md`](B003_LIOUVILLE_TWO_SQUARES.md). **B-003 and Binary Goldbach remain OPEN.**

## Checked Lean Theorem (`Goldbach.LiouvilleRootOfUnityFilter`)

Using only `[propext, Quot.sound, Classical.choice]`, the kernel-verified theorem proves four exact results:

1. **Exact root-of-unity orthogonality filter:** For any $K > 0$, finite index set $I$, valuation $V : \mathbb{N} \to \mathbb{N}$ with $V(i) < K$ on $I$, and $\zeta_K = \exp(2\pi i / K) \in \mathbb{C}$,
   $$\frac{1}{K} \sum_{j=0}^{K-1} \sum_{i \in I} \zeta_K^{j V(i)} = |\{i \in I : V(i) = 0\}|.$$
   This formally verifies eq. $F(0) = \frac{1}{K}\sum_{j=0}^{K-1} F(\zeta_K^j)$ from `B003_LIOUVILLE_FILTERED_REFLECTION.md`.
2. **Exact non-aliasing threshold ($K > 2\log_2 N$):** For all $a, b > 0$ with $a + b = N$ and $N^2 < 2^K$,
   $$\Omega(a) + \Omega(b) < K.$$
   Thus $V_p(a) + V_p(b) \le \Omega(a) + \Omega(b) < K$ holds uniformly on all pairs summing to $N$.
3. **Exact low-frequency concentration / anti-cancellation lower bound:** For any nonnegative valuation counts $c(v) \ge 0$ on $0 \le v < K$ and any cutoff $M$,
   $$\sum_{v=0}^{K-1} c(v) \cos\Big(\frac{2\pi v}{K}\Big) \ge \Big(1 - \frac{(2\pi M/K)^2}{2}\Big) \sum_{v \le M} c(v) - \sum_{M < v < K} c(v).$$
   **Analytic obstruction (paper deduction):** By Erdős–Kac, $V_p(a) + V_p(b)$ concentrates near $2\log\log p_{\mathrm{cut}} \sim 2\log\log N$, while non-aliasing forces $K > 2\log_2 N \asymp \log N$. Choosing $M \asymp \log\log N$ gives $M/K = O(\log\log N / \log N) \to 0$, forcing $\operatorname{Re} F(\zeta_K) / F(1) \to 1$! Because $F(1)/K \asymp N/\log N \gg F(0) \asymp N/\log^2 N$ and $\gg \log N / \log\log N$ low-$j$ harmonics all have $\operatorname{Re} F(\zeta_K^j) \sim F(1)$, **any triangle-inequality / absolute-value bound on $F(\zeta_K^j)$ fails by a factor $\gg (\log N)^2/\log\log N$**.
4. **Exact saturation of square-exclusion thresholds:** For consecutive primes $r < s < t$, $(rst, r)$ is a squarefree negative-sign pair with all prime factors $\ge r$ and sum $rst + r$. Hence excluding $q^2$ for *any* further primes beyond $r^2, s^2$ (even full squarefreeness) cannot push the composite threshold beyond $rst + r$.

## Independent Python Spectrum Audit (Up to $N = 200{,}000$)

Running `python3 attack/src/check_b003_root_of_unity_filter.py` and extending to $N = 200{,}000$ verified exact reconstruction $F(0) = \frac{1}{K}\sum_{j=0}^{K-1} F(\zeta_K^j)$ on every target and confirmed the low-frequency concentration wall:

| $N$ | $p_{\mathrm{cut}}$ | $K$ | $F(0)$ | $F(1) = L(N)$ | $F(1)/K$ | $|F(\zeta_K)| / F(1)$ | $\sum_{j \ne 0} |F(\zeta_K^j)| / (K F(0))$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 5 | 15 | 10 | 31 | 2.1 | 0.4771 | 1.05 |
| 1,024 | 11 | 22 | 40 | 277 | 12.6 | 0.7249 | 1.53 |
| 4,096 | 17 | 26 | 102 | 1,035 | 39.8 | 0.7760 | 2.33 |
| 10,000 | 23 | 28 | 254 | 2,491 | 89.0 | 0.7715 | 2.16 |
| 65,536 | 41 | 34 | 868 | 16,396 | 482.2 | 0.8475 | 4.03 |
| 100,000 | 47 | 35 | 1,616 | 25,015 | 714.7 | 0.8404 | 3.22 |
| 200,000 | 59 | 37 | 2,834 | 49,938 | 1,349.7 | **0.8534** | **3.59** |

As $N$ grows, $|F(\zeta_K)|/F(1)$ climbs steadily toward $1$ and the $L^1$ non-zero harmonic norm already exceeds $K F(0)$ by a factor of $3\text{--}4\times$.

## Verification & Open Obstacle

```sh
(cd attack/lean && lake build Goldbach.LiouvilleRootOfUnityFilter)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleRootOfUnityFilter.lean \
  attack/audit/B003_LIOUVILLE_ROOT_OF_UNITY_FILTER.statement check \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Liouville \
  --statement-import Mathlib.Data.Nat.Squarefree \
  --statement-import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds \
  --statement-import Mathlib.Analysis.SpecialFunctions.Complex.Circle \
  --statement-import Mathlib.Algebra.BigOperators.Ring.Finset \
  --statement-import Mathlib.Algebra.Order.BigOperators.Group.Finset \
  --statement-import Mathlib.Tactic.FieldSimp \
  --statement-import Mathlib.Tactic.Ring \
  --statement-import Mathlib.Tactic.Linarith \
  --statement-import Mathlib.Tactic.NormNum
```

- **Strict verdict:** `ACCEPTED` (`exit 0`, run `af0e979052764a508f5b810912e96656`, 30 replayed constants, `defs=[]`, axioms `[propext, Quot.sound, Classical.choice]`, SHA-256 `5a02de705e63ec0b56a510433377617441e57d80b0e58db360e319efc37fcd4c`).
- **Remaining open obstacle:** Evaluating $F(0)$ via $\frac{1}{K}\sum_{j=0}^{K-1} F(\zeta_K^j)$ cannot treat $j = 0$ as a dominant main term and $j \ne 0$ as error; it requires preserving massive inter-harmonic signed cancellation across $j = 0, \dots, K-1$.
