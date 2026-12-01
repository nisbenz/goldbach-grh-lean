# B-003 Wave 1 — Exact Structural Core of the Parity Countermodel

This audit accompanies the Lean 4.36.0 theorem `Goldbach.ParityCountermodelCore` and the reproducible verification script [`attack/src/check_b003_parity_countermodel.py`](../src/check_b003_parity_countermodel.py). It formalizes the exact algebraic core of the B-003 parity countermodel analyzed on paper in [`B003_PARITY_ANALYSIS.md`](B003_PARITY_ANALYSIS.md). **B-003 and Binary Goldbach remain OPEN.**

## Checked Lean Theorem (`Goldbach.ParityCountermodelCore`)

For arbitrary nonnegative base weights $W : \mathbb{N} \to \mathbb{R}$, set $a_n^\pm = W(n)(1 \pm \lambda(n))$ where $\lambda = \text{ArithmeticFunction.liouville}$. The kernel-verified theorem proves six statements simultaneously using only `[propext, Quot.sound, Classical.choice]`:

1. **Nonnegativity & prime-freeness:** For every $n > 0$, $a_n^+ \ge 0$ and $a_n^- \ge 0$; for every prime $p$, $a_p^+ = 0$ identically (even when $p \nmid N$).
2. **Prime local Goldbach factor matching (Identity C):** For every odd prime $p > 2$ with $h(p) = 1/(p-2)$,
   $$\frac{1 + h(p)}{1 + h(p)/p} = \frac{p}{p-1}.$$
3. **Squarefree product matching:** For every positive odd squarefree integer $d$,
   $$\prod_{p \mid d} \frac{1 + h(p)}{1 + h(p)/p} = \frac{d}{\varphi(d)}.$$
   This is the exact algebraic reason both $a^+$ and $a^-$ share the main term $N/\varphi(d)$ in linear divisor tests.
4. **Exact divisor-sum parity split:** For every $d > 0$ and finite $S \subseteq \mathbb{N}$,
   $$\sum_{m \in S} W(dm)(1 \pm \lambda(dm)) = \sum_{m \in S} W(dm) \pm \lambda(d) \sum_{m \in S} W(dm)\lambda(m).$$
5. **Exact bilinear parity lock ($B^+ = U^+$ and $B^- = -U^-$):** For every finite set $P$ of positive integer pairs $(d, k)$,
   $$\sum_{(d,k)\in P} a_{dk}^+ \lambda(d)\lambda(k) = \sum_{(d,k)\in P} a_{dk}^+, \qquad \sum_{(d,k)\in P} a_{dk}^- \lambda(d)\lambda(k) = -\sum_{(d,k)\in P} a_{dk}^-.$$
6. **Cube-root-rough strict-domination criterion:** For any nonnegative $A : \mathbb{N} \to \mathbb{R}$ on a finite set $S$ of $z$-rough integers $1 < m < z^3$, strict domination $\sum_{m\in S} A(m)\lambda(m) < \sum_{m\in S} A(m)$ forces the existence of a prime $p \in S$ with $A(p) > 0$.

## Independent Python Verification Across Divisor Levels

Running `python3 attack/src/check_b003_parity_countermodel.py` (exit 0) verified:
- Exact `Fraction` equality $\prod_{p\mid d} \frac{1+h(p)}{1+h(p)/p} = d/\varphi(d)$ across all **2,027** odd squarefree $d \le 5000$.
- At $X = N = 100{,}000$: $\sum_{p\le X} a_p^+ = 0.0$ exactly, $B^+/U^+ = 1.000000000000000$, and $B^-/U^- = -1.000000000000000$.
- Relative parity discrepancy across divisor levels $\theta \in [0.50, 0.95]$:

| $\theta$ | $D = \lfloor X^\theta \rfloor$ | Squarefree tests $(d,N)=1$ | Mean $|S_d^+ - S_d^-| / (X/\varphi(d))$ | Max rel. diff | $\sum |S_d^+ - X/\varphi(d)| / (X \log D)$ |
|---:|---:|---:|---:|---:|---:|
| 0.50 | 316 | 107 | 0.112728 | 0.358353 | 0.013392 |
| 0.60 | 999 | 337 | 0.215769 | 0.705443 | 0.020280 |
| 0.70 | 3,162 | 1,069 | 0.410134 | 1.125146 | 0.031510 |
| 0.80 | 10,000 | 3,379 | 0.487527 | 1.140247 | 0.042338 |
| 0.90 | 31,622 | 10,679 | 0.581957 | 1.152034 | 0.052465 |
| 0.95 | 56,234 | 18,996 | 1.053290 | 2.717116 | 0.067515 |

As $\theta \to 1$, the mean relative discrepancy rises above $1$, matching the analytic RH breakdown boundary $\theta = 1$ (where $N/d$ no longer beats the $(N/d)^{1/2+\eta}$ Liouville error).

## Verification & Open Obstacle

```sh
(cd attack/lean && lake build Goldbach.ParityCountermodelCore)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/ParityCountermodelCore.lean \
  attack/audit/B003_PARITY_COUNTERMODEL_CORE.statement check \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Liouville \
  --statement-import Mathlib.Data.Nat.Totient \
  --statement-import Mathlib.Data.Nat.Squarefree \
  --statement-import Mathlib.Basic.Real.Basic \
  --statement-import Mathlib.Algebra.BigOperators.Ring.Finset \
  --statement-import Mathlib.Tactic.FieldSimp \
  --statement-import Mathlib.Tactic.Ring \
  --statement-import Mathlib.Tactic.Linarith \
  --statement-import Mathlib.Tactic.Positivity
```

- **Strict verdict:** `ACCEPTED` (`exit 0`, run `82caae44d5b0478f943b078e455efef4`, 23 replayed constants, `defs=[]`, axioms `[propext, Quot.sound, Classical.choice]`, SHA-256 `6ef180a6e1993a8289ad3c0c8f20c06ab55dd5c70c6c1f77effec65f64380261`).
- **Remaining open obstacle:** This formalizes the algebraic parity barrier and the strict-domination criterion; proving strict domination $\sum A(m)\lambda(m) < \sum A(m)$ for genuine shifted von Mangoldt weights $A(m) = \Lambda(N-m)$ on cube-root-rough integers remains open.
