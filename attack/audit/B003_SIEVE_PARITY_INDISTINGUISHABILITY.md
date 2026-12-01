# B-003 Wave 3 — Linear-Sieve Parity Indistinguishability, Chen-Weight Leakage, and Audit of `arXiv:2606.14804`

This audit accompanies the Lean 4.36.0 theorem `Goldbach.SieveParityIndistinguishability`, the reproducible Python verifier [`attack/src/check_b003_sieve_parity.py`](../src/check_b003_sieve_parity.py), and a direct audit of the vendored PDF [`papers/2606.14804.pdf`](../../papers/2606.14804.pdf) previously listed as UNVERIFIED on `B-003`. **B-003 and Binary Goldbach remain OPEN.**

## 1. Direct Audit of `papers/2606.14804.pdf` (Madhuparna Das, Jun 2026)

`blockers.json` previously carried an unverified note stating that `arXiv:2606.14804` (*"Mapping Mathematical Hardness: Machine-Assisted Conjecture Discovery and the Quantification of Non-Triviality"*) *"claims to formalize the parity barrier quantitatively"*. Direct inspection of the vendored PDF (`pdftotext papers/2606.14804.pdf`) establishes:

1. **No resolution or quantitative proof of the parity barrier.** Section 2.3 defines the elementary residue-class pairing upper bound $B_Q(x) = \sum_{r \in U_Q} \min(\pi(x; Q, r), \pi(x; Q, r+2))$ for twin primes and notes monotone refinement $Q_1 \mid Q_2 \implies B_{Q_2}(x) \le B_{Q_1}(x)$ along primorials. Its `Conjecture 2.5` merely restates that no known sieve method proves $\lim_{Q\to\infty} \Delta_Q(x) = 0$.
2. **Elementary upper bound only (never a lower bound).** Both the upper bound $G_Q(N) \le B_Q(N)$ and monotone refinement follow from the single inequality $\sum_i \min(a_i, b_i) \le \min(\sum_i a_i, \sum_i b_i)$, formalized below. As the witness $a = (1, 0)$, $b = (0, 1)$ proves, a strictly positive pairing bound $\min(\sum a_i, \sum b_i) = 1 > 0$ is compatible with **zero** actual pairs $\sum \min(a_i, b_i) = 0$.
3. **Algebraic errors in Section 2.3.1 (pp. 10–11).** The paper's claimed hybrid Maynard–Tao identity has a sign inversion in the numerator of $\tilde{\rho}_Q - \rho_{\mathrm{MT}}$ (p. 10), asserts an unproved formula $\tilde{\rho}_Q = \rho_{\mathrm{MT}} \frac{c B_Q(x)}{\pi_2(x)}$ in eq. (2.5) conflating Maynard–Tao sieve ratios with $B_Q/\pi_2$, and reverses the sign of $\tilde{\rho}_{Q_k} - \tilde{\rho}_{Q_{k+1}}$ on p. 11.
4. **Disposition for `B-003`:** Audited and classified as **non-actionable / does not bypass B-003**.

## 2. Checked Lean Theorem (`Goldbach.SieveParityIndistinguishability`)

Using only `[propext, Classical.choice, Quot.sound]`, the kernel-verified theorem proves four exact results:

1. **Primorial pairing subadditivity:** For every finite index set $I$ and real functions $a, b : \iota \to \mathbb{R}$,
   $$\sum_{i \in I} \min(a_i, b_i) \le \min\Big(\sum_{i \in I} a_i,\ \sum_{i \in I} b_i\Big).$$
2. **Zero-pair positive-pairing witness:** There exist nonnegative $a, b : \mathrm{Fin}\,2 \to \mathbb{R}$ with $\sum_i \min(a_i, b_i) = 0$ and $\min(\sum_i a_i, \sum_i b_i) > 0$.
3. **Exact Chen $P_2$-weight parity leakage:** For cutoffs $1 < z \le y$ and $w_{\mathrm{Chen}}(m) = 1 - \frac{1}{2}|\{p \in m.\mathrm{primeFactors} : p < y\}|$:
   - $w_{\mathrm{Chen}}(p) = 1$ for every prime $p \ge y$;
   - $w_{\mathrm{Chen}}(pq) = 1/2$ for every semiprime $pq$ with $z < p < y \le q$;
   - $w_{\mathrm{Chen}}(pq) = 1$ for every semiprime $pq$ with $y \le p, q$.
   Thus Chen's weight remains strictly positive ($\ge 1/2$) on $z$-rough semiprimes with a factor $\ge y$, which is why it detects $p + P_2$ while failing to separate primes from prime-free semiprime models $a^+$.
4. **Abstract Linear-Sieve Parity Indistinguishability Theorem:** For any finite set $S \subseteq \mathbb{N}$, any linear test $c : \mathbb{N} \to \mathbb{R}$ with $c(m) \le 0$ on all composites $m \in S$, and any nonnegative prime-free model $A^+$ on $S$ matching $A$ within $\varepsilon$:
   $$\Big|\sum_{m \in S} c(m) A(m) - \sum_{m \in S} c(m) A^+(m)\Big| \le \varepsilon \implies \sum_{m \in S} c(m) A^+(m) \le 0 \ \wedge\ \sum_{m \in S} c(m) A(m) \le \varepsilon.$$
   Hence no lower-bound linear sieve whose divisor level is matched by $a^+$ to relative error $o(1)$ can ever certify a positive prime main term exceeding its error budget $\varepsilon$.

## 3. Independent Python Verification

Running `python3 attack/src/check_b003_sieve_parity.py` (exit 0) confirmed:
- Goldbach primorial pairing upper bound $B_Q(N)$ decreases monotonically along $Q \in \{6, 30, 210, 2310\}$ and always upper-bounds the coprime Goldbach count $G_Q(N)$ (e.g., at $N = 20000$: $B_6 = 1124 \ge B_{30} = 1120 \ge B_{210} = 908 \ge B_{2310} = 732$ vs $G(20000) = 462$).
- At $N = 100{,}000$, $z = 47$, $y = 126$: genuine shifted primes give Chen sum $2128.5$ (`1618` primes, `759` semiprimes), while the **prime-free** parity proxy $a^+$ gives Chen sum **`5817.0 > 0`** with **`0` primes** (`8640` semiprime mass).

## Verification & Open Obstacle

```sh
(cd attack/lean && lake build Goldbach.SieveParityIndistinguishability)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/SieveParityIndistinguishability.lean \
  attack/audit/B003_SIEVE_PARITY_INDISTINGUISHABILITY.statement check \
  --statement-import Mathlib.Data.Nat.PrimeFin \
  --statement-import Mathlib.Basic.Real.Basic \
  --statement-import Mathlib.Algebra.BigOperators.Ring.Finset \
  --statement-import Mathlib.Algebra.Order.BigOperators.Group.Finset \
  --statement-import Mathlib.Tactic.Linarith \
  --statement-import Mathlib.Tactic.NormNum
```

- **Strict verdict:** `ACCEPTED` (`exit 0`, run `ddf42c5396d84c1d90fe0f38f9d5e22d`, 22 replayed constants, `defs=[]`, axioms `[propext, Classical.choice, Quot.sound]`, SHA-256 `89b42df33f463f0abca11ed7f996e36b44c8a5b20e076f138419d379283c4522`).
- **Remaining open obstacle:** Any route bypassing B-003 must break the hypothesis $|\sum c(m) A(m) - \sum c(m) A^+(m)| \le \varepsilon$ — i.e., use an observable where genuine $\Lambda(N-m)$ and $a^+$ diverge by more than the error budget.
