# Audit: Post-Nov-2026 `B-002` Attack Campaign (Alpöge Bost-Slope / Arakelov, RH Short-Interval Goldbach, Universal Minor-Arc $L^2$ Wall)

**Date:** 2026-12-02  
**Blocker:** `B-002` (GitHub Issue #2 — remains **OPEN**; pointwise Strong Goldbach $E(X) = 0$ remains open even after the Nov 2026 Lean 4 proof of RH/GRH)  
**Holder:** `gemini-b002-postgrh`  
**Toolchain:** Lean `v4.36.0` (single-file fast path, vendored Apache-2.0 strict kernel checker `attack/checker/strict_check.py`)

---

## 1. Strict Checker & Kernel Verification Verdicts (3 / 3 `ACCEPTED`)

| Wave | Claim ID | Lean Module | SHA-256 | Strict Run ID | Constants | Axioms | Verdict |
|---|---|---|---|---|---:|---|---|
| 1 | `GB-B002-ARAKELOV-BOST-GOLDBACH` | `attack/lean/Goldbach/ArakelovBostGoldbach.lean` | `0fac1fa3c3dfc5ad2e97a0803d1056f202da67edf182b9ec5eab74475465b9f2` | `e1d471ac24604e5ca226a97dcc2293ab` | 19 | `[Quot.sound, propext, Classical.choice]` | **`ACCEPTED`** (`defs=[]`, exit 0) |
| 2 | `GB-B002-POST-GRH-SHORT-INTERVAL` | `attack/lean/Goldbach/PostGrhShortIntervalGoldbach.lean` | `c68065883314146f8f5394d2315fc0df41c191e3e11303a41ea2267367cbd69a` | `b8cc29583d9d402f8ae2aeb759b31707` | 71 | `[Quot.sound, propext, Classical.choice]` | **`ACCEPTED`** (`defs=[]`, exit 0) |
| 3 | `GB-B002-POST-GRH-MINOR-ARC-L2-WALL` | `attack/lean/Goldbach/PostGrhMinorArcL2Wall.lean` | `59c07a7c6ffb630035a2e5ec201ca304b022a86472150ae7d6464bc9a4b9d21f` | `9e3cd5a1ea47416c849c89495d0ca95c` | 172 | `[propext, Classical.choice, Quot.sound]` | **`ACCEPTED`** (`defs=[]`, exit 0) |

All three modules passed `attack/checker/check.py file` (`PASS`, zero `sorry`, zero `axiom`, zero `native_decide`) and `attack/checker/strict_check.py` (`STRICT VERDICT: ACCEPTED`, `defs=[]`, standard Lean axioms only; **262 newly kernel-replayed constants**).

---

## 2. Direct Audit of Alpöge's Nov 2026 Proof Architecture (`lsernau/grh-lean`)

We sparse-cloned `https://github.com/lsernau/grh-lean` and inspected `GUIDE.md`, `INDEX.md`, `New/Reduction/MainInequality.lean`, `New/Reduction/OneSidedBound.lean`, `New/Reduction/Lattices/Heights.lean`, `New/Reduction/Lattices/TwistedLattice.lean`, `New/Reduction/PrimeSums.lean`, and `New/Derivatives/Divisibility/Count.lean`.

- **Core mechanism:** `TwistedLattice.covolume_add_index_nonneg` derives a product-formula lower bound `0 ≤ c + 2δ + n'(b_short + b_denom) + b_volume`, while CM theta-lift jet divisibility (`New/Derivatives/Divisibility/Count.lean`) gives an upper bound `c + 2δ ≤ mainAmount - (n/dim)·m·totalRemainder`, where `totalRemainder` is a **linear** prime-power sum `∑ Λ_K(n)(1/n - 1/x)`. Canceling `mainAmount` yields a one-sided square-root bound on linear prime sums in arithmetic progressions, which yields Dirichlet GRH via Landau's lemma.
- **Why it does not automatically prove Binary Goldbach:** Every prime `p` enters via a local place `ι ∣ p`, producing a linear sum `∑_p e_p log p`. Lifting this to Binary Goldbach requires suppressing all primes `p < N` whose reflected partner `N - p` is composite — which is **not** a local `p`-adic property (`p < N, p ∤ N ⇒ gcd(N - p, p) = 1`).

---

## 3. What Is Kernel-Checked in Each Wave

### Wave 1 — `Goldbach.ArakelovBostGoldbach` (`GB-B002-ARAKELOV-BOST-GOLDBACH`)
1. **Arakelov / Product-Formula Goldbach Criterion:** For any nonzero `a : ℤ`, `b > 0`, if
   $$\sum_{\substack{p \mid b,\ p\text{ prime} \\ \neg(p < N \wedge (N-p)\text{ prime})}} v_p(b)\log p < -\log\!\left(\frac{|a|}{b}\right),$$
   then `∃ p q, p.Prime ∧ q.Prime ∧ p + q = N`.
2. **Bost-Slope / `TwistedLattice` Index-Direction Criterion:** If `0 ≤ c + 2δ`, `δ ≤ ∑_{p<N} e(p) log p`, and the composite-partner pole budget `< -c / 2`, then Binary Goldbach holds for `N`.
3. **Bost-Slope / `MainInequality` Jet-Divisibility Dual Criterion:** If `0 ≤ c + 2δ ≤ M - ∑_{p<N} (w(p) - g(p)) log p` with `g(p) = 0` on non-Goldbach primes and `M < ∑_{p<N} w(p) log p`, then Binary Goldbach holds for `N`.
4. **Reflected Gelfond–Schnirelmann Partial-Fraction Decoupling Obstruction:** For EVERY `N ≥ 2` and EVERY integer weight `c : ℕ → ℤ`, `N · lcm(1..N-1)` clears `∑_{k=1}^{N-1} c(k) / (k(N - k))` to an integer — completely independently of Goldbach pairs (via `N/(k(N-k)) = 1/k + 1/(N-k)`).
5. **Local-at-`p` Invisibility, Chebyshev Budget Split, and Concrete `N = 20` Witness:**
   - `p.Prime → p < N → ¬ p ∣ N → Nat.Coprime (N - p) p`.
   - Exact Chebyshev budget split `θ(N - 1) = G(N) + C(N)`.
   - Concrete witness: `∑_{k=1}^{19} (-1)^k C(18, k-1) / (k(20-k)) = -1/190`, and every prime divisor of `190` (`2, 5, 19`) has composite/unit partner `20 - p ∈ {18, 15, 1}` (zero Goldbach primes in denominator).

**Companion Python Experiment (Composite-Partner Contamination):**
- At `N = 200,000`: `θ(N) = 199,518.97`, Goldbach prime-pair budget `G(N) = 31,657.45` (`15.87%` of `θ(N)`, shrinking like `O(1/log N)`).
- Even after sifting `N - p` to `P^-(N - p) > N^(1/3)` (Chen threshold): `B_(1/3)(N) = 48,085.43`, of which Chen `P_2` semiprimes still occupy `34.16%`.

### Wave 2 — `Goldbach.PostGrhShortIntervalGoldbach` (`GB-B002-POST-GRH-SHORT-INTERVAL`)
1. **H3 Reflection-Energy Identities (upgraded to `v4.36.0`):** `U_N = E_+ - E_-` and `E_+ + E_- = ∑ h_j^2`.
2. **Centered Goldbach Expansion (`v4.36.0`):** `R_N = U_N + 2κ ∑_{coprime} a_j - κ N` for every `N > 1`.
3. **Elementary Universal Prime-Power Excess & H3 Bridge:**
   - `∑_{1 ≤ m ≤ M, ¬m.Prime} Λ(m) ≤ √M · log M` for ALL `M ≥ 2` (pure `Nat.log` fiberwise proof; zero Chebyshev/Rosser–Schoenfeld input).
   - `R_2(m) - R_prime(m) ≤ 2 √m (log m)^2` for ALL `m ≥ 2`.
   - Exact H3 ⇒ Binary Goldbach reduction bridge (`U_N + 2κ ψ_unit(N) - κ N > 2 √N (log N)^2 ⇒ ∃ p q prime, p + q = N`).
4. **Positive Post-Nov-2026 Theorem — Explicit RH ⇒ Short-Interval Binary Goldbach:**
   From ANY explicit RH Chebyshev bound `|ψ(x) - x| ≤ C √x (log x)^2` for `x ≥ 74` (e.g., Schoenfeld `C = 1/(8π) ≈ 0.0398`, made unconditional by Alpöge's Nov 2026 RH proof), for every even `N ≥ 200` and `H ≥ 1` above the explicit `H ≫ C √(N + 2H) (log(N + 2H))^2` threshold, there exists `t < H` and primes `p, q` with `N + 2t = p + q`.

### Wave 3 — `Goldbach.PostGrhMinorArcL2Wall` (`GB-B002-POST-GRH-MINOR-ARC-L2-WALL`)
1. **Exact Parseval Identity:** `∫_a^{a+1} ‖∑_{n=1}^N f(n) e(n α)‖^2 dα = ∑_{n=1}^N f(n)^2`.
2. **Exact Single-Arc Dual `L^2` Cap:** For all `N, q, Q ≥ 1`, `∫_{-1/(2qQ)}^{1/(2qQ)} ‖V_N(β)‖^2 dβ ≤ min(N, N^2 / (q Q))`.
3. **Universal Disjoint Major-Arc `L^2` Ceiling (for EVERY `Q ≥ 1`, including `Q > √N`!):**
   Proved via the exact multiplicative identity `q / φ(q) = ∑_{d ∣ q} μ(d)^2 / φ(d)`, elementary `n ≤ 2 φ(n)^2`, telescoping `1/(d√d) ≤ 2/√(d-1) - 2/√d`, `∑_{d≤X} μ(d)^2/(d φ(d)) ≤ 5/2`, Abel summation tail `∑_{H<q≤Q} 1/(q φ(q)) ≤ 5/H`, and `4 ∤ m` harmonic exclusion:
   $$\sum_{q=1}^Q \frac{\mu(q)^2}{\varphi(q)} \int_{-1/(2qQ)}^{1/(2qQ)} \|V_N(\beta)\|^2\,d\beta \le \frac{15}{16}\, N \log N + 15\, N \qquad (\forall N \ge 4,\ \forall Q \ge 1).$$
4. **Minor-Arc `L^2` Deficit Exceeds Any Linear Main Term `c · N`:** Whenever `θ(N) - θ(K) ≥ (49/50) N`, `log K ≥ (49/50) log N`, and `log N > 50(c + 15)`, the unexplained `L^2` mass strictly exceeds `c · N` for EVERY `Q ≥ 1` (since `(49/50)^2 - 15/16 = 229/10000 > 1/50`). Thus even post-GRH (Nov 2026) and even with an Elliott–Halberstam oracle at arbitrary cutoff `Q`, unsigned minor-arc `L^2` bounds can **never** prove pointwise Binary Goldbach (`E(X) = 0`): phase cancellation on minor arcs is mathematically indispensable.

---

## 4. Exact Reproduction Commands

```bash
# Wave 1
python3 attack/checker/check.py file attack/lean/Goldbach/ArakelovBostGoldbach.lean
PATH="$HOME/.elan/bin:$PATH" python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/ArakelovBostGoldbach.lean \
  attack/audit/B002_ARAKELOV_BOST_GOLDBACH.statement check \
  --statement-import Mathlib.Data.Nat.Factorization.Basic \
  --statement-import Mathlib.Data.Nat.Prime.Basic \
  --statement-import Mathlib.Data.Nat.Choose.Basic \
  --statement-import Mathlib.Algebra.GCDMonoid.Finset \
  --statement-import Mathlib.Analysis.SpecialFunctions.Log.Basic \
  --statement-import Mathlib.Tactic.Linarith \
  --statement-import Mathlib.Tactic.FieldSimp \
  --statement-import Mathlib.Tactic.Positivity \
  --statement-import Mathlib.Tactic.Ring \
  --statement-import Mathlib.Tactic.NormNum

# Wave 2
python3 attack/checker/check.py file attack/lean/Goldbach/PostGrhShortIntervalGoldbach.lean
PATH="$HOME/.elan/bin:$PATH" python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/PostGrhShortIntervalGoldbach.lean \
  attack/audit/B002_POST_GRH_SHORT_INTERVAL.statement check \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt \
  --statement-import Mathlib.Data.Nat.Totient \
  --statement-import Mathlib.Data.Nat.Log \
  --statement-import Mathlib.Data.Nat.Sqrt \
  --statement-import Mathlib.Analysis.SpecialFunctions.Log.Basic \
  --statement-import Mathlib.Tactic.Linarith \
  --statement-import Mathlib.Tactic.FieldSimp \
  --statement-import Mathlib.Tactic.Positivity \
  --statement-import Mathlib.Tactic.Ring

# Wave 3
python3 attack/checker/check.py file attack/lean/Goldbach/PostGrhMinorArcL2Wall.lean
PATH="$HOME/.elan/bin:$PATH" python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/PostGrhMinorArcL2Wall.lean \
  attack/audit/B002_POST_GRH_MINOR_ARC_L2_WALL.statement check \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Moebius \
  --statement-import Mathlib.Data.Nat.Totient \
  --statement-import Mathlib.Data.Nat.Sqrt \
  --statement-import Mathlib.Data.Nat.Factorization.Basic \
  --statement-import Mathlib.Analysis.SpecialFunctions.Log.Basic \
  --statement-import Mathlib.Analysis.SpecialFunctions.ExpDeriv \
  --statement-import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic \
  --statement-import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic \
  --statement-import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus \
  --statement-import Mathlib.Tactic.Linarith \
  --statement-import Mathlib.Tactic.FieldSimp \
  --statement-import Mathlib.Tactic.Positivity \
  --statement-import Mathlib.Tactic.Ring \
  --statement-import Mathlib.Tactic.NormNum
```

---

## 5. Honest Verdict

**Binary (Strong) Goldbach (`B-002` / Issue #2) remains OPEN.** Neither Alpöge's Nov 2026 Lean 4 proof of RH/GRH nor its Bost-slope / Arakelov / `TwistedLattice` / Gelfond–Schnirelmann product-formula mechanism resolves `E(X) = 0`:
- RH/GRH delivers short-interval Goldbach at length `H ≫ √N log^2 N` (`PostGrhShortIntervalGoldbach`) and exceptional-set `E(X) ≪ √X log^3 X` (`BinaryExceptionalFull`), not `H = 1` / `E(X) = 0`.
- Disjoint major-arc `L^2` models leave at least `(1/50) N log N - 15 N` unexplained for EVERY cutoff `Q ≥ 1` (`PostGrhMinorArcL2Wall`).
- Product-formula / Bost-slope routes require suppressing composite partners `N - p`, which are locally invisible in `ℤ_p` and contaminate `(1 - O(1/log N))` of the Chebyshev budget (`ArakelovBostGoldbach`).
- Closing `B-002` requires a genuinely new mechanism delivering **pointwise signed minor-arc phase cancellation** (`H3` / `B-010` / `B-011`) or **global bilinear prime-pair divisibility**.
