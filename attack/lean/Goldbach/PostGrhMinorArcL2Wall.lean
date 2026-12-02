import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Universal Disjoint Major-Arc `L^2` Ceiling & Minor-Arc Deficit Wall (`B-002`)

Proves unconditionally on Lean `v4.36.0` (using real Mathlib `intervalIntegral`, `Complex.exp`,
`ArithmeticFunction.vonMangoldt`, `ArithmeticFunction.moebius`, and `Nat.totient`) that **for EVERY
major-arc cutoff `Q ≥ 1`** (whether `Q ≤ √N` or `Q > √N`), the disjoint Farey/Dirichlet major-arc
model captures strictly less than `15/16 · N log N + 15 N` of the total `L^2` mass
`∫_0^1 ‖S_N(α)‖^2 dα = ∑_{n=1}^N Λ(n)^2 ~ N log N`:

1. `parseval_exponential_sum_L2`: Exact Parseval identity on `[0, 1]` for any real-weighted
   exponential sum `∑_{n=1}^N a(n) e(n α)`, and on `[-1/2, 1/2]` for `V_N(β) = ∑_{n=1}^N e(n β)`.
2. `single_arc_dual_L2_cap`: For every `N, q, Q ≥ 1`,
   `∫_{-1/(2qQ)}^{1/(2qQ)} ‖V_N(β)‖^2 dβ ≤ min N (N^2 / (q Q))`.
3. `universal_disjoint_major_arc_L2_ceiling`: For EVERY `N ≥ 4` and EVERY `Q ≥ 1`,
   `∑_{q=1}^Q (μ(q)^2 / φ(q)) · ∫_{-1/(2qQ)}^{1/(2qQ)} ‖V_N(β)‖^2 dβ ≤ (15/16) N log N + 15 N`.
4. `minor_arc_L2_deficit_exceeds_main_term`: Consequently, for any target linear Goldbach main
   term `c · N` (such as `2 C_2 N ≈ 1.32032 N` on powers of two), whenever `θ(N) - θ(K) ≥ (49/50) N`
   and `log K ≥ (49/50) log N` with `log N > 50 (c + 15)`, the unexplained `L^2` mass
   `∫_0^1 ‖S_N(α)‖^2 dα - ∑_{q=1}^Q (μ(q)^2 / φ(q)) ∫_{-1/(2qQ)}^{1/(2qQ)} ‖V_N(β)‖^2 dβ`
   strictly exceeds `c · N` for EVERY `Q ≥ 1`. Thus even post-GRH (Nov 2026) and even with an
   Elliott–Halberstam oracle at any cutoff `Q`, unsigned minor-arc `L^2` bounds can never establish
   pointwise Binary Goldbach (`E(X) = 0`): phase cancellation on minor arcs is indispensable.
-/

namespace GoldbachPostGrhMinorArcL2

open Finset Real Complex ArithmeticFunction

/-! ### Part 1: Exact Parseval & Single-Arc `L^2` Dual Cap -/

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_int := intervalIntegrable_finset_sum s f a b (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hsum_eq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [hsum_eq, intervalIntegral.integral_add hi_int hs_int, Finset.sum_insert hi,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma integral_exp_two_pi_I_mul (k : ℤ) (a : ℝ) :
    ∫ α in a..(a + 1), Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv :
        ∀ x ∈ Set.uIcc a (a + 1),
          HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
            (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (x : ℂ)) * c) x := h1.cexp
      simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by
      fun_prop
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        MeasureTheory.volume a (a + 1) :=
      hcont.intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hper : Complex.exp (c * ((a + 1 : ℝ) : ℂ)) = Complex.exp (c * (a : ℂ)) := by
      have hrew : c * ((a + 1 : ℝ) : ℂ) = c * (a : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [c]
        push_cast
        ring
      rw [hrew, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hgoal : ∫ α in a..(a + 1), Complex.exp (c * (α : ℂ)) = 0 := by
      rw [hftc, hper, sub_self]
    simpa [c, mul_assoc] using hgoal

private lemma norm_sq_sum_exp (N : ℕ) (f : ℕ → ℝ) (α : ℝ) :
    ((‖∑ n ∈ Finset.Icc 1 N, (f n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ((f m * f n : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
  let S : ℂ := ∑ n ∈ Finset.Icc 1 N, (f n : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))
  have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  have hconj :
      starRingEnd ℂ S = ∑ n ∈ Finset.Icc 1 N, (f n : ℂ) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) := by
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 2
    simp only [map_ofNat, Complex.conj_I, map_natCast]
    ring
  rw [hconj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  have hexp :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ)) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - (n : ℂ)) * (α : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    (f m : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ)) *
        ((f n : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))))
        = (f m : ℂ) * (f n : ℂ) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ)) *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))) := by ring
    _ = (f m : ℂ) * (f n : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - (n : ℂ)) * (α : ℂ)) := by
          rw [hexp]

private lemma parseval_unit_interval (N : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    ∫ α in a..(a + 1),
      ‖∑ n ∈ Finset.Icc 1 N, (f n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, (f n) ^ 2 := by
  have hcast :
      ((∫ α in a..(a + 1),
        ‖∑ n ∈ Finset.Icc 1 N, (f n : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ Finset.Icc 1 N, (f n) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hrew :
        (fun α : ℝ =>
          ((‖∑ n ∈ Finset.Icc 1 N, (f n : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
        (fun α : ℝ =>
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ((f m * f n : ℝ) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (α : ℂ))) := by
      funext α
      exact norm_sq_sum_exp N f α
    rw [hrew, intervalIntegral_finset_sum]
    · trans (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ((f m * f n : ℝ) : ℂ) * if ((m : ℤ) - (n : ℤ)) = 0 then (1 : ℂ) else 0)
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral_finset_sum]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_mul]
        · intro n _
          exact (by fun_prop : Continuous fun α : ℝ =>
            ((f m * f n : ℝ) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (α : ℂ))).intervalIntegrable _ _
      · push_cast
        refine Finset.sum_congr rfl fun m hm => ?_
        have hinner :
            ∑ n ∈ Finset.Icc 1 N,
              ((f m : ℂ) * (f n : ℂ)) * (if (m : ℤ) - (n : ℤ) = 0 then (1 : ℂ) else 0) =
              (f m : ℂ) ^ 2 := by
          have hpt :
              ∀ n ∈ Finset.Icc 1 N,
                ((f m : ℂ) * (f n : ℂ)) * (if (m : ℤ) - (n : ℤ) = 0 then (1 : ℂ) else 0) =
                  if n = m then (f m : ℂ) ^ 2 else 0 := by
            intro n _
            by_cases hnm : n = m
            · subst hnm; simp [sq]
            · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
              simp [hnm, hsub]
          rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' (Finset.Icc 1 N) m]
          simp [hm]
        exact hinner
    · intro m _
      exact (by fun_prop : Continuous fun α : ℝ =>
        ∑ n ∈ Finset.Icc 1 N,
          ((f m * f n : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (α : ℂ))).intervalIntegrable _ _
  exact Complex.ofReal_injective hcast

private lemma single_arc_dual_L2_cap_aux (N q Q : ℕ) (hN : 1 ≤ N) (hq : 1 ≤ q) (hQ : 1 ≤ Q) :
    ∫ β in (-(1 / (2 * (q : ℝ) * (Q : ℝ))))..(1 / (2 * (q : ℝ) * (Q : ℝ))),
      ‖∑ n ∈ Finset.Icc 1 N,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))‖ ^ 2 ≤
      min (N : ℝ) ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ))) := by
  let δ : ℝ := 1 / (2 * (q : ℝ) * (Q : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδ_le : δ ≤ (1 : ℝ) / 2 := by
    dsimp [δ]
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h2 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hmul : (2 : ℝ) ≤ 2 * (q : ℝ) * (Q : ℝ) := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hmul
  let g : ℝ → ℝ := fun β =>
    ‖∑ n ∈ Finset.Icc 1 N, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))‖ ^ 2
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hg_nonneg : ∀ β : ℝ, 0 ≤ g β := fun β => sq_nonneg _
  refine le_min ?_ ?_
  · -- First bound: ≤ ∫_{-1/2}^{1/2} g = N
    have hsub : ∫ β in (-δ)..δ, g β ≤ ∫ β in (-(1 / 2 : ℝ))..((-(1 / 2 : ℝ)) + 1), g β := by
      have h1 : ∫ β in (-δ)..δ, g β ≤ ∫ β in (-(1 / 2 : ℝ))..δ, g β := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / 2 : ℝ)) (-δ))
          (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
        have hnn : 0 ≤ ∫ β in (-(1 / 2 : ℝ))..(-δ), g β :=
          intervalIntegral.integral_nonneg (by linarith) fun x _ => hg_nonneg x
        linarith
      have h2 : ∫ β in (-(1 / 2 : ℝ))..δ, g β ≤
          ∫ β in (-(1 / 2 : ℝ))..((-(1 / 2 : ℝ)) + 1), g β := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / 2 : ℝ)) δ)
          (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) δ ((-(1 / 2 : ℝ)) + 1))
        have hnn : 0 ≤ ∫ β in δ..((-(1 / 2 : ℝ)) + 1), g β :=
          intervalIntegral.integral_nonneg (by linarith) fun x _ => hg_nonneg x
        linarith
      exact h1.trans h2
    have hparseval := parseval_unit_interval N (fun _ => (1 : ℝ)) (-(1 / 2 : ℝ))
    have hsum1 : ∑ _n ∈ Finset.Icc 1 N, ((1 : ℝ) ^ 2) = (N : ℝ) := by simp
    have hg_eq :
        (∫ β in (-(1 / 2 : ℝ))..((-(1 / 2 : ℝ)) + 1), g β) = (N : ℝ) := by
      simpa [g, hsum1] using hparseval
    exact hsub.trans_eq hg_eq
  · -- Second bound: pointwise g(β) ≤ N^2 on interval of length 2δ = 1/(qQ)
    have hpt : ∀ β ∈ Set.Icc (-δ) δ, g β ≤ (N : ℝ) ^ 2 := by
      intro β _
      have hnorm :
          ‖∑ n ∈ Finset.Icc 1 N,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))‖ ≤ (N : ℝ) := by
        calc ‖∑ n ∈ Finset.Icc 1 N,
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))‖
            ≤ ∑ n ∈ Finset.Icc 1 N,
                ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))‖ :=
              norm_sum_le _ _
          _ = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              have hrew : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ) =
                  (((2 * Real.pi * (n : ℝ) * β : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [hrew, Complex.norm_exp_ofReal_mul_I]
          _ = (N : ℝ) := by simp
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hint_le : ∫ β in (-δ)..δ, g β ≤ ∫ _β in (-δ)..δ, ((N : ℝ) ^ 2) :=
      intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith)
        (hg_cont.intervalIntegrable _ _) intervalIntegrable_const hpt
    have hconst : ∫ _β in (-δ)..δ, ((N : ℝ) ^ 2) = (N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp [δ]
      field_simp [hq_pos.ne', hQ_pos.ne']
      ring
    exact hint_le.trans_eq hconst

/-! ### Part 2: Elementary Totient & Harmonic Bounds -/

open scoped ArithmeticFunction.Moebius

private lemma nat_le_two_mul_totient_sq : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * (n.totient) ^ 2 := by
  have hodd : ∀ m : ℕ, 1 ≤ m → Odd m → m ≤ (m.totient) ^ 2 := by
    intro m
    refine Nat.strongRecOn m ?_
    intro n ih hn hodd_n
    by_cases hn1 : n = 1
    · subst hn1; norm_num
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : Odd p := hodd_n.of_dvd_nat hp_dvd
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        rcases hp_odd with ⟨r, hr⟩
        omega
      let k := n.factorization p
      have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      let r := n / p ^ k
      have hnr : n = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
      have hcop : Nat.Coprime (p ^ k) r := by
        have hndvd : ¬ p ∣ r := by
          intro hpr
          have hdvd2 : p ^ (k + 1) ∣ n := by
            rw [hnr, pow_succ]
            exact mul_dvd_mul_left (p ^ k) hpr
          have hle := Nat.Prime.pow_dvd_iff_le_factorization hp (by omega : n ≠ 0) |>.mp hdvd2
          omega
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 => by
        rw [hr0, mul_zero] at hnr
        omega
      have hr_lt : r < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc r = 1 * r := (one_mul r).symm
          _ < p ^ k * r := Nat.mul_lt_mul_of_pos_right hpk_gt1 hr_pos
          _ = n := hnr.symm
      have hr_odd : Odd r := hodd_n.of_dvd_nat ⟨p ^ k, by rw [hnr, mul_comm]⟩
      have ihr : r ≤ (r.totient) ^ 2 := ih r hr_lt hr_pos hr_odd
      have hpk_bound : p ^ k ≤ ((p ^ k).totient) ^ 2 := by
        rw [Nat.totient_prime_pow hp hk1]
        have hstep1 : p ≤ (p - 1) ^ 2 := by
          have hp_sub : p = (p - 1) + 1 := by omega
          have hge2 : 2 ≤ p - 1 := by omega
          nlinarith
        have hstep2 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
        calc p ^ k = p ^ (k - 1) * p := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hstep2 hstep1
          _ = (p ^ (k - 1) * (p - 1)) ^ 2 := (mul_pow _ _ 2).symm
      rw [hnr, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul hpk_bound ihr
  intro n hn
  let a := n.factorization 2
  have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  let m := n / 2 ^ a
  have hnm : n = 2 ^ a * m := (Nat.mul_div_cancel' h2a_dvd).symm
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
    rw [hm0, mul_zero] at hnm
    omega
  have hm_not2 : ¬ 2 ∣ m := by
    intro h2m
    have hdvd2 : 2 ^ (a + 1) ∣ n := by
      rw [hnm, pow_succ]
      exact mul_dvd_mul_left (2 ^ a) h2m
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : n ≠ 0)).mp hdvd2
    omega
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp (fun he => hm_not2 (even_iff_two_dvd.mp he))
  have hcop : Nat.Coprime (2 ^ a) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm_not2).pow_left a
  have h2a_bound : 2 ^ a ≤ 2 * ((2 ^ a).totient) ^ 2 := by
    by_cases ha0 : a = 0
    · rw [ha0]; norm_num
    · rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < a)]
      have h1 : 2 - 1 = 1 := rfl
      rw [h1, mul_one]
      have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow]
      exact Nat.mul_le_mul_left 2 (Nat.le_self_pow (by norm_num) _)
  rw [hnm, Nat.totient_mul hcop, mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul h2a_bound (hodd m hm_pos hm_odd)

private lemma sqrt_div_two_le_totient {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt ((d : ℝ) / 2) ≤ (d.totient : ℝ) := by
  have hnat : (d : ℝ) / 2 ≤ ((d.totient : ℝ)) ^ 2 := by
    have h := nat_le_two_mul_totient_sq d hd
    have h' : (d : ℝ) ≤ 2 * ((d.totient : ℝ)) ^ 2 := by exact_mod_cast h
    linarith
  calc Real.sqrt ((d : ℝ) / 2)
      ≤ Real.sqrt (((d.totient : ℝ)) ^ 2) := Real.sqrt_le_sqrt hnat
    _ = (d.totient : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

private lemma inv_mul_sqrt_le_diff (d : ℕ) (hd : 2 ≤ d) :
    1 / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
      2 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 2 / Real.sqrt (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsd1 : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd1_pos
  have hsd1_le : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d 1)
  have hdiff_eq :
      2 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 2 / Real.sqrt (d : ℝ) =
        2 / (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
          (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))) := by
    have hsum_pos : 0 < Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) := by positivity
    have hsq_diff : (Real.sqrt (d : ℝ)) ^ 2 - (Real.sqrt ((d - 1 : ℕ) : ℝ)) ^ 2 = 1 := by
      rw [Real.sq_sqrt hd_pos.le, Real.sq_sqrt hd1_pos.le]
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      linarith
    field_simp [hsd.ne', hsd1.ne', hsum_pos.ne']
    nlinarith
  rw [hdiff_eq]
  have hden_le :
      Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
        (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) ≤
      2 * ((d : ℝ) * Real.sqrt (d : ℝ)) := by
    have h1 : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
      calc Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ)
          ≤ Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right hsd1_le hsd.le
        _ = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    have h2 : Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
      linarith
    have hmul := mul_le_mul h1 h2 (by positivity) hd_pos.le
    linarith
  have hden_pos :
      0 < Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
        (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) := by positivity
  rw [div_le_div_iff₀ (by positivity) hden_pos]
  linarith

private lemma sum_inv_mul_sqrt_tail (K X : ℕ) (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Ioc K X, 1 / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤ 2 / Real.sqrt (K : ℝ) := by
  by_cases hKX : X ≤ K
  · have hemp : Finset.Ioc K X = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hlt : K < X := by omega
    have hstep :
        ∑ d ∈ Finset.Ioc K X, 1 / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
          ∑ d ∈ Finset.Ioc K X,
            (2 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 2 / Real.sqrt (d : ℝ)) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [Finset.mem_Ioc] at hd
      exact inv_mul_sqrt_le_diff d (by omega)
    have htele :
        ∑ d ∈ Finset.Ioc K X,
          (2 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 2 / Real.sqrt (d : ℝ)) =
        2 / Real.sqrt (K : ℝ) - 2 / Real.sqrt (X : ℝ) := by
      let m := X - K
      have hm : X = K + m := by omega
      rw [hm]
      clear hm hlt hKX hstep
      induction m with
      | zero => simp
      | succ n ih =>
        have hsplit : Finset.Ioc K (K + (n + 1)) = insert (K + (n + 1)) (Finset.Ioc K (K + n)) := by
          ext x
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hnotmem : K + (n + 1) ∉ Finset.Ioc K (K + n) := by
          simp only [Finset.mem_Ioc]
          omega
        rw [hsplit, Finset.sum_insert hnotmem, ih]
        have hsub : K + (n + 1) - 1 = K + n := by omega
        rw [hsub]
        ring
    have hnn : 0 ≤ 2 / Real.sqrt (X : ℝ) := by positivity
    linarith

private lemma moebius_sq_le_one (d : ℕ) : (((μ d : ℤ) ^ 2 : ℤ) : ℝ) ≤ 1 := by
  by_cases hsf : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    have hsq : ∀ t : ℕ, ((-1 : ℤ) ^ t) ^ 2 = 1 := fun t => by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hsq]
    norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    norm_num

private lemma sum_mu_sq_div_mul_totient_le (X : ℕ) :
    ∑ d ∈ Finset.Icc 1 X, (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 5 / 2 := by
  classical
  let f : ℕ → ℝ := fun d => (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ))
  have hf_nn : ∀ d, 0 ≤ f d := fun d => by
    dsimp [f]
    positivity
  have hsplit :
      ∑ d ∈ Finset.Icc 1 X, f d ≤
        (∑ d ∈ Finset.Icc 1 25, f d) + (∑ d ∈ Finset.Ioc 25 X, f d) := by
    have hsub : Finset.Icc 1 X ⊆ Finset.Icc 1 25 ∪ Finset.Ioc 25 X := by
      intro d hd
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hd ⊢
      omega
    have hdisj : Disjoint (Finset.Icc 1 25) (Finset.Ioc 25 X) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_Icc] at hd1
      rw [Finset.mem_Ioc] at hd2
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => hf_nn d).trans_eq
      (Finset.sum_union hdisj)
  have hhead : ∑ d ∈ Finset.Icc 1 25, f d ≤ 191 / 100 := by
    have hsf_eval :
        ∀ d ∈ Finset.Icc (1 : ℕ) 25,
          f d ≤
            (if d ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23} : Finset ℕ)
              then (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) else 0) := by
      intro d hd
      have hbad : ∀ n : ℕ, n ∈ ({4, 8, 9, 12, 16, 18, 20, 24, 25} : Finset ℕ) → ¬ Squarefree n := by
        intro n hn hsf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (hsf 2 ⟨1, by norm_num⟩) (by decide)
        · exact absurd (hsf 2 ⟨2, by norm_num⟩) (by decide)
        · exact absurd (hsf 3 ⟨1, by norm_num⟩) (by decide)
        · exact absurd (hsf 2 ⟨3, by norm_num⟩) (by decide)
        · exact absurd (hsf 2 ⟨4, by norm_num⟩) (by decide)
        · exact absurd (hsf 3 ⟨2, by norm_num⟩) (by decide)
        · exact absurd (hsf 2 ⟨5, by norm_num⟩) (by decide)
        · exact absurd (hsf 2 ⟨6, by norm_num⟩) (by decide)
        · exact absurd (hsf 5 ⟨1, by norm_num⟩) (by decide)
      by_cases hmem : d ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23} : Finset ℕ)
      · simp only [hmem, ↓reduceIte, f]
        exact div_le_div_of_nonneg_right (moebius_sq_le_one d) (by positivity)
      · simp only [hmem, ↓reduceIte, f]
        have hmbad : d ∈ ({4, 8, 9, 12, 16, 18, 20, 24, 25} : Finset ℕ) := by
          rw [Finset.mem_Icc] at hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          omega
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hbad d hmbad)]
        simp
    have h2 := Finset.sum_le_sum hsf_eval
    have hsub2 : ({1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23} : Finset ℕ) ⊆
        Finset.Icc 1 25 := by decide
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub2] at h2
    have hnum :
        ∑ d ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23} : Finset ℕ),
          (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 191 / 100 := by
      have ht1 : Nat.totient 1 = 1 := by decide
      have ht2 : Nat.totient 2 = 1 := by decide
      have ht3 : Nat.totient 3 = 2 := by decide
      have ht5 : Nat.totient 5 = 4 := by decide
      have ht6 : Nat.totient 6 = 2 := by decide
      have ht7 : Nat.totient 7 = 6 := by decide
      have ht10 : Nat.totient 10 = 4 := by decide
      have ht11 : Nat.totient 11 = 10 := by decide
      have ht13 : Nat.totient 13 = 12 := by decide
      have ht14 : Nat.totient 14 = 6 := by decide
      have ht15 : Nat.totient 15 = 8 := by decide
      have ht17 : Nat.totient 17 = 16 := by decide
      have ht19 : Nat.totient 19 = 18 := by decide
      have ht21 : Nat.totient 21 = 12 := by decide
      have ht22 : Nat.totient 22 = 10 := by decide
      have ht23 : Nat.totient 23 = 22 := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Nat.reduceEqDiff, or_self, not_false_eq_true,
        ht1, ht2, ht3, ht5, ht6, ht7, ht10, ht11, ht13, ht14, ht15, ht17, ht19, ht21, ht22, ht23]
      norm_num
    exact h2.trans hnum
  have htail : ∑ d ∈ Finset.Ioc 25 X, f d ≤ 59 / 100 := by
    have hterm :
        ∀ d ∈ Finset.Ioc 25 X, f d ≤ Real.sqrt 2 * (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
      intro d hd
      rw [Finset.mem_Ioc] at hd
      dsimp [f]
      have hmu_le : (((μ d : ℤ) ^ 2 : ℤ) : ℝ) ≤ 1 := moebius_sq_le_one d
      have htot := sqrt_div_two_le_totient (by omega : 1 ≤ d)
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have htot_pos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
      have hden : Real.sqrt (d : ℝ) / Real.sqrt 2 ≤ (d.totient : ℝ) := by
        simpa [Real.sqrt_div hd_pos.le] using htot
      calc (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ))
          ≤ 1 / ((d : ℝ) * (d.totient : ℝ)) :=
            div_le_div_of_nonneg_right hmu_le (by positivity)
        _ ≤ 1 / ((d : ℝ) * (Real.sqrt (d : ℝ) / Real.sqrt 2)) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hden hd_pos.le)
        _ = Real.sqrt 2 * (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
            field_simp [hd_pos.ne', hsd_pos.ne', hs2_pos.ne']
    have hsum1 := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have hsum2 := hsum1.trans (mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_tail 25 X (by omega))
      (Real.sqrt_nonneg 2))
    have h25 : Real.sqrt (25 : ℝ) = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show ((25 : ℕ) : ℝ) = (25 : ℝ) by norm_num, h25] at hsum2
    have hrt2 : Real.sqrt 2 ≤ 142 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  linarith

private lemma totient_ratio_eq_sum_divisors :
    ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) / (q.totient : ℝ) =
        ∑ d ∈ q.divisors, (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ) := by
  intro q
  refine Nat.strongRecOn q ?_
  intro n ih hn
  by_cases hn1 : n = 1
  · subst hn1
    simp [Nat.divisors_one]
  · let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    let k := n.factorization p
    have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ k
    have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
      rw [hm0, mul_zero] at hnm
      omega
    have hm_lt : m < n := by
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      calc m = 1 * m := (one_mul m).symm
        _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
        _ = n := hnm.symm
    have hndvd : ¬ p ∣ m := by
      intro hpm
      have hdvd2 : p ^ (k + 1) ∣ n := by
        rw [hnm, pow_succ]
        exact mul_dvd_mul_left (p ^ k) hpm
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega : n ≠ 0)).mp hdvd2
      omega
    have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
    -- LHS factorization
    have hlhs : (n : ℝ) / (n.totient : ℝ) =
        (1 + 1 / ((p - 1 : ℕ) : ℝ)) * ((m : ℝ) / (m.totient : ℝ)) := by
      rw [hnm, Nat.totient_mul hcop, Nat.totient_prime_pow hp hk1]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hp.two_le; omega)
      have hmtot_pos : (0 : ℝ) < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
      have hpow_eq : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have hp_sub : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
        rw [Nat.cast_sub hp.pos, Nat.cast_one]; ring
      push_cast
      rw [hpow_eq]
      field_simp [hp_pos.ne', hp1_pos.ne', hmtot_pos.ne']
      linarith
    -- RHS factorization via coprime divisors
    have hrhs_pk :
        ∑ d ∈ (p ^ k).divisors, (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ) =
          1 + 1 / ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.divisors_prime_pow hp]
      have hfin :
          ∑ j ∈ Finset.range (k + 1),
            (((μ (p ^ j) : ℤ) ^ 2 : ℤ) : ℝ) / ((p ^ j).totient : ℝ) =
          1 + 1 / ((p - 1 : ℕ) : ℝ) := by
        have h01 : Finset.range (k + 1) =
            insert 0 (insert 1 ((Finset.range (k + 1)).filter (fun j => 2 ≤ j))) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]
          omega
        rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hrest :
            ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ≤ j),
              (((μ (p ^ j) : ℤ) ^ 2 : ℤ) : ℝ) / ((p ^ j).totient : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter] at hj
          have hnsf : ¬ Squarefree (p ^ j) := by
            intro hsf
            have hd2 : p * p ∣ p ^ j := by
              rw [← sq]
              exact Nat.pow_dvd_pow p hj.2
            exact hp.not_isUnit (hsf p hd2)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]
          simp
        rw [hrest, add_zero, pow_zero, pow_one, ArithmeticFunction.moebius_apply_one,
          ArithmeticFunction.moebius_apply_prime hp, Nat.totient_one, Nat.totient_prime hp]
        norm_num
      have hinj : Set.InjOn (fun j : ℕ => p ^ j) ((Finset.range (k + 1)) : Set ℕ) := by
        intro a _ b _ hab
        exact Nat.pow_right_injective hp.two_le hab
      rw [Finset.sum_map]
      simpa using hfin
    have hrhs_mul :
        ∑ d ∈ n.divisors, (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ) =
          (∑ d1 ∈ (p ^ k).divisors, (((μ d1 : ℤ) ^ 2 : ℤ) : ℝ) / (d1.totient : ℝ)) *
          (∑ d2 ∈ m.divisors, (((μ d2 : ℤ) ^ 2 : ℤ) : ℝ) / (d2.totient : ℝ)) := by
      rw [hnm, Finset.sum_mul_sum, ← Finset.sum_product']
      symm
      refine Finset.sum_nbij (fun x : ℕ × ℕ => x.1 * x.2) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_product] at hx
        rw [Nat.mem_divisors]
        refine ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx.1) (Nat.dvd_of_mem_divisors hx.2), ?_⟩
        exact mul_ne_zero (pow_ne_zero k hp.ne_zero) (by omega)
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_product] at hx hy
        dsimp only at hxy
        have hx1 : x.1 ∣ p ^ k := Nat.dvd_of_mem_divisors hx.1
        have hx2 : x.2 ∣ m := Nat.dvd_of_mem_divisors hx.2
        have hy1 : y.1 ∣ p ^ k := Nat.dvd_of_mem_divisors hy.1
        have hy2 : y.2 ∣ m := Nat.dvd_of_mem_divisors hy.2
        have hc1 : Nat.Coprime x.1 y.2 := (hcop.coprime_dvd_left hx1).coprime_dvd_right hy2
        have hc2 : Nat.Coprime y.1 x.2 := (hcop.coprime_dvd_left hy1).coprime_dvd_right hx2
        have h1 : x.1 = y.1 := Nat.dvd_antisymm
          (hc1.dvd_of_dvd_mul_right ⟨x.2, hxy.symm⟩)
          (hc2.dvd_of_dvd_mul_right ⟨y.2, hxy⟩)
        have h2 : x.2 = y.2 := by
          have hx1_pos : 0 < x.1 := Nat.pos_of_mem_divisors hx.1
          rw [h1] at hxy
          exact Nat.eq_of_mul_eq_mul_left (by omega) hxy
        exact Prod.ext h1 h2
      · intro d hd
        rw [Finset.mem_coe, Nat.mem_divisors] at hd
        let a := Nat.gcd d (p ^ k)
        let b := Nat.gcd d m
        have ha_dvd : a ∣ p ^ k := Nat.gcd_dvd_right d (p ^ k)
        have hb_dvd : b ∣ m := Nat.gcd_dvd_right d m
        have hab_cop : Nat.Coprime a b := (hcop.coprime_dvd_left ha_dvd).coprime_dvd_right hb_dvd
        have hab_dvd_d : a * b ∣ d := hab_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        have hd_dvd_ab : d ∣ a * b := by
          have h1 : d ∣ d * d := dvd_mul_right d d
          have h2 : d ∣ d * (p ^ k) := dvd_mul_right d _
          have h3 : d ∣ d * m := dvd_mul_right d _
          have h4 : d ∣ p ^ k * m := hd.1
          -- Using gcd(d, p^k) * gcd(d, m) = gcd(d^2, d*m, d*p^k, p^k*m)
          have heq1 : a * b = Nat.gcd (d * b) (p ^ k * b) := (Nat.gcd_mul_right d b (p ^ k)).symm
          rw [heq1]
          refine Nat.dvd_gcd (dvd_mul_of_dvd_left dvd_rfl b) ?_
          have heq2 : p ^ k * b = Nat.gcd (p ^ k * d) (p ^ k * m) := (Nat.gcd_mul_left (p ^ k) d m).symm
          rw [heq2]
          exact Nat.dvd_gcd (dvd_mul_left d _) h4
        have hab_eq : a * b = d := Nat.dvd_antisymm hab_dvd_d hd_dvd_ab
        refine ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩), hab_eq⟩
        · exact Nat.mem_divisors.mpr ⟨ha_dvd, pow_ne_zero k hp.ne_zero⟩
        · exact Nat.mem_divisors.mpr ⟨hb_dvd, by omega⟩
      · intro x hx
        rw [Finset.mem_product] at hx
        have hc : Nat.Coprime x.1 x.2 :=
          (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx.1)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors hx.2)
        have hmu : μ (x.1 * x.2) = μ x.1 * μ x.2 :=
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
        rw [hmu, Nat.totient_mul hc]
        push_cast
        ring
    rw [hlhs, hrhs_mul, hrhs_pk, ih m hm_lt hm_pos]

private lemma sum_totient_ratio_le (X : ℕ) :
    ∑ q ∈ Finset.Icc 1 X, (q : ℝ) / (q.totient : ℝ) ≤ (5 / 2) * (X : ℝ) := by
  have h1 :
      ∑ q ∈ Finset.Icc 1 X, (q : ℝ) / (q.totient : ℝ) =
        ∑ q ∈ Finset.Icc 1 X,
          ∑ d ∈ q.divisors, (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ) :=
    Finset.sum_congr rfl fun q hq => totient_ratio_eq_sum_divisors q (Finset.mem_Icc.mp hq).1
  rw [h1]
  have hswap :
      ∑ q ∈ Finset.Icc 1 X,
        ∑ d ∈ q.divisors, (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ) =
      ∑ d ∈ Finset.Icc 1 X,
        (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ) *
          ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ)) := by
    have hrewrite :
        ∑ q ∈ Finset.Icc 1 X,
          ∑ d ∈ q.divisors, (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ) =
        ∑ q ∈ Finset.Icc 1 X,
          ∑ d ∈ Finset.Icc 1 X,
            if d ∣ q then (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_Icc] at hq
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, hq0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hq.1, (Nat.le_of_dvd hq.1 hdvd).trans hq.2⟩, hdvd⟩
      · rintro ⟨_, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hcard : ∀ d ∈ Finset.Icc 1 X,
      (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hsub : (Finset.Icc 1 X).filter (fun q => d ∣ q) ⊆
        (Finset.Icc 1 (X / d)).image (fun m => d * m) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq
      rcases hq.2 with ⟨m, rfl⟩
      rw [Finset.mem_image]
      refine ⟨m, Finset.mem_Icc.mpr ⟨?_, Nat.le_div_iff_mul_le hd.1 |>.mpr (by rw [mul_comm]; exact hq.1.2)⟩, rfl⟩
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hq
      omega
    have hc1 : ((Finset.Icc 1 X).filter (fun q => d ∣ q)).card ≤ X / d := by
      calc ((Finset.Icc 1 X).filter (fun q => d ∣ q)).card
          ≤ ((Finset.Icc 1 (X / d)).image (fun m => d * m)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / d)).card := Finset.card_image_le
        _ = X / d := by simp
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.1
    rw [le_div_iff₀ hd_pos]
    have hnat : (X / d) * d ≤ X := Nat.div_mul_le_self X d
    have hnat' : (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ) * (d : ℝ) ≤
        ((X / d : ℕ) : ℝ) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc1) hd_pos.le
    exact hnat'.trans (by exact_mod_cast hnat)
  calc ∑ d ∈ Finset.Icc 1 X,
          (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ) *
            ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 X,
          ((X : ℝ) / (d : ℝ)) * ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ)) :=
        Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hcard d hd) (by positivity)
    _ = (X : ℝ) * ∑ d ∈ Finset.Icc 1 X,
          (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (X : ℝ) * (5 / 2) := mul_le_mul_of_nonneg_left (sum_mu_sq_div_mul_totient_le X) (Nat.cast_nonneg X)
    _ = (5 / 2) * (X : ℝ) := by ring

private lemma sum_inv_mul_totient_tail_le (H Q : ℕ) (hH : 1 ≤ H) :
    ∑ q ∈ Finset.Ioc H Q, 1 / ((q : ℝ) * (q.totient : ℝ)) ≤ 5 / (H : ℝ) := by
  by_cases hHQ : Q ≤ H
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · let A : ℕ → ℝ := fun x => ∑ q ∈ Finset.Icc 1 x, (q : ℝ) / (q.totient : ℝ)
    have hA_le : ∀ x : ℕ, A x ≤ (5 / 2) * (x : ℝ) := sum_totient_ratio_le
    have hA_nn : ∀ x : ℕ, 0 ≤ A x := fun x => Finset.sum_nonneg fun _ _ => by positivity
    have hdiff : ∀ q : ℕ, 1 ≤ q →
        1 / ((q : ℝ) * (q.totient : ℝ)) = (A q - A (q - 1)) / ((q : ℝ) ^ 2) := by
      intro q hq
      have hsplit : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : q ∉ Finset.Icc 1 (q - 1) := by simp only [Finset.mem_Icc]; omega
      have hAq : A q = (q : ℝ) / (q.totient : ℝ) + A (q - 1) := by
        dsimp [A]; rw [hsplit, Finset.sum_insert hnm]
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htot_ne : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
      rw [hAq, add_sub_cancel_right]
      field_simp [hq_ne, htot_ne]
    -- Abel summation identity by induction on m = Q - H
    have habel : ∀ m : ℕ, 1 ≤ m →
        ∑ q ∈ Finset.Ioc H (H + m), (A q - A (q - 1)) / ((q : ℝ) ^ 2) =
          A (H + m) / (((H + m : ℕ) : ℝ) ^ 2) - A H / (((H + 1 : ℕ) : ℝ) ^ 2) +
            ∑ q ∈ Finset.Ioc H (H + m - 1),
              A q * (1 / ((q : ℝ) ^ 2) - 1 / (((q + 1 : ℕ) : ℝ) ^ 2)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0
          have h1 : Finset.Ioc H (H + 1) = {H + 1} := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          have h2 : Finset.Ioc H (H + 1 - 1) = ∅ := by
            rw [Nat.add_sub_cancel]; exact Finset.Ioc_eq_empty (not_lt.mpr le_rfl)
          rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, Nat.add_sub_cancel]
          ring
        · have hsplit1 : Finset.Ioc H (H + (n + 1)) =
              insert (H + (n + 1)) (Finset.Ioc H (H + n)) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnm1 : H + (n + 1) ∉ Finset.Ioc H (H + n) := by simp only [Finset.mem_Ioc]; omega
          have hsplit2 : Finset.Ioc H (H + (n + 1) - 1) =
              insert (H + n) (Finset.Ioc H (H + n - 1)) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnm2 : H + n ∉ Finset.Ioc H (H + n - 1) := by simp only [Finset.mem_Ioc]; omega
          rw [hsplit1, Finset.sum_insert hnm1, ih (by omega), hsplit2, Finset.sum_insert hnm2]
          have hsub : H + (n + 1) - 1 = H + n := by omega
          have hsucc : H + n + 1 = H + (n + 1) := by omega
          rw [hsub, hsucc]
          ring
    have hm_pos : 1 ≤ Q - H := by omega
    have hQm : Q = H + (Q - H) := by omega
    have hstep1 :
        ∑ q ∈ Finset.Ioc H Q, 1 / ((q : ℝ) * (q.totient : ℝ)) =
          A Q / ((Q : ℝ) ^ 2) - A H / (((H + 1 : ℕ) : ℝ) ^ 2) +
            ∑ q ∈ Finset.Ioc H (Q - 1),
              A q * (1 / ((q : ℝ) ^ 2) - 1 / (((q + 1 : ℕ) : ℝ) ^ 2)) := by
      have hrew :
          ∑ q ∈ Finset.Ioc H Q, 1 / ((q : ℝ) * (q.totient : ℝ)) =
            ∑ q ∈ Finset.Ioc H Q, (A q - A (q - 1)) / ((q : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun q hq => hdiff q (by rw [Finset.mem_Ioc] at hq; omega)
      rw [hrew]
      conv_lhs => rw [hQm]
      rw [habel (Q - H) hm_pos, ← hQm]
    rw [hstep1]
    have hterm_le :
        ∀ q ∈ Finset.Ioc H (Q - 1),
          A q * (1 / ((q : ℝ) ^ 2) - 1 / (((q + 1 : ℕ) : ℝ) ^ 2)) ≤
            5 * (1 / (q : ℝ) - 1 / ((q + 1 : ℕ) : ℝ)) := by
      intro q hq
      rw [Finset.mem_Ioc] at hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_nn : 0 ≤ 1 / ((q : ℝ) ^ 2) - 1 / (((q + 1 : ℕ) : ℝ) ^ 2) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (sq_pos_of_pos hq_pos)
          (pow_le_pow_left₀ hq_pos.le (by exact_mod_cast Nat.le_succ q) 2)
      have h1 := mul_le_mul_of_nonneg_right (hA_le q) hdiff_nn
      have h2 :
          (5 / 2) * (q : ℝ) * (1 / ((q : ℝ) ^ 2) - 1 / (((q + 1 : ℕ) : ℝ) ^ 2)) ≤
            5 * (1 / (q : ℝ) - 1 / ((q + 1 : ℕ) : ℝ)) := by
        push_cast
        have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hq_pos.ne', hq1_ne]
        nlinarith
      exact h1.trans h2
    have htele :
        ∑ q ∈ Finset.Ioc H (Q - 1), 5 * (1 / (q : ℝ) - 1 / ((q + 1 : ℕ) : ℝ)) ≤
          5 * (1 / ((H + 1 : ℕ) : ℝ) - 1 / (Q : ℝ)) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hsum_eq :
          ∀ m : ℕ,
            ∑ q ∈ Finset.Ioc H (H + m), (1 / (q : ℝ) - 1 / ((q + 1 : ℕ) : ℝ)) =
              if m = 0 then 0 else 1 / ((H + 1 : ℕ) : ℝ) - 1 / ((H + m + 1 : ℕ) : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ n ih =>
          have hsplit : Finset.Ioc H (H + (n + 1)) = insert (H + (n + 1)) (Finset.Ioc H (H + n)) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnm : H + (n + 1) ∉ Finset.Ioc H (H + n) := by simp only [Finset.mem_Ioc]; omega
          rw [hsplit, Finset.sum_insert hnm, ih]
          by_cases hn0 : n = 0
          · subst hn0; simp
          · simp only [hn0, Nat.succ_ne_zero, ↓reduceIte]
            have heq : H + n + 1 = H + (n + 1) := by omega
            rw [heq]
            ring
      have hQ1 : Q - 1 = H + (Q - 1 - H) := by omega
      rw [hQ1, hsum_eq]
      split_ifs with h0
      · have hQeq : Q = H + 1 := by omega
        rw [hQeq, sub_self]
      · have heq : H + (Q - 1 - H) + 1 = Q := by omega
        rw [heq]
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
    have hH1_pos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hAQ : A Q / ((Q : ℝ) ^ 2) ≤ (5 / 2) / (Q : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hQ_pos) hQ_pos]
      have := hA_le Q
      nlinarith
    have hAH_nn : 0 ≤ A H / (((H + 1 : ℕ) : ℝ) ^ 2) := div_nonneg (hA_nn H) (sq_nonneg _)
    have hH1_le : 1 / ((H + 1 : ℕ) : ℝ) ≤ 1 / (H : ℝ) :=
      one_div_le_one_div_of_le hH_pos (by exact_mod_cast Nat.le_succ H)
    have hsum_le := (Finset.sum_le_sum hterm_le).trans htele
    have hQ_inv_nn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
    have hAQ' : A Q / ((Q : ℝ) ^ 2) ≤ (5 / 2) * (1 / (Q : ℝ)) := by
      simpa [div_eq_mul_inv] using hAQ
    have h5H_eq : 5 * (1 / (H : ℝ)) = 5 / (H : ℝ) := by ring
    linarith

private lemma harmonic_le_log_add_one (X : ℕ) (hX : 1 ≤ X) :
    ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ) ≤ Real.log (X : ℝ) + 1 := by
  induction X with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnm]
      have h1 := ih (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      -- Use 1/(n+1) ≤ log((n+1)/n) = log(n+1) - log(n), via 1 - x⁻¹ ≤ log x for x = (n+1)/n
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
        have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := div_pos hn1_pos hn_pos
        have hlog := Real.one_sub_inv_le_log_of_pos hx
        have heq : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp [hn_pos.ne', hn1_pos.ne']
          ring
        linarith
      linarith

private lemma log_succ_le_harmonic (X : ℕ) :
    Real.log ((X + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ) := by
  induction X with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnm]
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn2_pos : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : Real.log ((n + 1 + 1 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hn2_pos.ne' hn1_pos.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hn2_pos hn1_pos)
      have heq : ((n + 1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [hn1_pos.ne']
        ring
      linarith
    linarith

private lemma harmonic_not_div4_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ m ∈ (Finset.Icc 1 X).filter (fun m => ¬ 4 ∣ m), (1 : ℝ) / (m : ℝ) ≤
      (3 / 4) * Real.log (X : ℝ) + 2 := by
  by_cases hX4 : X < 4
  · have hsub : (Finset.Icc 1 X).filter (fun m => ¬ 4 ∣ m) ⊆ Finset.Icc 1 3 := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      omega
    have h1 :
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => ¬ 4 ∣ m), (1 : ℝ) / (m : ℝ) ≤
          ∑ m ∈ Finset.Icc (1 : ℕ) 3, (1 : ℝ) / (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) hsub
        fun _ _ _ => by positivity
    have h2 : ∑ m ∈ Finset.Icc (1 : ℕ) 3, (1 : ℝ) / (m : ℝ) = 11 / 6 := by
      norm_num [Finset.sum_Icc_succ_top]
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
    linarith
  · have hX_ge4 : 4 ≤ X := by omega
    have hsplit :
        ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ) =
          (∑ m ∈ (Finset.Icc 1 X).filter (fun m => ¬ 4 ∣ m), (1 : ℝ) / (m : ℝ)) +
          (∑ m ∈ (Finset.Icc 1 X).filter (fun m => 4 ∣ m), (1 : ℝ) / (m : ℝ)) := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun m => 4 ∣ m) _).symm
    have hdiv4_eq :
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => 4 ∣ m), (1 : ℝ) / (m : ℝ) =
          (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 (X / 4), (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun k => 4 * k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
      · intro a _ b _ hab
        dsimp only at hab
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
        rcases hm.2 with ⟨k, rfl⟩
        exact ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
      · intro k _
        push_cast
        ring
    have hupper := harmonic_le_log_add_one X hX
    have hlower := log_succ_le_harmonic (X / 4)
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
    have hdiv4_gt : (X : ℝ) / 4 ≤ ((X / 4 + 1 : ℕ) : ℝ) := by
      have hnat : X ≤ 4 * (X / 4 + 1) := by omega
      have hnat' : (X : ℝ) ≤ 4 * ((X / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hlog4_ge : Real.log (X : ℝ) - Real.log 4 ≤ Real.log ((X / 4 + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hX_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
      exact Real.log_le_log (by positivity) hdiv4_gt
    have hlog4_le : Real.log 4 ≤ 4 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    linarith

private lemma sum_mu_sq_div_totient_le (H : ℕ) (_hH : 1 ≤ H) :
    ∑ q ∈ Finset.Icc 1 H, (((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ) ≤
      (15 / 8) * Real.log (H : ℝ) + 5 := by
  have h1 :
      ∑ q ∈ Finset.Icc 1 H, (((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 H,
          ((if ¬ 4 ∣ q then (1 : ℝ) else 0) / (q : ℝ)) * ((q : ℝ) / (q.totient : ℝ)) := by
    refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mem_Icc] at hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.1
    by_cases h4 : 4 ∣ q
    · have hnsf : ¬ Squarefree q := by
        intro hsf
        rcases h4 with ⟨r, rfl⟩
        exact absurd (hsf 2 ⟨r, by ring⟩) (by decide)
      simp only [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf, h4, not_true_eq_false,
        ↓reduceIte]
      simp
    · simp only [h4, not_false_eq_true, ↓reduceIte]
      have hmu_le : (((μ q : ℤ) ^ 2 : ℤ) : ℝ) ≤ 1 := moebius_sq_le_one q
      have hrew : (1 / (q : ℝ)) * ((q : ℝ) / (q.totient : ℝ)) = 1 / (q.totient : ℝ) := by
        field_simp [hq_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right hmu_le (Nat.cast_nonneg _)
  have h2 :
      ∑ q ∈ Finset.Icc 1 H,
        ((if ¬ 4 ∣ q then (1 : ℝ) else 0) / (q : ℝ)) * ((q : ℝ) / (q.totient : ℝ)) =
      ∑ q ∈ Finset.Icc 1 H,
        ∑ d ∈ q.divisors,
          ((if ¬ 4 ∣ q then (1 : ℝ) else 0) / (q : ℝ)) *
            ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ)) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [totient_ratio_eq_sum_divisors q (Finset.mem_Icc.mp hq).1, Finset.mul_sum]
  have h3 :
      ∑ q ∈ Finset.Icc 1 H,
        ∑ d ∈ q.divisors,
          ((if ¬ 4 ∣ q then (1 : ℝ) else 0) / (q : ℝ)) *
            ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 H,
        ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
          ∑ m ∈ (Finset.Icc 1 (H / d)).filter (fun m => ¬ 4 ∣ m), (1 : ℝ) / (m : ℝ) := by
    have hrew :
        ∑ q ∈ Finset.Icc 1 H,
          ∑ d ∈ q.divisors,
            ((if ¬ 4 ∣ q then (1 : ℝ) else 0) / (q : ℝ)) *
              ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ)) =
        ∑ q ∈ Finset.Icc 1 H,
          ∑ d ∈ Finset.Icc 1 H,
            if d ∣ q then
              ((if ¬ 4 ∣ q then (1 : ℝ) else 0) / (q : ℝ)) *
                ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ))
            else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_Icc] at hq
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hq.1, (Nat.le_of_dvd hq.1 hdvd).trans hq.2⟩, hdvd⟩
      · rintro ⟨_, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [← Finset.sum_filter]
    have hpull :
        ∑ q ∈ (Finset.Icc 1 H).filter (fun q => d ∣ q),
          ((if ¬ 4 ∣ q then (1 : ℝ) else 0) / (q : ℝ)) *
            ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ)) ≤
        ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
          ∑ m ∈ (Finset.Icc 1 (H / d)).filter (fun m => ¬ 4 ∣ m), (1 : ℝ) / (m : ℝ) := by
      have hfactor :
          ∑ q ∈ (Finset.Icc 1 H).filter (fun q => d ∣ q),
            ((if ¬ 4 ∣ q then (1 : ℝ) else 0) / (q : ℝ)) *
              ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ)) =
          ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
            ∑ q ∈ (Finset.Icc 1 H).filter (fun q => d ∣ q ∧ ¬ 4 ∣ q), (d : ℝ) / (q : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        have hstep :
            ∀ q ∈ Finset.Icc 1 H,
              (if d ∣ q then
                ((if ¬ 4 ∣ q then (1 : ℝ) else 0) / (q : ℝ)) *
                  ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / (d.totient : ℝ))
              else 0) =
              if d ∣ q ∧ ¬ 4 ∣ q then
                ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ))) * ((d : ℝ) / (q : ℝ))
              else 0 := by
          intro q _
          have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          by_cases hdq : d ∣ q <;> by_cases h4q : 4 ∣ q
          · simp [hdq, h4q]
          · simp only [hdq, h4q, not_false_eq_true, and_self, ↓reduceIte]
            field_simp [hd_ne]
          · simp [hdq, h4q]
          · simp [hdq, h4q]
        rw [Finset.sum_filter, Finset.sum_congr rfl hstep, ← Finset.sum_filter]
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      -- Inject q = d * m into m ∈ (Icc 1 (H / d)).filter (¬ 4 ∣ m)
      have hsub :
          (Finset.Icc 1 H).filter (fun q => d ∣ q ∧ ¬ 4 ∣ q) ⊆
            ((Finset.Icc 1 (H / d)).filter (fun m => ¬ 4 ∣ m)).image (fun m => d * m) := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hq
        rcases hq.2.1 with ⟨m, rfl⟩
        rw [Finset.mem_image]
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
        · by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, mul_zero] at hq; omega
        · exact (Nat.le_div_iff_mul_le hd.1).mpr (by rw [mul_comm]; exact hq.1.2)
        · intro h4m
          exact hq.2.2 (dvd_mul_of_dvd_right h4m d)
      have hle_img := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (d : ℝ) / (q : ℝ))
        hsub fun _ _ _ => by positivity
      have hinj : Set.InjOn (fun m : ℕ => d * m)
          (((Finset.Icc 1 (H / d)).filter (fun m => ¬ 4 ∣ m)) : Set ℕ) := by
        intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hd.1 hab
      rw [Finset.sum_image hinj] at hle_img
      refine hle_img.trans_eq (Finset.sum_congr rfl fun m hm => ?_)
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hd_ne]
    exact hpull
  have h4 :
      ∑ d ∈ Finset.Icc 1 H,
        ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
          ∑ m ∈ (Finset.Icc 1 (H / d)).filter (fun m => ¬ 4 ∣ m), (1 : ℝ) / (m : ℝ) ≤
      (5 / 2) * ((3 / 4) * Real.log (H : ℝ) + 2) := by
    have hpt :
        ∀ d ∈ Finset.Icc 1 H,
          ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
            ∑ m ∈ (Finset.Icc 1 (H / d)).filter (fun m => ¬ 4 ∣ m), (1 : ℝ) / (m : ℝ) ≤
          ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
            ((3 / 4) * Real.log (H : ℝ) + 2) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hHd : 1 ≤ H / d := Nat.div_pos hd.2 hd.1
      have hharm := harmonic_not_div4_le (H / d) hHd
      have hlog : Real.log ((H / d : ℕ) : ℝ) ≤ Real.log (H : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hHd) (Nat.cast_le.mpr (Nat.div_le_self H d))
      linarith
    calc _ ≤ ∑ d ∈ Finset.Icc 1 H,
              ((((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
                ((3 / 4) * Real.log (H : ℝ) + 2) := Finset.sum_le_sum hpt
      _ = (∑ d ∈ Finset.Icc 1 H, (((μ d : ℤ) ^ 2 : ℤ) : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
            ((3 / 4) * Real.log (H : ℝ) + 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ (5 / 2) * ((3 / 4) * Real.log (H : ℝ) + 2) := by
          have hnn : 0 ≤ (3 / 4) * Real.log (H : ℝ) + 2 := by
            have := Real.log_natCast_nonneg H; linarith
          exact mul_le_mul_of_nonneg_right (sum_mu_sq_div_mul_totient_le H) hnn
  have h5 := (h1.trans_eq h2).trans (h3.trans h4)
  linarith

/-! ### Part 3: Universal Disjoint Major-Arc `L^2` Ceiling & Minor-Arc Deficit -/

private lemma universal_disjoint_major_arc_L2_ceiling_aux (N Q : ℕ) (hN : 4 ≤ N) (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q,
      ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
        (∫ β in (-(1 / (2 * (q : ℝ) * (Q : ℝ))))..(1 / (2 * (q : ℝ) * (Q : ℝ))),
          ‖∑ n ∈ Finset.Icc 1 N,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))‖ ^ 2) ≤
      (15 / 16) * (N : ℝ) * Real.log (N : ℝ) + 15 * (N : ℝ) := by
  have hcap :
      ∑ q ∈ Finset.Icc 1 Q,
        ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
          (∫ β in (-(1 / (2 * (q : ℝ) * (Q : ℝ))))..(1 / (2 * (q : ℝ) * (Q : ℝ))),
            ‖∑ n ∈ Finset.Icc 1 N,
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))‖ ^ 2) ≤
      ∑ q ∈ Finset.Icc 1 Q,
        ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
          min (N : ℝ) ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ))) := by
    refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mem_Icc] at hq
    exact mul_le_mul_of_nonneg_left (single_arc_dual_L2_cap_aux N q Q (by omega) hq.1 hQ)
      (by positivity)
  refine hcap.trans ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  by_cases hQ_small : Q ≤ Nat.sqrt N
  · -- Case 1: Q ≤ √N
    have h1 :
        ∑ q ∈ Finset.Icc 1 Q,
          ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
            min (N : ℝ) ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ))) ≤
        (N : ℝ) * ∑ q ∈ Finset.Icc 1 Q, (((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [mul_comm (N : ℝ)]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have h2 := sum_mu_sq_div_totient_le Q hQ
    have hlogQ : Real.log (Q : ℝ) ≤ (1 / 2) * Real.log (N : ℝ) := by
      have hQ_le_rt : (Q : ℝ) ≤ Real.sqrt (N : ℝ) :=
        (Nat.cast_le.mpr hQ_small).trans Real.nat_sqrt_le_real_sqrt
      calc Real.log (Q : ℝ)
          ≤ Real.log (Real.sqrt (N : ℝ)) := Real.log_le_log hQ_pos hQ_le_rt
        _ = (1 / 2) * Real.log (N : ℝ) := by rw [Real.log_sqrt hN_pos.le]; ring
    have h3 : ∑ q ∈ Finset.Icc 1 Q, (((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ) ≤
        (15 / 16) * Real.log (N : ℝ) + 5 := by linarith
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 hN_pos.le)
    nlinarith
  · by_cases hQ_mid : Q ≤ N
    · -- Case 2: √N < Q ≤ N. Split at H = N / Q (so 1 ≤ H ≤ √N and N/(QH) ≤ 2).
      let H := N / Q
      have hH_pos : 1 ≤ H := Nat.div_pos hQ_mid hQ
      have hH_le_rt : H ≤ Nat.sqrt N := by
        rw [Nat.le_sqrt]
        have hQ_ge : Nat.sqrt N + 1 ≤ Q := by omega
        by_contra hgt
        push Not at hgt
        have hH_ge : Nat.sqrt N + 1 ≤ H := by
          by_contra hlt
          have hH_le : H ≤ Nat.sqrt N := by omega
          have hsq : H * H ≤ N := Nat.le_sqrt.mp hH_le
          omega
        have hmul_le : H * Q ≤ N := Nat.div_mul_le_self N Q
        have hsq_gt : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
        have hmul_ge : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ H * Q :=
          Nat.mul_le_mul hH_ge hQ_ge
        omega
      have hH_le_Q : H ≤ Q := hH_le_rt.trans (by omega)
      have hsplit : Finset.Icc 1 Q = Finset.Icc 1 H ∪ Finset.Ioc H Q := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 H) (Finset.Ioc H Q) := by
        rw [Finset.disjoint_left]
        intro q h1 h2; rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      -- First piece: q ≤ H ≤ √N
      have hpart1 :
          ∑ q ∈ Finset.Icc 1 H,
            ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
              min (N : ℝ) ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ))) ≤
          (15 / 16) * (N : ℝ) * Real.log (N : ℝ) + 5 * (N : ℝ) := by
        have h1 :
            ∑ q ∈ Finset.Icc 1 H,
              ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
                min (N : ℝ) ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ))) ≤
            (N : ℝ) * ∑ q ∈ Finset.Icc 1 H, (((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q _ => ?_
          rw [mul_comm (N : ℝ)]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        have h2 := sum_mu_sq_div_totient_le H hH_pos
        have hH_pos_r : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
        have hlogH : Real.log (H : ℝ) ≤ (1 / 2) * Real.log (N : ℝ) := by
          have hH_rt : (H : ℝ) ≤ Real.sqrt (N : ℝ) :=
            (Nat.cast_le.mpr hH_le_rt).trans Real.nat_sqrt_le_real_sqrt
          calc Real.log (H : ℝ)
              ≤ Real.log (Real.sqrt (N : ℝ)) := Real.log_le_log hH_pos_r hH_rt
            _ = (1 / 2) * Real.log (N : ℝ) := by rw [Real.log_sqrt hN_pos.le]; ring
        have h3 : ∑ q ∈ Finset.Icc 1 H, (((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ) ≤
            (15 / 16) * Real.log (N : ℝ) + 5 := by linarith
        have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 hN_pos.le)
        linarith
      -- Second piece: H < q ≤ Q
      have hpart2 :
          ∑ q ∈ Finset.Ioc H Q,
            ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
              min (N : ℝ) ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ))) ≤
          10 * (N : ℝ) := by
        have h1 :
            ∑ q ∈ Finset.Ioc H Q,
              ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
                min (N : ℝ) ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ))) ≤
            ((N : ℝ) ^ 2 / (Q : ℝ)) *
              ∑ q ∈ Finset.Ioc H Q, 1 / ((q : ℝ) * (q.totient : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q _ => ?_
          have hmu_le : (((μ q : ℤ) ^ 2 : ℤ) : ℝ) ≤ 1 := moebius_sq_le_one q
          calc ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
                  min (N : ℝ) ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ)))
              ≤ (1 / (q.totient : ℝ)) * ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ))) :=
                mul_le_mul (div_le_div_of_nonneg_right hmu_le (Nat.cast_nonneg _))
                  (min_le_right _ _) (le_min hN_pos.le (by positivity)) (by positivity)
            _ = ((N : ℝ) ^ 2 / (Q : ℝ)) * (1 / ((q : ℝ) * (q.totient : ℝ))) := by ring
        have h2 := sum_inv_mul_totient_tail_le H Q hH_pos
        have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have hH_pos_r : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
        have hN_le_2HQ : (N : ℝ) ≤ 2 * (H : ℝ) * (Q : ℝ) := by
          have hnat : N < (H + 1) * Q := by
            dsimp [H]
            have h1' := Nat.lt_div_mul_add hQ (a := N)
            linarith
          have hnat2 : N ≤ 2 * H * Q := by nlinarith
          exact_mod_cast hnat2
        have h4 : ((N : ℝ) ^ 2 / (Q : ℝ)) * (5 / (H : ℝ)) ≤ 10 * (N : ℝ) := by
          have heq : ((N : ℝ) ^ 2 / (Q : ℝ)) * (5 / (H : ℝ)) =
              (5 * (N : ℝ) ^ 2) / ((H : ℝ) * (Q : ℝ)) := by ring
          rw [heq, div_le_iff₀ (by positivity)]
          nlinarith
        exact h3.trans h4
      linarith
    · -- Case 3: Q > N
      have h1 :
          ∑ q ∈ Finset.Icc 1 Q,
            ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
              min (N : ℝ) ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ))) ≤
          ((N : ℝ) ^ 2 / (Q : ℝ)) *
            ∑ q ∈ Finset.Icc 1 Q, (((μ q : ℤ) ^ 2 : ℤ) : ℝ) / ((q : ℝ) * (q.totient : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        calc ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
                min (N : ℝ) ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ)))
            ≤ ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
                ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = ((N : ℝ) ^ 2 / (Q : ℝ)) *
                ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / ((q : ℝ) * (q.totient : ℝ))) := by ring
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (sum_mu_sq_div_mul_totient_le Q) (by positivity))
      have hN_le_Q : (N : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show N ≤ Q by omega)
      have h3 : ((N : ℝ) ^ 2 / (Q : ℝ)) * (5 / 2) ≤ (5 / 2) * (N : ℝ) := by
        rw [mul_comm, ← mul_div_assoc, div_le_iff₀ hQ_pos]
        nlinarith
      nlinarith

private lemma minor_arc_L2_deficit_exceeds_main_term_aux
    (N K Q : ℕ) (c : ℝ) (hN : 4 ≤ N) (hK1 : 1 ≤ K) (_hKN : K ≤ N) (hQ : 1 ≤ Q)
    (h_theta : (49 / 50 : ℝ) * (N : ℝ) ≤
      ∑ p ∈ (Finset.Ioc K N).filter Nat.Prime, Real.log (p : ℝ))
    (h_logK : (49 / 50 : ℝ) * Real.log (N : ℝ) ≤ Real.log (K : ℝ))
    (h_large : 50 * (c + 15) < Real.log (N : ℝ)) :
    c * (N : ℝ) <
      (∫ α in (0 : ℝ)..(1 : ℝ),
        ‖∑ n ∈ Finset.Icc 1 N, (Λ n : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))‖ ^ 2) -
      ∑ q ∈ Finset.Icc 1 Q,
        ((((μ q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
          (∫ β in (-(1 / (2 * (q : ℝ) * (Q : ℝ))))..(1 / (2 * (q : ℝ) * (Q : ℝ))),
            ‖∑ n ∈ Finset.Icc 1 N,
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))‖ ^ 2) := by
  have hparseval := parseval_unit_interval N (fun n => Λ n) 0
  rw [zero_add] at hparseval
  rw [hparseval]
  have hL2_lower :
      Real.log (K : ℝ) * (∑ p ∈ (Finset.Ioc K N).filter Nat.Prime, Real.log (p : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 N, (Λ n) ^ 2 := by
    have hsub : (Finset.Ioc K N).filter Nat.Prime ⊆ Finset.Icc 1 N := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      omega
    have h1 :
        ∑ p ∈ (Finset.Ioc K N).filter Nat.Prime, (Λ p) ^ 2 ≤
          ∑ n ∈ Finset.Icc 1 N, (Λ n) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have h2 :
        Real.log (K : ℝ) * (∑ p ∈ (Finset.Ioc K N).filter Nat.Prime, Real.log (p : ℝ)) ≤
          ∑ p ∈ (Finset.Ioc K N).filter Nat.Prime, (Λ p) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2, sq]
      have hlog_le : Real.log (K : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hK1) (Nat.cast_le.mpr hp.1.1.le)
      exact mul_le_mul_of_nonneg_right hlog_le (Real.log_natCast_nonneg p)
    exact h2.trans h1
  have hceil := universal_disjoint_major_arc_L2_ceiling_aux N Q hN hQ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hprod :
      ((49 / 50 : ℝ) * Real.log (N : ℝ)) * ((49 / 50 : ℝ) * (N : ℝ)) ≤
        Real.log (K : ℝ) * (∑ p ∈ (Finset.Ioc K N).filter Nat.Prime, Real.log (p : ℝ)) :=
    mul_le_mul h_logK h_theta (by positivity) (Real.log_natCast_nonneg K)
  -- (49/50)^2 - 15/16 = 2401/2500 - 15/16 = (9604 - 9375)/10000 = 229/10000 > 1/50 = 200/10000
  nlinarith

end GoldbachPostGrhMinorArcL2

/-- Master bundled theorem for `GB-B002-POST-GRH-MINOR-ARC-L2-WALL` (Issue #2 / `B-002`). -/
theorem Goldbach.PostGrhMinorArcL2Wall :
    (∀ (N : ℕ) (f : ℕ → ℝ) (a : ℝ),
      ∫ α in a..(a + 1),
        ‖∑ n ∈ Finset.Icc 1 N, (f n : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))‖ ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, (f n) ^ 2) ∧
    (∀ (N q Q : ℕ), 1 ≤ N → 1 ≤ q → 1 ≤ Q →
      ∫ β in (-(1 / (2 * (q : ℝ) * (Q : ℝ))))..(1 / (2 * (q : ℝ) * (Q : ℝ))),
        ‖∑ n ∈ Finset.Icc 1 N,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))‖ ^ 2 ≤
        min (N : ℝ) ((N : ℝ) ^ 2 / ((q : ℝ) * (Q : ℝ)))) ∧
    (∀ (N Q : ℕ), 4 ≤ N → 1 ≤ Q →
      ∑ q ∈ Finset.Icc 1 Q,
        ((((ArithmeticFunction.moebius q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
          (∫ β in (-(1 / (2 * (q : ℝ) * (Q : ℝ))))..(1 / (2 * (q : ℝ) * (Q : ℝ))),
            ‖∑ n ∈ Finset.Icc 1 N,
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))‖ ^ 2) ≤
        (15 / 16) * (N : ℝ) * Real.log (N : ℝ) + 15 * (N : ℝ)) ∧
    (∀ (N K Q : ℕ) (c : ℝ), 4 ≤ N → 1 ≤ K → K ≤ N → 1 ≤ Q →
      (49 / 50 : ℝ) * (N : ℝ) ≤
        ∑ p ∈ (Finset.Ioc K N).filter Nat.Prime, Real.log (p : ℝ) →
      (49 / 50 : ℝ) * Real.log (N : ℝ) ≤ Real.log (K : ℝ) →
      50 * (c + 15) < Real.log (N : ℝ) →
      c * (N : ℝ) <
        (∫ α in (0 : ℝ)..(1 : ℝ),
          ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))‖ ^ 2) -
        ∑ q ∈ Finset.Icc 1 Q,
          ((((ArithmeticFunction.moebius q : ℤ) ^ 2 : ℤ) : ℝ) / (q.totient : ℝ)) *
            (∫ β in (-(1 / (2 * (q : ℝ) * (Q : ℝ))))..(1 / (2 * (q : ℝ) * (Q : ℝ))),
              ‖∑ n ∈ Finset.Icc 1 N,
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))‖ ^ 2)) :=
  ⟨GoldbachPostGrhMinorArcL2.parseval_unit_interval,
   GoldbachPostGrhMinorArcL2.single_arc_dual_L2_cap_aux,
   GoldbachPostGrhMinorArcL2.universal_disjoint_major_arc_L2_ceiling_aux,
   GoldbachPostGrhMinorArcL2.minor_arc_L2_deficit_exceeds_main_term_aux⟩
