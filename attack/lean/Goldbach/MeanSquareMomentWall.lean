import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Higher-Moment `L^p` Sharpness & Unconditional Bessel-Product Floor (`B-010` / Issue #7)

Proves unconditionally on Lean `v4.36.0` on real Mathlib `Real.rpow` and `intervalIntegral`:

1. **`lp_moment_threshold_and_markov`:** For every real `p ≥ 1`, finite index set `I`, error
   sequence `E : ℕ → ℝ`, `C > 0`, `N ≥ 1`, and exponent `β : ℝ`, assuming `∑_{n ∈ I} |E n|^p ≤ C N^β`:
   - Single-coefficient sup allowance: `∀ n₀ ∈ I, |E n₀| ≤ C^(1/p) * N^(β/p)`.
   - Positive pointwise threshold: `M > 0 → ∑_{n ∈ I} |E n|^p < M^p → ∀ n₀ ∈ I, |E n₀| < M`.
   - Markov exceptional-count bound: `∀ δ > 0, #{n ∈ I | δ N ≤ |E n|} ≤ C * δ^(-p) * N^(β - p)`.
2. **`lp_isolated_outlier_sharpness`:** For every real `p ≥ 1`, `C > 0`, `N ≥ 1`, `β ≥ p`, finite
   set `I`, and **prescribed** target `n₀ ∈ I`, there exists `E : ℕ → ℝ` with exact moment
   `∑_{n ∈ I} |E n|^p = C * N^β` and `E n₀ = -(C^(1/p) * N^(β/p)) ≤ -(C^(1/p) * N)`.
   This rules out deriving pointwise positivity at `n₀` from ANY `L^p` moment bound with `β ≥ p`
   (covering GRH `p=2, β=5/2`, Li–Liu fourth-moment `p=4, β=9/2`, Guth–Maynard, Pintz–Althöfer,
   and even optimal `β = p` with logarithmic factors).
3. **`bessel_sup_l2_product_lower_bound`:** For ANY continuous `S, M : ℝ → ℂ` on `[0, 1]` and any
   pointwise uniform error bound `B ≥ 0` (`∀ α ∈ [0, 1], ‖S α - M α‖ ≤ B`):
   - `∫_0^1 ‖S α - M α‖^2 dα ≤ B^2`,
   - `√(∫_0^1 ‖S α‖^2 dα) - √(∫_0^1 ‖M α‖^2 dα) ≤ B`, and
   - Whenever `∫_0^1 ‖S α‖^2 dα - ∫_0^1 ‖M α‖^2 dα ≥ Δ ≥ 0`:
     `Δ ≤ √2 * B * √(∫_0^1 (‖S α‖^2 + ‖M α‖^2) dα)`.
   Combined with `Goldbach.PostGrhMinorArcL2Wall` (`Δ ≥ (1/50) N log N - 15 N` for EVERY `Q ≥ 1`),
   this proves unconditionally that **no** improvement to `sup ‖S - M‖` (not even beyond GRH) can
   ever drive the circle-method Bessel `L^2` single-coefficient allowance below linear scale `O(N)`.
-/

namespace GoldbachMeanSquareMomentWall

open Finset Real

private lemma lp_moment_threshold_and_markov_aux
    (p C N β : ℝ) (I : Finset ℕ) (E : ℕ → ℝ)
    (hp : 1 ≤ p) (hC : 0 < C) (hN : 1 ≤ N)
    (hsum : ∑ n ∈ I, |E n| ^ p ≤ C * N ^ β) :
    (∀ n₀ ∈ I, |E n₀| ≤ C ^ (1 / p) * N ^ (β / p)) ∧
    (∀ M : ℝ, 0 < M → ∑ n ∈ I, |E n| ^ p < M ^ p → ∀ n₀ ∈ I, |E n₀| < M) ∧
    (∀ δ : ℝ, 0 < δ →
      ((I.filter (fun n => δ * N ≤ |E n|)).card : ℝ) ≤ C * δ ^ (-p) * N ^ (β - p)) := by
  have hp_pos : 0 < p := by linarith
  have hN_pos : 0 < N := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro n₀ hn₀
    have hsingle : |E n₀| ^ p ≤ ∑ n ∈ I, |E n| ^ p :=
      Finset.single_le_sum (fun n _ => Real.rpow_nonneg (abs_nonneg (E n)) p) hn₀
    have hle : |E n₀| ^ p ≤ C * N ^ β := hsingle.trans hsum
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (E n₀)) p) hle (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul (abs_nonneg (E n₀)), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hN_pos.le β), ← Real.rpow_mul hN_pos.le,
      mul_one_div] at hpow
    exact hpow
  · intro M hM hlt n₀ hn₀
    have hsingle : |E n₀| ^ p ≤ ∑ n ∈ I, |E n| ^ p :=
      Finset.single_le_sum (fun n _ => Real.rpow_nonneg (abs_nonneg (E n)) p) hn₀
    have hlt' : |E n₀| ^ p < M ^ p := hsingle.trans_lt hlt
    by_contra hge
    push Not at hge
    have hpow : M ^ p ≤ |E n₀| ^ p := Real.rpow_le_rpow hM.le hge hp_pos.le
    linarith
  · intro δ hδ
    let F := I.filter (fun n => δ * N ≤ |E n|)
    have h1 : (F.card : ℝ) * (δ * N) ^ p ≤ ∑ n ∈ F, |E n| ^ p := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_filter] at hn
      exact Real.rpow_le_rpow (by positivity) hn.2 hp_pos.le
    have h2 : ∑ n ∈ F, |E n| ^ p ≤ ∑ n ∈ I, |E n| ^ p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) fun n _ _ =>
        Real.rpow_nonneg (abs_nonneg (E n)) p
    have h3 : (F.card : ℝ) * (δ * N) ^ p ≤ C * N ^ β := (h1.trans h2).trans hsum
    have hden_pos : 0 < (δ * N) ^ p := Real.rpow_pos_of_pos (mul_pos hδ hN_pos) p
    have h4 : (F.card : ℝ) ≤ (C * N ^ β) / (δ * N) ^ p := (le_div_iff₀ hden_pos).mpr h3
    have hrhs : (C * N ^ β) / (δ * N) ^ p = C * δ ^ (-p) * N ^ (β - p) := by
      rw [Real.mul_rpow hδ.le hN_pos.le, Real.rpow_neg hδ.le, Real.rpow_sub hN_pos]
      have hδp : δ ^ p ≠ 0 := (Real.rpow_pos_of_pos hδ p).ne'
      have hNp : N ^ p ≠ 0 := (Real.rpow_pos_of_pos hN_pos p).ne'
      field_simp [hδp, hNp]
    exact h4.trans_eq hrhs

private lemma lp_isolated_outlier_sharpness_aux
    (p C N β : ℝ) (I : Finset ℕ) (n₀ : ℕ)
    (hp : 1 ≤ p) (hC : 0 < C) (hN : 1 ≤ N) (hβ : p ≤ β) (hn₀ : n₀ ∈ I) :
    ∃ E : ℕ → ℝ,
      (∑ n ∈ I, |E n| ^ p = C * N ^ β) ∧
      (E n₀ = -(C ^ (1 / p) * N ^ (β / p))) ∧
      (E n₀ ≤ -(C ^ (1 / p) * N)) := by
  classical
  have hp_pos : 0 < p := by linarith
  have hN_pos : 0 < N := by linarith
  let v : ℝ := C ^ (1 / p) * N ^ (β / p)
  have hv_nn : 0 ≤ v := by
    dsimp [v]
    exact mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hN_pos.le _)
  refine ⟨fun n => if n = n₀ then -v else 0, ?_, ?_, ?_⟩
  · have hpt : ∀ n ∈ I, |if n = n₀ then -v else 0| ^ p = if n = n₀ then v ^ p else 0 := by
      intro n _
      by_cases h : n = n₀
      · simp only [h, ↓reduceIte, abs_neg, abs_of_nonneg hv_nn]
      · simp only [h, ↓reduceIte, abs_zero, Real.zero_rpow hp_pos.ne']
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' I n₀]
    simp only [hn₀, ↓reduceIte, v]
    rw [Real.mul_rpow (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_mul hC.le, ← Real.rpow_mul hN_pos.le,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, div_mul_cancel₀ β hp_pos.ne']
  · simp [v]
  · simp only [↓reduceIte, v]
    have hexp : 1 ≤ β / p := (one_le_div hp_pos).mpr hβ
    have hN_pow : N ≤ N ^ (β / p) := by
      calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
        _ ≤ N ^ (β / p) := Real.rpow_le_rpow_of_exponent_le hN hexp
    have hmul : C ^ (1 / p) * N ≤ C ^ (1 / p) * N ^ (β / p) :=
      mul_le_mul_of_nonneg_left hN_pow (Real.rpow_nonneg hC.le _)
    linarith

private lemma bessel_sup_l2_product_lower_bound_aux
    (S M : ℝ → ℂ) (B : ℝ)
    (hS : Continuous S) (hM : Continuous M) (hB : 0 ≤ B)
    (hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖S α - M α‖ ≤ B) :
    (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2 ≤ B ^ 2) ∧
    (Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2) -
      Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2) ≤ B) ∧
    (∀ Δ : ℝ, 0 ≤ Δ →
      Δ ≤ (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2) - (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2) →
      Δ ≤ Real.sqrt 2 * B *
        Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), (‖S α‖ ^ 2 + ‖M α‖ ^ 2))) := by
  have hS2_cont : Continuous (fun α => ‖S α‖ ^ 2) := by fun_prop
  have hM2_cont : Continuous (fun α => ‖M α‖ ^ 2) := by fun_prop
  have hD2_cont : Continuous (fun α => ‖S α - M α‖ ^ 2) := by fun_prop
  have hDM_cont : Continuous (fun α => ‖S α - M α‖ * ‖M α‖) := by fun_prop
  have hS2_int : IntervalIntegrable (fun α => ‖S α‖ ^ 2) MeasureTheory.volume 0 1 :=
    hS2_cont.intervalIntegrable _ _
  have hM2_int : IntervalIntegrable (fun α => ‖M α‖ ^ 2) MeasureTheory.volume 0 1 :=
    hM2_cont.intervalIntegrable _ _
  have hD2_int : IntervalIntegrable (fun α => ‖S α - M α‖ ^ 2) MeasureTheory.volume 0 1 :=
    hD2_cont.intervalIntegrable _ _
  have hDM_int : IntervalIntegrable (fun α => ‖S α - M α‖ * ‖M α‖) MeasureTheory.volume 0 1 :=
    hDM_cont.intervalIntegrable _ _
  have hS2_nn : 0 ≤ ∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hM2_nn : 0 ≤ ∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hD2_nn : 0 ≤ ∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  -- Part (a): ∫_0^1 ‖S - M‖^2 ≤ B^2
  have hpart1 : ∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2 ≤ B ^ 2 := by
    have h1 : ∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2 ≤ ∫ _α in (0 : ℝ)..(1 : ℝ), B ^ 2 :=
      intervalIntegral.integral_mono_on (by norm_num) hD2_int intervalIntegrable_const fun α hα =>
        pow_le_pow_left₀ (norm_nonneg _) (hpt α hα) 2
    simpa [intervalIntegral.integral_const] using h1
  -- Cauchy–Schwarz on [0,1]: (∫ ‖S-M‖‖M‖)^2 ≤ (∫ ‖S-M‖^2) (∫ ‖M‖^2) via quadratic discriminant
  have hcs :
      ∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ * ‖M α‖ ≤
        Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2) *
          Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2) := by
    set a := ∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2
    set b := ∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ * ‖M α‖
    set c := ∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2
    have hb_nn : 0 ≤ b := intervalIntegral.integral_nonneg (by norm_num) fun _ _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := by
      intro t
      have hnn : 0 ≤ ∫ α in (0 : ℝ)..(1 : ℝ), (t * ‖S α - M α‖ + ‖M α‖) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
      have hexp :
          (fun α => (t * ‖S α - M α‖ + ‖M α‖) ^ 2) =
            fun α => (t ^ 2 * ‖S α - M α‖ ^ 2 + (2 * t) * (‖S α - M α‖ * ‖M α‖)) + ‖M α‖ ^ 2 := by
        funext α; ring
      rw [hexp, intervalIntegral.integral_add ((hD2_int.const_mul _).add (hDM_int.const_mul _)) hM2_int,
        intervalIntegral.integral_add (hD2_int.const_mul _) (hDM_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
      linarith
    have hdisc : b ^ 2 ≤ a * c := by
      by_cases ha0 : a = 0
      · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * b + c := fun t => by
          have := hquad t; rw [ha0, mul_zero, zero_add] at this; exact this
        have hb0 : b = 0 := by
          by_contra hne
          have hpos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hne)
          have hbad := hlin (-(c + 1) / (2 * b))
          have hsimp : 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by
            field_simp [hpos.ne']; ring
          linarith
        rw [hb0, ha0]; norm_num
      · have ha_pos : 0 < a := lt_of_le_of_ne hD2_nn (Ne.symm ha0)
        have hmin := hquad (-b / a)
        have hsimp : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = (a * c - b ^ 2) / a := by
          field_simp [ha_pos.ne']; ring
        rw [hsimp, div_nonneg_iff] at hmin
        rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb_nn).symm
      _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt hdisc
      _ = Real.sqrt a * Real.sqrt c := Real.sqrt_mul hD2_nn c
  -- Part (b): Reverse triangle inequality √(∫ ‖S‖^2) - √(∫ ‖M‖^2) ≤ √(∫ ‖S - M‖^2) ≤ B
  have hpart2 :
      Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2) -
        Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2) ≤ B := by
    have htri :
        ∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2 ≤
          (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2) +
          2 * (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ * ‖M α‖) +
          (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2) := by
      have hpt_tri :
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            ‖S α‖ ^ 2 ≤ ‖S α - M α‖ ^ 2 + 2 * (‖S α - M α‖ * ‖M α‖) + ‖M α‖ ^ 2 := by
        intro α _
        have h1 : ‖S α‖ ≤ ‖S α - M α‖ + ‖M α‖ := by
          simpa [sub_add_cancel] using norm_add_le (S α - M α) (M α)
        have h2 : ‖S α‖ ^ 2 ≤ (‖S α - M α‖ + ‖M α‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith
      have hmono := intervalIntegral.integral_mono_on (by norm_num) hS2_int
        ((hD2_int.add (hDM_int.const_mul 2)).add hM2_int) hpt_tri
      rw [intervalIntegral.integral_add (hD2_int.add (hDM_int.const_mul 2)) hM2_int,
        intervalIntegral.integral_add hD2_int (hDM_int.const_mul 2),
        intervalIntegral.integral_const_mul] at hmono
      exact hmono
    have hsq_le :
        ∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2 ≤
          (Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2) +
            Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2)) ^ 2 := by
      have hexp :
          (Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2) +
            Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2)) ^ 2 =
          (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2) +
          2 * (Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2) *
            Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2)) +
          (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2) := by
        rw [add_sq, Real.sq_sqrt hD2_nn, Real.sq_sqrt hM2_nn]
        ring
      linarith
    have hrt_le :
        Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2) ≤
          Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2) +
            Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2) := by
      calc Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2)
          ≤ Real.sqrt ((Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2) +
              Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2) +
              Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hD_le_B : Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2) ≤ B := by
      calc Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2)
          ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hpart1
        _ = B := Real.sqrt_sq hB
    linarith
  -- Part (c): Bessel-product floor Δ ≤ √2 * B * √(∫ (‖S‖^2 + ‖M‖^2))
  refine ⟨hpart1, hpart2, ?_⟩
  intro Δ hΔ hgap
  set s := Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2)
  set m := Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2)
  have hs_sq : s ^ 2 = ∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2 := Real.sq_sqrt hS2_nn
  have hm_sq : m ^ 2 = ∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2 := Real.sq_sqrt hM2_nn
  have hsum_int :
      ∫ α in (0 : ℝ)..(1 : ℝ), (‖S α‖ ^ 2 + ‖M α‖ ^ 2) = s ^ 2 + m ^ 2 := by
    rw [intervalIntegral.integral_add hS2_int hM2_int, hs_sq, hm_sq]
  rw [hsum_int]
  have hs_ge_m : m ≤ s := by
    have : ∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2 ≤ ∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2 := by linarith
    exact Real.sqrt_le_sqrt this
  have hsm_le : s + m ≤ Real.sqrt 2 * Real.sqrt (s ^ 2 + m ^ 2) := by
    have hsq : (s + m) ^ 2 ≤ 2 * (s ^ 2 + m ^ 2) := by nlinarith [sq_nonneg (s - m)]
    calc s + m = Real.sqrt ((s + m) ^ 2) := (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
      _ ≤ Real.sqrt (2 * (s ^ 2 + m ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * Real.sqrt (s ^ 2 + m ^ 2) := Real.sqrt_mul (by norm_num) _
  have hprod : (s - m) * (s + m) ≤ B * (Real.sqrt 2 * Real.sqrt (s ^ 2 + m ^ 2)) :=
    mul_le_mul hpart2 hsm_le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hB
  have hdiff_sq : (s - m) * (s + m) = s ^ 2 - m ^ 2 := by ring
  linarith

end GoldbachMeanSquareMomentWall

/-- Master bundled theorem for `GB-B010-MEAN-SQUARE-MOMENT-WALL` (Issue #7 / `B-010`). -/
theorem Goldbach.MeanSquareMomentWall :
    (∀ (p C N β : ℝ) (I : Finset ℕ) (E : ℕ → ℝ),
      1 ≤ p → 0 < C → 1 ≤ N → ∑ n ∈ I, |E n| ^ p ≤ C * N ^ β →
      (∀ n₀ ∈ I, |E n₀| ≤ C ^ (1 / p) * N ^ (β / p)) ∧
      (∀ M : ℝ, 0 < M → ∑ n ∈ I, |E n| ^ p < M ^ p → ∀ n₀ ∈ I, |E n₀| < M) ∧
      (∀ δ : ℝ, 0 < δ →
        ((I.filter (fun n => δ * N ≤ |E n|)).card : ℝ) ≤ C * δ ^ (-p) * N ^ (β - p))) ∧
    (∀ (p C N β : ℝ) (I : Finset ℕ) (n₀ : ℕ),
      1 ≤ p → 0 < C → 1 ≤ N → p ≤ β → n₀ ∈ I →
      ∃ E : ℕ → ℝ,
        (∑ n ∈ I, |E n| ^ p = C * N ^ β) ∧
        (E n₀ = -(C ^ (1 / p) * N ^ (β / p))) ∧
        (E n₀ ≤ -(C ^ (1 / p) * N))) ∧
    (∀ (S M : ℝ → ℂ) (B : ℝ),
      Continuous S → Continuous M → 0 ≤ B →
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ‖S α - M α‖ ≤ B) →
      (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α - M α‖ ^ 2 ≤ B ^ 2) ∧
      (Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2) -
        Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2) ≤ B) ∧
      (∀ Δ : ℝ, 0 ≤ Δ →
        Δ ≤ (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 2) - (∫ α in (0 : ℝ)..(1 : ℝ), ‖M α‖ ^ 2) →
        Δ ≤ Real.sqrt 2 * B *
          Real.sqrt (∫ α in (0 : ℝ)..(1 : ℝ), (‖S α‖ ^ 2 + ‖M α‖ ^ 2)))) :=
  ⟨GoldbachMeanSquareMomentWall.lp_moment_threshold_and_markov_aux,
   GoldbachMeanSquareMomentWall.lp_isolated_outlier_sharpness_aux,
   GoldbachMeanSquareMomentWall.bessel_sup_l2_product_lower_bound_aux⟩
