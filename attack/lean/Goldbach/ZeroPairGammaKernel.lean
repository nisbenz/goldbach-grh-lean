import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Zero-Pair Gamma Kernel & `T^(3/2) log^2 T` Block (`B-011` / Issue #8)

Proves unconditionally on Lean `v4.36.0` on real Mathlib `Complex.Gamma`, `Real.sinh`, `Real.cosh`,
`Complex.exp`, and `Nat.totient`:

1. **Exact Gamma reflection modulus identities (no Stirling asymptotics needed):**
   - `‖Γ(1/2 + i t)‖^2 = π / cosh(π t)` for all `t : ℝ`.
   - `‖Γ(1 + i t)‖^2 = π t / sinh(π t)` for all `t : ℝ` with `t ≠ 0`.
2. **Exact same-sign two-sided `T^(-1/2)` law:** For all `γ, γ' ≥ 1`,
   `√π / √(γ + γ') ≤ ‖Γ(1/2 + i γ) Γ(1/2 + i γ') / Γ(1 + i(γ + γ'))‖ ≤ √(2 π) / √(γ + γ')`.
3. **Exact opposite-sign exponential damping:** For all `γ, γ'' ≥ 1` with `γ ≠ γ''`,
   `‖Γ(1/2 + i γ) Γ(1/2 - i γ'') / Γ(1 + i(γ - γ''))‖^2 ≤ (2 π / |γ - γ''|) * exp(-2 π min γ γ'')`.
4. **Exact `T^(3/2) (log T)^2` same-sign block lower bound:** For any `T ≥ 1`, `c ≥ 0`, and any
   finite set `S ⊂ [T, 2T]` with `|S| ≥ c T log T`,
   `∑_{γ ∈ S} ∑_{γ' ∈ S} ‖Γ(1/2+iγ)Γ(1/2+iγ')/Γ(1+i(γ+γ'))‖ ≥ (√π / 2) c^2 T^(3/2) (log T)^2`.
5. **Exact twisted Gauss sum resonance failure at `q ∣ N`, `χ' = conj χ`:**
   For every `q ≥ 1`, every `N` with `q ∣ N`, and every unimodular `χ` on `(ℤ/qℤ)ˣ`,
   `∑_{a < q, gcd(q,a)=1} χ(a) conj(χ(a)) exp(-2 π i a N / q) = φ(q)`, refuting square-root
   cancellation `√q` at every divisor `q ∣ N`.
-/

namespace GoldbachZeroPairGamma

open Finset Real Complex

private lemma gamma_half_add_I_norm_sq (t : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * t) := by
  let z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have h1sub : (1 : ℂ) - z = starRingEnd ℂ z := by
    simp only [z, map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hprod : Complex.Gamma z * Complex.Gamma (1 - z) = ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1sub, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have hsin : Complex.sin ((Real.pi : ℂ) * z) = ((Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
    have harg : (Real.pi : ℂ) * z = ((Real.pi * t : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 := by
      simp only [z]
      push_cast
      ring
    rw [harg, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hprod, hsin] at hrefl
  have hcast : ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ) = ((Real.pi / Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_div] using hrefl
  exact Complex.ofReal_injective hcast

private lemma real_sinh_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := by
  intro h
  rw [Real.sinh_eq] at h
  have h1 : Real.exp x = Real.exp (-x) := by linarith
  have h2 : x = -x := Real.exp_injective h1
  exact hx (by linarith)

private lemma real_sinh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma gamma_one_add_I_norm_sq {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi * t / Real.sinh (Real.pi * t) := by
  let w : ℂ := (t : ℂ) * Complex.I
  have hw : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have h1sub : (1 : ℂ) - w = starRingEnd ℂ (1 + w) := by
    simp only [w, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hprod :
      Complex.Gamma (1 + w) * Complex.Gamma (1 - w) = ((‖Complex.Gamma (1 + w)‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1sub, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hshift : Complex.Gamma (1 + w) = w * Complex.Gamma w := by
    rw [add_comm]
    exact Complex.Gamma_add_one w hw
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin ((Real.pi : ℂ) * w) = ((Real.sinh (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    have harg : (Real.pi : ℂ) * w = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      simp only [w]; push_cast; ring
    rw [harg, Complex.sin_mul_I, Complex.ofReal_sinh]
  have hsinh_ne : ((Real.sinh (Real.pi * t) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (real_sinh_ne_zero (mul_ne_zero Real.pi_ne_zero ht))
  have heq : ((‖Complex.Gamma (1 + w)‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi * t / Real.sinh (Real.pi * t) : ℝ) : ℂ) := by
    rw [← hprod, hshift, mul_assoc, hrefl, hsin]
    simp only [w]
    push_cast
    field_simp [Complex.I_ne_zero, hsinh_ne]
  exact Complex.ofReal_injective heq

private lemma gamma_quotient_norm_sq_exact {a b : ℝ} (hab : a + b ≠ 0) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (a : ℂ) * Complex.I) *
      Complex.Gamma ((1 / 2 : ℂ) + (b : ℂ) * Complex.I) /
      Complex.Gamma (1 + ((a + b : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
    Real.pi * Real.sinh (Real.pi * (a + b)) /
      ((a + b) * Real.cosh (Real.pi * a) * Real.cosh (Real.pi * b)) := by
  rw [norm_div, norm_mul, div_pow, mul_pow,
    gamma_half_add_I_norm_sq a, gamma_half_add_I_norm_sq b, gamma_one_add_I_norm_sq hab]
  have hca : Real.cosh (Real.pi * a) ≠ 0 := (Real.cosh_pos _).ne'
  have hcb : Real.cosh (Real.pi * b) ≠ 0 := (Real.cosh_pos _).ne'
  have hsh : Real.sinh (Real.pi * (a + b)) ≠ 0 :=
    real_sinh_ne_zero (mul_ne_zero Real.pi_ne_zero hab)
  field_simp [hca, hcb, hsh, Real.pi_ne_zero, hab]

private lemma same_sign_gamma_quotient_bounds {γ γ' : ℝ} (hγ : 1 ≤ γ) (hγ' : 1 ≤ γ') :
    Real.sqrt Real.pi / Real.sqrt (γ + γ') ≤
      ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
        Complex.Gamma ((1 / 2 : ℂ) + (γ' : ℂ) * Complex.I) /
        Complex.Gamma (1 + ((γ + γ' : ℝ) : ℂ) * Complex.I)‖ ∧
    ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
      Complex.Gamma ((1 / 2 : ℂ) + (γ' : ℂ) * Complex.I) /
      Complex.Gamma (1 + ((γ + γ' : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) / Real.sqrt (γ + γ') := by
  have hsum_pos : 0 < γ + γ' := by linarith
  have hsq := gamma_quotient_norm_sq_exact hsum_pos.ne'
  -- Express sinh(π(γ+γ')) / (cosh(πγ) cosh(πγ')) via exp(-2πγ) and exp(-2πγ')
  have hratio_eq :
      Real.sinh (Real.pi * (γ + γ')) / (Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ')) =
        2 * (1 - Real.exp (-2 * Real.pi * (γ + γ'))) /
          ((1 + Real.exp (-2 * Real.pi * γ)) * (1 + Real.exp (-2 * Real.pi * γ'))) := by
    rw [Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
    have hexp_pos : 0 < Real.exp (Real.pi * γ) * Real.exp (Real.pi * γ') := by positivity
    have h1 : Real.exp (Real.pi * (γ + γ')) = Real.exp (Real.pi * γ) * Real.exp (Real.pi * γ') := by
      rw [mul_add, Real.exp_add]
    have h2 : Real.exp (-(Real.pi * (γ + γ'))) =
        Real.exp (Real.pi * (γ + γ')) * Real.exp (-2 * Real.pi * (γ + γ')) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-(Real.pi * γ)) = Real.exp (Real.pi * γ) * Real.exp (-2 * Real.pi * γ) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-(Real.pi * γ')) = Real.exp (Real.pi * γ') * Real.exp (-2 * Real.pi * γ') := by
      rw [← Real.exp_add]; congr 1; ring
    have hden1 : 1 + Real.exp (-2 * Real.pi * γ) ≠ 0 := by positivity
    have hden2 : 1 + Real.exp (-2 * Real.pi * γ') ≠ 0 := by positivity
    have hca : Real.exp (Real.pi * γ) + Real.exp (-(Real.pi * γ)) ≠ 0 := by positivity
    have hcb : Real.exp (Real.pi * γ') + Real.exp (-(Real.pi * γ')) ≠ 0 := by positivity
    rw [h2, h3, h4, h1]
    field_simp [hden1, hden2, hca, hcb]
  -- Elementary bound: exp(-2π) ≤ 1/7 (since exp(2π) ≥ 1 + 2π > 7)
  have hexp2pi : Real.exp (-2 * Real.pi) ≤ 1 / 7 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hge : (7 : ℝ) ≤ Real.exp (2 * Real.pi) := by
      have h1 := Real.add_one_le_exp (2 * Real.pi)
      linarith
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hge
  have hexp_γ : Real.exp (-2 * Real.pi * γ) ≤ 1 / 7 := by
    have hle : -2 * Real.pi * γ ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
    exact (Real.exp_le_exp.mpr hle).trans hexp2pi
  have hexp_γ' : Real.exp (-2 * Real.pi * γ') ≤ 1 / 7 := by
    have hle : -2 * Real.pi * γ' ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
    exact (Real.exp_le_exp.mpr hle).trans hexp2pi
  have hexp_sum : Real.exp (-2 * Real.pi * (γ + γ')) ≤ 1 / 49 := by
    have heq : Real.exp (-2 * Real.pi * (γ + γ')) =
        Real.exp (-2 * Real.pi * γ) * Real.exp (-2 * Real.pi * γ') := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    have hmul := mul_le_mul hexp_γ hexp_γ' (Real.exp_pos _).le (by norm_num)
    linarith
  have hratio_lower :
      1 ≤ Real.sinh (Real.pi * (γ + γ')) / (Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ')) := by
    rw [hratio_eq]
    have hden_pos : 0 < (1 + Real.exp (-2 * Real.pi * γ)) * (1 + Real.exp (-2 * Real.pi * γ')) := by
      positivity
    rw [one_le_div hden_pos]
    have hden_le :
        (1 + Real.exp (-2 * Real.pi * γ)) * (1 + Real.exp (-2 * Real.pi * γ')) ≤ (8 / 7) * (8 / 7) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    linarith
  have hratio_upper :
      Real.sinh (Real.pi * (γ + γ')) / (Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ')) ≤ 2 := by
    rw [hratio_eq]
    have hden_pos : 0 < (1 + Real.exp (-2 * Real.pi * γ)) * (1 + Real.exp (-2 * Real.pi * γ')) := by
      positivity
    rw [div_le_iff₀ hden_pos]
    have hden_ge : 1 ≤ (1 + Real.exp (-2 * Real.pi * γ)) * (1 + Real.exp (-2 * Real.pi * γ')) := by
      have h1 : 1 ≤ 1 + Real.exp (-2 * Real.pi * γ) := by linarith [Real.exp_pos (-2 * Real.pi * γ)]
      have h2 : 1 ≤ 1 + Real.exp (-2 * Real.pi * γ') := by linarith [Real.exp_pos (-2 * Real.pi * γ')]
      nlinarith
    have hnum_le : 1 - Real.exp (-2 * Real.pi * (γ + γ')) ≤ 1 := by
      linarith [Real.exp_pos (-2 * Real.pi * (γ + γ'))]
    linarith
  have hsq_rew :
      Real.pi * Real.sinh (Real.pi * (γ + γ')) /
        ((γ + γ') * Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ')) =
      (Real.pi / (γ + γ')) *
        (Real.sinh (Real.pi * (γ + γ')) / (Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ'))) := by
    have hca : Real.cosh (Real.pi * γ) ≠ 0 := (Real.cosh_pos _).ne'
    have hcb : Real.cosh (Real.pi * γ') ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hsum_pos.ne', hca, hcb]
  rw [hsq_rew] at hsq
  have hpi_div_pos : 0 ≤ Real.pi / (γ + γ') := div_nonneg Real.pi_pos.le hsum_pos.le
  set q := ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
      Complex.Gamma ((1 / 2 : ℂ) + (γ' : ℂ) * Complex.I) /
      Complex.Gamma (1 + ((γ + γ' : ℝ) : ℂ) * Complex.I)‖
  constructor
  · have hlo : Real.pi / (γ + γ') ≤ q ^ 2 := by
      rw [hsq]
      exact le_mul_of_one_le_right hpi_div_pos hratio_lower
    calc Real.sqrt Real.pi / Real.sqrt (γ + γ')
        = Real.sqrt (Real.pi / (γ + γ')) := (Real.sqrt_div Real.pi_pos.le _).symm
      _ ≤ Real.sqrt (q ^ 2) := Real.sqrt_le_sqrt hlo
      _ = q := Real.sqrt_sq (norm_nonneg _)
  · have hhi : q ^ 2 ≤ (2 * Real.pi) / (γ + γ') := by
      rw [hsq]
      calc (Real.pi / (γ + γ')) *
              (Real.sinh (Real.pi * (γ + γ')) / (Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ')))
          ≤ (Real.pi / (γ + γ')) * 2 := mul_le_mul_of_nonneg_left hratio_upper hpi_div_pos
        _ = (2 * Real.pi) / (γ + γ') := by ring
    calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((2 * Real.pi) / (γ + γ')) := Real.sqrt_le_sqrt hhi
      _ = Real.sqrt (2 * Real.pi) / Real.sqrt (γ + γ') := Real.sqrt_div (by positivity) _

private lemma opposite_sign_exponential_damping {γ γ'' : ℝ} (_hγ : 1 ≤ γ) (_hγ'' : 1 ≤ γ'')
    (hne : γ ≠ γ'') :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
      Complex.Gamma ((1 / 2 : ℂ) - (γ'' : ℂ) * Complex.I) /
      Complex.Gamma (1 + ((γ - γ'' : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
    (2 * Real.pi / |γ - γ''|) * Real.exp (-2 * Real.pi * min γ γ'') := by
  have hsub_ne : γ + (-γ'') ≠ 0 := fun h => hne (by linarith)
  have hrew :
      ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
        Complex.Gamma ((1 / 2 : ℂ) - (γ'' : ℂ) * Complex.I) /
        Complex.Gamma (1 + ((γ - γ'' : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi * Real.sinh (Real.pi * (γ + (-γ''))) /
        ((γ + (-γ'')) * Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * (-γ''))) := by
    have h1 : (1 / 2 : ℂ) - (γ'' : ℂ) * Complex.I =
        (1 / 2 : ℂ) + ((-γ'' : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : ((γ - γ'' : ℝ) : ℂ) = ((γ + (-γ'') : ℝ) : ℂ) := by congr 1
    rw [h1, h2]
    exact gamma_quotient_norm_sq_exact hsub_ne
  rw [hrew, show Real.pi * (-γ'') = -(Real.pi * γ'') by ring, Real.cosh_neg]
  have habs_sinh :
      Real.sinh (Real.pi * (γ + (-γ''))) / (γ + (-γ'')) =
        Real.sinh (Real.pi * |γ - γ''|) / |γ - γ''| := by
    rw [show γ + (-γ'') = γ - γ'' by ring]
    by_cases hpos : 0 ≤ γ - γ''
    · rw [abs_of_nonneg hpos]
    · push Not at hpos
      rw [abs_of_neg hpos, mul_neg, Real.sinh_neg, div_neg, neg_div, neg_neg]
  have hrew2 :
      Real.pi * Real.sinh (Real.pi * (γ + (-γ''))) /
        ((γ + (-γ'')) * Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ'')) =
      (Real.pi / |γ - γ''|) *
        (Real.sinh (Real.pi * |γ - γ''|) / (Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ''))) := by
    have hca : Real.cosh (Real.pi * γ) ≠ 0 := (Real.cosh_pos _).ne'
    have hcb : Real.cosh (Real.pi * γ'') ≠ 0 := (Real.cosh_pos _).ne'
    have habs_ne : |γ - γ''| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    have h1 : Real.pi * Real.sinh (Real.pi * (γ + (-γ''))) /
        ((γ + (-γ'')) * Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ'')) =
        Real.pi * (Real.sinh (Real.pi * (γ + (-γ''))) / (γ + (-γ''))) /
        (Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ'')) := by
      field_simp [hsub_ne, hca, hcb]
    rw [h1, habs_sinh]
    field_simp [habs_ne, hca, hcb]
  rw [hrew2]
  -- Bound sinh(π|γ-γ''|) ≤ (1/2) exp(π|γ-γ''|) and cosh(πγ) ≥ (1/2) exp(πγ)
  have hsh_le : Real.sinh (Real.pi * |γ - γ''|) ≤ (1 / 2) * Real.exp (Real.pi * |γ - γ''|) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(Real.pi * |γ - γ''|))]
  have hca_ge : (1 / 2) * Real.exp (Real.pi * γ) ≤ Real.cosh (Real.pi * γ) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * γ))]
  have hcb_ge : (1 / 2) * Real.exp (Real.pi * γ'') ≤ Real.cosh (Real.pi * γ'') := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * γ''))]
  have hden_ge :
      (1 / 4) * (Real.exp (Real.pi * γ) * Real.exp (Real.pi * γ'')) ≤
        Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ'') := by
    have hmul := mul_le_mul hca_ge hcb_ge (by positivity) (Real.cosh_pos _).le
    linarith
  have habs_eq : |γ - γ''| - γ - γ'' = -2 * min γ γ'' := by
    by_cases hle : γ ≤ γ''
    · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
    · push Not at hle
      rw [min_eq_right hle.le, abs_of_nonneg (by linarith)]; ring
  have hfrac_le :
      Real.sinh (Real.pi * |γ - γ''|) / (Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ'')) ≤
        2 * Real.exp (-2 * Real.pi * min γ γ'') := by
    have hden_pos : 0 < (1 / 4) * (Real.exp (Real.pi * γ) * Real.exp (Real.pi * γ'')) := by positivity
    calc Real.sinh (Real.pi * |γ - γ''|) / (Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ''))
        ≤ ((1 / 2) * Real.exp (Real.pi * |γ - γ''|)) /
            ((1 / 4) * (Real.exp (Real.pi * γ) * Real.exp (Real.pi * γ''))) := by
          have hsh_nn : 0 ≤ Real.sinh (Real.pi * |γ - γ''|) :=
            real_sinh_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg _))
          exact div_le_div₀ (by positivity) hsh_le hden_pos hden_ge
      _ = 2 * (Real.exp (Real.pi * |γ - γ''|) /
            (Real.exp (Real.pi * γ) * Real.exp (Real.pi * γ''))) := by ring
      _ = 2 * Real.exp (-2 * Real.pi * min γ γ'') := by
          rw [← Real.exp_add, ← Real.exp_sub]
          congr 2
          calc Real.pi * |γ - γ''| - (Real.pi * γ + Real.pi * γ'')
              = Real.pi * (|γ - γ''| - γ - γ'') := by ring
            _ = Real.pi * (-2 * min γ γ'') := by rw [habs_eq]
            _ = -2 * Real.pi * min γ γ'' := by ring
  have hpi_abs_nn : 0 ≤ Real.pi / |γ - γ''| := div_nonneg Real.pi_pos.le (abs_nonneg _)
  calc (Real.pi / |γ - γ''|) *
          (Real.sinh (Real.pi * |γ - γ''|) / (Real.cosh (Real.pi * γ) * Real.cosh (Real.pi * γ'')))
      ≤ (Real.pi / |γ - γ''|) * (2 * Real.exp (-2 * Real.pi * min γ γ'')) :=
        mul_le_mul_of_nonneg_left hfrac_le hpi_abs_nn
    _ = (2 * Real.pi / |γ - γ''|) * Real.exp (-2 * Real.pi * min γ γ'') := by ring

private lemma same_sign_block_lower_bound
    (T c : ℝ) (S : Finset ℝ) (hT : 1 ≤ T) (hc : 0 ≤ c)
    (hS : ∀ γ ∈ S, T ≤ γ ∧ γ ≤ 2 * T)
    (hcard : c * T * Real.log T ≤ (S.card : ℝ)) :
    (Real.sqrt Real.pi / 2) * c ^ 2 * (T * Real.sqrt T) * (Real.log T) ^ 2 ≤
      ∑ γ ∈ S, ∑ γ' ∈ S,
        ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
          Complex.Gamma ((1 / 2 : ℂ) + (γ' : ℂ) * Complex.I) /
          Complex.Gamma (1 + ((γ + γ' : ℝ) : ℂ) * Complex.I)‖ := by
  have hT_pos : 0 < T := by linarith
  have hterm :
      ∀ γ ∈ S, ∀ γ' ∈ S,
        Real.sqrt Real.pi / (2 * Real.sqrt T) ≤
          ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
            Complex.Gamma ((1 / 2 : ℂ) + (γ' : ℂ) * Complex.I) /
            Complex.Gamma (1 + ((γ + γ' : ℝ) : ℂ) * Complex.I)‖ := by
    intro γ hγ γ' hγ'
    have hb := (same_sign_gamma_quotient_bounds (hT.trans (hS γ hγ).1)
      (hT.trans (hS γ' hγ').1)).1
    have hsum_le : γ + γ' ≤ 4 * T := by linarith [(hS γ hγ).2, (hS γ' hγ').2]
    have hrt_le : Real.sqrt (γ + γ') ≤ 2 * Real.sqrt T := by
      calc Real.sqrt (γ + γ') ≤ Real.sqrt (4 * T) := Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt 4 * Real.sqrt T := Real.sqrt_mul (by norm_num) T
        _ = 2 * Real.sqrt T := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrt_pos : 0 < Real.sqrt (γ + γ') := Real.sqrt_pos.mpr (by linarith [(hS γ hγ).1, (hS γ' hγ').1])
    exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hrt_pos hrt_le).trans hb
  have hsum1 :
      ((S.card : ℝ) ^ 2) * (Real.sqrt Real.pi / (2 * Real.sqrt T)) ≤
        ∑ γ ∈ S, ∑ γ' ∈ S,
          ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
            Complex.Gamma ((1 / 2 : ℂ) + (γ' : ℂ) * Complex.I) /
            Complex.Gamma (1 + ((γ + γ' : ℝ) : ℂ) * Complex.I)‖ := by
    have hconst :
        ((S.card : ℝ) ^ 2) * (Real.sqrt Real.pi / (2 * Real.sqrt T)) =
          ∑ _γ ∈ S, ∑ _γ' ∈ S, (Real.sqrt Real.pi / (2 * Real.sqrt T)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hconst]
    exact Finset.sum_le_sum fun γ hγ => Finset.sum_le_sum fun γ' hγ' => hterm γ hγ γ' hγ'
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT
  have hcard_sq : (c * T * Real.log T) ^ 2 ≤ (S.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcard 2
  have hstep2 :
      (c * T * Real.log T) ^ 2 * (Real.sqrt Real.pi / (2 * Real.sqrt T)) ≤
        ((S.card : ℝ) ^ 2) * (Real.sqrt Real.pi / (2 * Real.sqrt T)) :=
    mul_le_mul_of_nonneg_right hcard_sq (by positivity)
  have hsimp :
      (c * T * Real.log T) ^ 2 * (Real.sqrt Real.pi / (2 * Real.sqrt T)) =
        (Real.sqrt Real.pi / 2) * c ^ 2 * (T * Real.sqrt T) * (Real.log T) ^ 2 := by
    have hrt_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
    field_simp [hrt_ne]
    rw [hsqT]
    ring
  linarith

private lemma twisted_gauss_sum_resonance_at_divisor
    (q N : ℕ) (hq : 1 ≤ q) (hdvd : q ∣ N) (χ : ℕ → ℂ)
    (hχ : ∀ a : ℕ, q.Coprime a → ‖χ a‖ = 1) :
    ∑ a ∈ (Finset.range q).filter q.Coprime,
      χ a * (starRingEnd ℂ (χ a)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (q : ℂ)) =
      (q.totient : ℂ) := by
  rcases hdvd with ⟨m, rfl⟩
  have hterm :
      ∀ a ∈ (Finset.range q).filter q.Coprime,
        χ a * (starRingEnd ℂ (χ a)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((a * (q * m) : ℕ) : ℂ) / (q : ℂ)) = 1 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hnorm : χ a * (starRingEnd ℂ (χ a)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ a ha.2]
      norm_num
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg :
        -2 * (Real.pi : ℂ) * Complex.I * ((a * (q * m) : ℕ) : ℂ) / (q : ℂ) =
          ((-(a * m : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hq_ne]
    rw [hnorm, one_mul, harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.totient]

end GoldbachZeroPairGamma

/-- Master bundled theorem for `GB-B011-ZERO-PAIR-GAMMA-KERNEL` (Issue #8 / `B-011`). -/
theorem Goldbach.ZeroPairGammaKernel :
    ((∀ t : ℝ,
        ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
          Real.pi / Real.cosh (Real.pi * t)) ∧
     (∀ t : ℝ, t ≠ 0 →
        ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2 =
          Real.pi * t / Real.sinh (Real.pi * t))) ∧
    (∀ γ γ' : ℝ, 1 ≤ γ → 1 ≤ γ' →
      Real.sqrt Real.pi / Real.sqrt (γ + γ') ≤
        ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
          Complex.Gamma ((1 / 2 : ℂ) + (γ' : ℂ) * Complex.I) /
          Complex.Gamma (1 + ((γ + γ' : ℝ) : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
        Complex.Gamma ((1 / 2 : ℂ) + (γ' : ℂ) * Complex.I) /
        Complex.Gamma (1 + ((γ + γ' : ℝ) : ℂ) * Complex.I)‖ ≤
        Real.sqrt (2 * Real.pi) / Real.sqrt (γ + γ')) ∧
    (∀ γ γ'' : ℝ, 1 ≤ γ → 1 ≤ γ'' → γ ≠ γ'' →
      ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
        Complex.Gamma ((1 / 2 : ℂ) - (γ'' : ℂ) * Complex.I) /
        Complex.Gamma (1 + ((γ - γ'' : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      (2 * Real.pi / |γ - γ''|) * Real.exp (-2 * Real.pi * min γ γ'')) ∧
    (∀ (T c : ℝ) (S : Finset ℝ), 1 ≤ T → 0 ≤ c →
      (∀ γ ∈ S, T ≤ γ ∧ γ ≤ 2 * T) →
      c * T * Real.log T ≤ (S.card : ℝ) →
      (Real.sqrt Real.pi / 2) * c ^ 2 * (T * Real.sqrt T) * (Real.log T) ^ 2 ≤
        ∑ γ ∈ S, ∑ γ' ∈ S,
          ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
            Complex.Gamma ((1 / 2 : ℂ) + (γ' : ℂ) * Complex.I) /
            Complex.Gamma (1 + ((γ + γ' : ℝ) : ℂ) * Complex.I)‖) ∧
    (∀ (q N : ℕ), 1 ≤ q → q ∣ N → ∀ (χ : ℕ → ℂ),
      (∀ a : ℕ, q.Coprime a → ‖χ a‖ = 1) →
      ∑ a ∈ (Finset.range q).filter q.Coprime,
        χ a * (starRingEnd ℂ (χ a)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (q : ℂ)) =
        (q.totient : ℂ)) :=
  ⟨⟨GoldbachZeroPairGamma.gamma_half_add_I_norm_sq,
    fun _ ht => GoldbachZeroPairGamma.gamma_one_add_I_norm_sq ht⟩,
   fun _ _ hγ hγ' => GoldbachZeroPairGamma.same_sign_gamma_quotient_bounds hγ hγ',
   fun _ _ hγ hγ'' hne => GoldbachZeroPairGamma.opposite_sign_exponential_damping hγ hγ'' hne,
   GoldbachZeroPairGamma.same_sign_block_lower_bound,
   GoldbachZeroPairGamma.twisted_gauss_sum_resonance_at_divisor⟩
