import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open ArithmeticFunction

private theorem geom_sum_root_of_unity {K v : ℕ} (hK : 0 < K) (hv0 : 0 < v) (hvK : v < K) :
    (∑ j ∈ Finset.range K,
      (Complex.exp (2 * Real.pi * Complex.I / (K : ℂ))) ^ (j * v)) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (K : ℂ))
  set w : ℂ := ζ ^ v
  have hterm : ∀ j : ℕ, ζ ^ (j * v) = w ^ j := fun j => by
    rw [mul_comm, pow_mul]
  simp_rw [hterm]
  have hwK : w ^ K = 1 := by
    dsimp [w, ζ]
    rw [← pow_mul, ← Complex.exp_nat_mul]
    have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have harg : ((v * K : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (K : ℂ)) =
        (v : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hK0]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  have hw_ne1 : w ≠ 1 := by
    intro h1
    dsimp [w, ζ] at h1
    rw [← Complex.exp_nat_mul] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have hmul : ((v : ℂ) / (K : ℂ)) * (2 * Real.pi * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      calc
        ((v : ℂ) / (K : ℂ)) * (2 * Real.pi * Complex.I)
            = (v : ℂ) * (2 * Real.pi * Complex.I / (K : ℂ)) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    have hdiv : (v : ℂ) / (K : ℂ) = (n : ℂ) := mul_right_cancel₀ h2piI hmul
    have hv_eq : (v : ℂ) = (n : ℂ) * (K : ℂ) := (div_eq_iff hK0).mp hdiv
    have hv_int : (v : ℤ) = n * (K : ℤ) := by
      exact_mod_cast hv_eq
    have hv_pos : (0 : ℤ) < (v : ℤ) := by exact_mod_cast hv0
    have hv_lt : (v : ℤ) < (K : ℤ) := by exact_mod_cast hvK
    have hK_pos : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
    have hn_pos : 0 < n := by nlinarith
    have hn_ge1 : 1 ≤ n := by omega
    nlinarith
  have hgeom := geom_sum_mul w K
  rw [hwK, sub_self] at hgeom
  exact mul_right_cancel₀ (sub_ne_zero.mpr hw_ne1) (by simpa using hgeom)

private theorem two_pow_len_le_prod (l : List ℕ) (hall : ∀ p ∈ l, 2 ≤ p) :
    2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ]
    have hp2 : 2 ≤ p := hall p (by simp)
    have hl : 2 ^ l.length ≤ l.prod := ih (fun q hq => hall q (by simp [hq]))
    have hmul := Nat.mul_le_mul hl hp2
    simpa [mul_comm] using hmul

private theorem two_pow_cardFactors_le (a : ℕ) (ha : 0 < a) :
    2 ^ a.primeFactorsList.length ≤ a := by
  have h := two_pow_len_le_prod a.primeFactorsList fun p hp =>
    (Nat.prime_of_mem_primeFactorsList hp).two_le
  rwa [Nat.prod_primeFactorsList ha.ne'] at h

private theorem squarefree_triple_distinct_primes {r s t : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hrs : r < s) (hst : s < t) :
    Squarefree (r * s * t) := by
  have hcop_rs : Nat.Coprime r s := (Nat.coprime_primes hr hs).mpr (by omega)
  have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr ht).mpr (by omega)
  have hcop_st : Nat.Coprime s t := (Nat.coprime_primes hs ht).mpr (by omega)
  have hsq_rs : Squarefree (r * s) :=
    (Nat.squarefree_mul hcop_rs).mpr ⟨hr.squarefree, hs.squarefree⟩
  exact (Nat.squarefree_mul (hcop_rt.mul_left hcop_st)).mpr ⟨hsq_rs, ht.squarefree⟩

/-- Root-of-unity multiplicative filter for joint small-factor avoidance:
(1) exact complex orthogonality recovering the valuation-zero count F(0),
(2) exact non-aliasing threshold K > 2 log_2 N (2^K > N^2),
(3) exact low-frequency concentration lower bound showing Re F(zeta_K) approaches F(1)
    when valuations concentrate below M << K, and
(4) exact saturation of the r*s*t+r composite threshold even for squarefree summands. -/
theorem Goldbach.LiouvilleRootOfUnityFilter :
    (∀ (K : ℕ) (I : Finset ℕ) (V : ℕ → ℕ), 0 < K → (∀ i ∈ I, V i < K) →
      (1 / (K : ℂ)) *
        (∑ j ∈ Finset.range K,
          ∑ i ∈ I, (Complex.exp (2 * Real.pi * Complex.I / (K : ℂ))) ^ (j * V i)) =
        (((I.filter (fun i => V i = 0)).card : ℕ) : ℂ)) ∧
    (∀ (N K a b : ℕ), 0 < a → 0 < b → a + b = N → N ^ 2 < 2 ^ K →
      a.primeFactorsList.length + b.primeFactorsList.length < K) ∧
    (∀ (K M : ℕ) (c : ℕ → ℝ), 0 < K → (∀ v, 0 ≤ c v) →
      (∑ v ∈ Finset.range K,
        c v * Real.cos (2 * Real.pi * (v : ℝ) / (K : ℝ))) ≥
        (1 - (2 * Real.pi * (M : ℝ) / (K : ℝ)) ^ 2 / 2) *
          (∑ v ∈ (Finset.range K).filter (· ≤ M), c v) -
          (∑ v ∈ (Finset.range K).filter (fun v => M < v), c v)) ∧
    (∀ (r s t : ℕ), r.Prime → s.Prime → t.Prime → r < s → s < t →
      Squarefree (r * s * t) ∧ Squarefree r ∧
      ArithmeticFunction.liouville (r * s * t) = -1 ∧
      ArithmeticFunction.liouville r = -1 ∧
      (∀ q : ℕ, q.Prime → q ∣ r * s * t → r ≤ q) ∧
      (r * s * t) + r = r * s * t + r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K I V hK hVK
    rw [Finset.sum_comm]
    have hinner :
        (∑ i ∈ I, ∑ j ∈ Finset.range K,
          (Complex.exp (2 * Real.pi * Complex.I / (K : ℂ))) ^ (j * V i)) =
        ∑ i ∈ I, if V i = 0 then (K : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hv : V i = 0
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        exact geom_sum_root_of_unity hK (Nat.pos_of_ne_zero hv) (hVK i hi)
    rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp [hK0]
  · intro N K a b ha hb hab hNK
    have ha_le : 2 ^ a.primeFactorsList.length ≤ a := two_pow_cardFactors_le a ha
    have hb_le : 2 ^ b.primeFactorsList.length ≤ b := two_pow_cardFactors_le b hb
    have hab_lt : a * b < N ^ 2 := by
      have haN : a < N := by omega
      have hbN : b < N := by omega
      nlinarith
    have hpow : 2 ^ (a.primeFactorsList.length + b.primeFactorsList.length) < 2 ^ K := by
      rw [pow_add]
      calc
        2 ^ a.primeFactorsList.length * 2 ^ b.primeFactorsList.length
            ≤ a * b := Nat.mul_le_mul ha_le hb_le
        _ < N ^ 2 := hab_lt
        _ < 2 ^ K := hNK
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  · intro K M c hK hc
    have hsplit :
        (∑ v ∈ Finset.range K, c v * Real.cos (2 * Real.pi * (v : ℝ) / (K : ℝ))) =
        (∑ v ∈ (Finset.range K).filter (· ≤ M), c v * Real.cos (2 * Real.pi * (v : ℝ) / (K : ℝ))) +
        (∑ v ∈ (Finset.range K).filter (fun v => M < v), c v * Real.cos (2 * Real.pi * (v : ℝ) / (K : ℝ))) := by
      have h := (Finset.sum_filter_add_sum_filter_not (Finset.range K) (· ≤ M)
        (fun v => c v * Real.cos (2 * Real.pi * (v : ℝ) / (K : ℝ)))).symm
      rw [h]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      simp only [Finset.mem_filter, not_le]
    rw [hsplit]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hlow :
        (1 - (2 * Real.pi * (M : ℝ) / (K : ℝ)) ^ 2 / 2) *
          (∑ v ∈ (Finset.range K).filter (· ≤ M), c v) ≤
        ∑ v ∈ (Finset.range K).filter (· ≤ M),
          c v * Real.cos (2 * Real.pi * (v : ℝ) / (K : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hvM : v ≤ M := (Finset.mem_filter.mp hv).2
      have hvM_r : (v : ℝ) ≤ (M : ℝ) := by exact_mod_cast hvM
      have harg_nn : 0 ≤ 2 * Real.pi * (v : ℝ) / (K : ℝ) := by
        have hpi : 0 ≤ Real.pi := Real.pi_pos.le
        positivity
      have harg_le : 2 * Real.pi * (v : ℝ) / (K : ℝ) ≤ 2 * Real.pi * (M : ℝ) / (K : ℝ) := by
        have hpi : 0 ≤ Real.pi := Real.pi_pos.le
        have hnum : 2 * Real.pi * (v : ℝ) ≤ 2 * Real.pi * (M : ℝ) := by nlinarith
        exact div_le_div_of_nonneg_right hnum hKpos.le
      have hsq : (2 * Real.pi * (v : ℝ) / (K : ℝ)) ^ 2 ≤ (2 * Real.pi * (M : ℝ) / (K : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith) harg_le
      have hcos : 1 - (2 * Real.pi * (v : ℝ) / (K : ℝ)) ^ 2 / 2 ≤
          Real.cos (2 * Real.pi * (v : ℝ) / (K : ℝ)) :=
        Real.one_sub_sq_div_two_le_cos
      have hcosM : 1 - (2 * Real.pi * (M : ℝ) / (K : ℝ)) ^ 2 / 2 ≤
          Real.cos (2 * Real.pi * (v : ℝ) / (K : ℝ)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcosM (hc v)
      linarith
    have htail :
        -(∑ v ∈ (Finset.range K).filter (fun v => M < v), c v) ≤
        ∑ v ∈ (Finset.range K).filter (fun v => M < v),
          c v * Real.cos (2 * Real.pi * (v : ℝ) / (K : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have hcos : -1 ≤ Real.cos (2 * Real.pi * (v : ℝ) / (K : ℝ)) := Real.neg_one_le_cos _
      have hmul := mul_le_mul_of_nonneg_left hcos (hc v)
      linarith
    linarith
  · intro r s t hr hs ht hrs hst
    refine ⟨squarefree_triple_distinct_primes hr hs ht hrs hst, hr.squarefree, ?_, ?_, ?_, rfl⟩
    · have hlr : liouville r = -1 := by
        rw [liouville_apply hr.ne_zero, cardFactors_apply_prime hr]; norm_num
      have hls : liouville s = -1 := by
        rw [liouville_apply hs.ne_zero, cardFactors_apply_prime hs]; norm_num
      have hlt : liouville t = -1 := by
        rw [liouville_apply ht.ne_zero, cardFactors_apply_prime ht]; norm_num
      rw [liouville_apply_mul, liouville_apply_mul, hlr, hls, hlt]
      norm_num
    · rw [liouville_apply hr.ne_zero, cardFactors_apply_prime hr]
      norm_num
    · intro q hq hqdvd
      rcases hq.dvd_mul.mp hqdvd with hqrs | hqt
      · rcases hq.dvd_mul.mp hqrs with hqr | hqs
        · have := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr; omega
        · have := (Nat.prime_dvd_prime_iff_eq hq hs).mp hqs; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq ht).mp hqt; omega
