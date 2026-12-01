import Mathlib.Data.Nat.PrimeFin
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private theorem sum_min_le_min_sum {ι : Type} (I : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ I, min (a i) (b i)) ≤ min (∑ i ∈ I, a i) (∑ i ∈ I, b i) := by
  refine le_min ?_ ?_
  · exact Finset.sum_le_sum fun i _ => min_le_left (a i) (b i)
  · exact Finset.sum_le_sum fun i _ => min_le_right (a i) (b i)

private theorem primeFactors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  ext x
  simp

private theorem chen_weight_prime {y m : ℕ} (hm : m.Prime) (hym : y ≤ m) :
    (1 : ℝ) - (1 / 2 : ℝ) * (((m.primeFactors.filter (· < y)).card : ℕ) : ℝ) = 1 := by
  have hfilt : m.primeFactors.filter (· < y) = ∅ := by
    rw [hm.primeFactors]
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro hx
    subst hx
    omega
  rw [hfilt]
  norm_num

private theorem chen_weight_semi_split {y p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpy : p < y) (hyq : y ≤ q) :
    (1 : ℝ) - (1 / 2 : ℝ) * ((((p * q).primeFactors.filter (· < y)).card : ℕ) : ℝ) = 1 / 2 := by
  have hfilt : (p * q).primeFactors.filter (· < y) = {p} := by
    rw [primeFactors_mul_primes hp hq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hlt⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, hpy⟩
  rw [hfilt]
  norm_num

private theorem chen_weight_semi_high {y p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hyp : y ≤ p) (hyq : y ≤ q) :
    (1 : ℝ) - (1 / 2 : ℝ) * ((((p * q).primeFactors.filter (· < y)).card : ℕ) : ℝ) = 1 := by
  have hfilt : (p * q).primeFactors.filter (· < y) = ∅ := by
    rw [primeFactors_mul_primes hp hq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl) <;> omega
  rw [hfilt]
  norm_num

/-- Sieve parity indistinguishability: (1) subadditivity of primorial pairing
upper bounds with a zero-pair positive-bound witness, (2) exact Chen P_2-weight
positivity on semiprimes (parity leakage), and (3) the abstract linear-sieve
parity barrier showing any composite-nonpositive test matched within ε by a
prime-free nonnegative weight Aplus cannot exceed ε on A. -/
theorem Goldbach.SieveParityIndistinguishability :
    (∀ {ι : Type} (I : Finset ι) (a b : ι → ℝ),
      (∑ i ∈ I, min (a i) (b i)) ≤ min (∑ i ∈ I, a i) (∑ i ∈ I, b i)) ∧
    (∃ (a b : Fin 2 → ℝ),
      (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧
      (∑ i : Fin 2, min (a i) (b i)) = 0 ∧
      0 < min (∑ i : Fin 2, a i) (∑ i : Fin 2, b i)) ∧
    (∀ (z y m : ℕ), 1 < z → z ≤ y →
      ((m.Prime ∧ y ≤ m →
          (1 : ℝ) - (1 / 2 : ℝ) * (((m.primeFactors.filter (· < y)).card : ℕ) : ℝ) = 1) ∧
       (∀ p q : ℕ, p.Prime → q.Prime → z < p → p < y → y ≤ q → m = p * q →
          (1 : ℝ) - (1 / 2 : ℝ) * (((m.primeFactors.filter (· < y)).card : ℕ) : ℝ) = 1 / 2) ∧
       (∀ p q : ℕ, p.Prime → q.Prime → y ≤ p → y ≤ q → m = p * q →
          (1 : ℝ) - (1 / 2 : ℝ) * (((m.primeFactors.filter (· < y)).card : ℕ) : ℝ) = 1))) ∧
    (∀ (S : Finset ℕ) (c A Aplus : ℕ → ℝ) (ε : ℝ),
      (∀ m ∈ S, 0 ≤ Aplus m) →
      (∀ p ∈ S, p.Prime → Aplus p = 0) →
      (∀ m ∈ S, ¬ m.Prime → c m ≤ 0) →
      |(∑ m ∈ S, c m * A m) - (∑ m ∈ S, c m * Aplus m)| ≤ ε →
      (∑ m ∈ S, c m * Aplus m) ≤ 0 ∧ (∑ m ∈ S, c m * A m) ≤ ε) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι I a b
    exact sum_min_le_min_sum I a b
  · refine ⟨fun i : Fin 2 => if i.1 = 0 then (1 : ℝ) else 0,
      fun i : Fin 2 => if i.1 = 0 then (0 : ℝ) else 1, ?_, ?_, ?_⟩
    · intro i
      match i with
      | ⟨0, _⟩ => norm_num
      | ⟨1, _⟩ => norm_num
    · have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [h2]
      norm_num
    · have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [h2]
      norm_num
  · intro z y m _ _
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hm, hym⟩
      exact chen_weight_prime hm hym
    · rintro p q hp hq _ hpy hyq rfl
      exact chen_weight_semi_split hp hq hpy hyq
    · rintro p q hp hq hyp hyq rfl
      exact chen_weight_semi_high hp hq hyp hyq
  · intro S c A Aplus ε hAplus_nn hAplus_pf hc_comp herr
    have hplus_le : ∑ m ∈ S, c m * Aplus m ≤ 0 := by
      calc
        ∑ m ∈ S, c m * Aplus m ≤ ∑ m ∈ S, (0 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          by_cases hp : m.Prime
          · rw [hAplus_pf m hm hp, mul_zero]
          · exact mul_nonpos_of_nonpos_of_nonneg (hc_comp m hm hp) (hAplus_nn m hm)
        _ = 0 := by simp
    have hdiff : (∑ m ∈ S, c m * A m) - (∑ m ∈ S, c m * Aplus m) ≤ ε :=
      (abs_le.mp herr).2
    exact ⟨hplus_le, by linarith⟩
