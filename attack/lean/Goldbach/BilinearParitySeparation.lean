import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open ArithmeticFunction

private theorem list_prod_ge_pow_of_gt (l : List ℕ) (z : ℕ) (h : ∀ p ∈ l, z < p) :
    z ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : z < a := h a (by simp)
    have ih' := ih (fun p hp => h p (by simp [hp]))
    simp only [List.length_cons, List.prod_cons, pow_succ]
    simpa [mul_comm] using Nat.mul_le_mul ih' (Nat.le_of_lt ha)

private theorem cuberough_liouville_eq_ite {z m : ℕ}
    (hm1 : 1 < m) (hmz : m < z ^ 3) (hrough : ∀ p : ℕ, p.Prime → p ∣ m → z < p) :
    (liouville m : ℝ) = if m.Prime then (-1 : ℝ) else 1 := by
  have hm0 : m ≠ 0 := by omega
  by_cases hp : m.Prime
  · simp only [hp, ↓reduceIte]
    rw [liouville_apply hm0, cardFactors_apply_prime hp]
    norm_num
  · simp only [hp, ↓reduceIte]
    have hzpos : 0 < z := by
      by_contra hz
      have hz0 : z = 0 := by omega
      subst z
      simp at hmz
    have hlen_le : m.primeFactorsList.length ≤ 2 := by
      by_contra hnot
      have hlen : 3 ≤ m.primeFactorsList.length := by omega
      have hprod := list_prod_ge_pow_of_gt m.primeFactorsList z fun p hp' =>
        hrough p (Nat.prime_of_mem_primeFactorsList hp') (Nat.dvd_of_mem_primeFactorsList hp')
      rw [Nat.prod_primeFactorsList hm0] at hprod
      have hpow : z ^ 3 ≤ z ^ m.primeFactorsList.length := Nat.pow_le_pow_right hzpos hlen
      omega
    have hpos : 0 < cardFactors m := cardFactors_pos_iff_one_lt.mpr hm1
    have hne1 : cardFactors m ≠ 1 := fun h => hp (cardFactors_eq_one_iff_prime.mp h)
    rw [← cardFactors_apply] at hlen_le
    have hcf2 : cardFactors m = 2 := by omega
    rw [liouville_apply hm0, hcf2]
    norm_num

private theorem finset_cauchy_schwarz (J : Finset ℕ) (b y : ℕ → ℝ) :
    (∑ k ∈ J, b k * y k) ^ 2 ≤ (∑ k ∈ J, (b k) ^ 2) * (∑ k ∈ J, (y k) ^ 2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq J b y

private theorem liouville_sq_one {k : ℕ} (hk : 0 < k) :
    ((liouville k : ℝ)) ^ 2 = 1 := by
  rw [liouville_apply hk.ne']
  rcases neg_one_pow_eq_or ℤ (cardFactors k) with h | h <;> simp [h]

/-- Exact B-003 bilinear parity separation & dispersion framework:
(1) exact weighted cube-root-rough prime-mass identity 2 P = S - B,
(2) exact dispersion lower bound O >= -D and general column-weight Cauchy-Schwarz
    T_b^2 <= ||b||_2^2 (D + O),
(3) specialized Liouville-projection bound V^2 <= |J| (D + O),
(4) exact left-prime-erasure invisibility on composite-product (d, k > 1) boxes, and
(5) exact Vaughan recombination prime-existence bridge. -/
theorem Goldbach.BilinearParitySeparation :
    (∀ (z : ℕ) (S : Finset ℕ) (A : ℕ → ℝ),
      (∀ m ∈ S, 1 < m ∧ m < z ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p) →
      2 * (∑ m ∈ S.filter Nat.Prime, A m) =
        (∑ m ∈ S, A m) - (∑ m ∈ S, A m * (ArithmeticFunction.liouville m : ℝ))) ∧
    (∀ (I J : Finset ℕ) (X : ℕ → ℕ → ℝ) (b : ℕ → ℝ),
      let Y := fun k => ∑ d ∈ I, X d k;
      let G := ∑ k ∈ J, (Y k) ^ 2;
      let D := ∑ k ∈ J, ∑ d ∈ I, (X d k) ^ 2;
      let O := G - D;
      -D ≤ O ∧
      (∑ k ∈ J, b k * Y k) ^ 2 ≤ (∑ k ∈ J, (b k) ^ 2) * (D + O)) ∧
    (∀ (I J : Finset ℕ) (X : ℕ → ℕ → ℝ),
      (∀ k ∈ J, 0 < k) →
      let Y := fun k => ∑ d ∈ I, X d k;
      let G := ∑ k ∈ J, (Y k) ^ 2;
      let D := ∑ k ∈ J, ∑ d ∈ I, (X d k) ^ 2;
      let O := G - D;
      (∑ k ∈ J, (ArithmeticFunction.liouville k : ℝ) * Y k) ^ 2 ≤ (J.card : ℝ) * (D + O)) ∧
    (∀ (P : Finset (ℕ × ℕ)) (K : ℕ → ℕ → ℝ) (A : ℕ → ℝ),
      (∀ x ∈ P, 1 < x.1 ∧ 1 < x.2) →
      (∑ x ∈ P, K x.1 x.2 * (if (x.1 * x.2).Prime then (0 : ℝ) else A (x.1 * x.2))) =
        (∑ x ∈ P, K x.1 x.2 * A (x.1 * x.2))) ∧
    (∀ (R_prime R_pp M_I M_II M_small : ℝ),
      R_prime + R_pp = M_I + M_II + M_small →
      R_pp < M_I + M_small - |M_II| →
      0 < R_prime) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z S A hrough
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, hmz, hr⟩ := hrough m hm
    rw [cuberough_liouville_eq_ite hm1 hmz hr]
    by_cases hp : m.Prime
    · simp only [hp, ↓reduceIte]; ring
    · simp only [hp, ↓reduceIte]; ring
  · intro I J X b
    dsimp only
    have hG_nn : 0 ≤ ∑ k ∈ J, (∑ d ∈ I, X d k) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    have hDO : (∑ k ∈ J, ∑ d ∈ I, (X d k) ^ 2) +
        ((∑ k ∈ J, (∑ d ∈ I, X d k) ^ 2) - (∑ k ∈ J, ∑ d ∈ I, (X d k) ^ 2)) =
        ∑ k ∈ J, (∑ d ∈ I, X d k) ^ 2 := by ring
    refine ⟨by linarith, ?_⟩
    rw [hDO]
    exact finset_cauchy_schwarz J b (fun k => ∑ d ∈ I, X d k)
  · intro I J X hJpos
    dsimp only
    have hDO : (∑ k ∈ J, ∑ d ∈ I, (X d k) ^ 2) +
        ((∑ k ∈ J, (∑ d ∈ I, X d k) ^ 2) - (∑ k ∈ J, ∑ d ∈ I, (X d k) ^ 2)) =
        ∑ k ∈ J, (∑ d ∈ I, X d k) ^ 2 := by ring
    rw [hDO]
    have hcs := finset_cauchy_schwarz J (fun k => (liouville k : ℝ)) (fun k => ∑ d ∈ I, X d k)
    have hnorm : (∑ k ∈ J, ((liouville k : ℝ)) ^ 2) = (J.card : ℝ) := by
      calc
        (∑ k ∈ J, ((liouville k : ℝ)) ^ 2) = ∑ k ∈ J, (1 : ℝ) :=
          Finset.sum_congr rfl fun k hk => liouville_sq_one (hJpos k hk)
        _ = (J.card : ℝ) := by simp
    simpa [hnorm] using hcs
  · intro P K A hP
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h1, h2⟩ := hP x hx
    have hnp : ¬ (x.1 * x.2).Prime :=
      Nat.not_prime_mul (by omega : x.1 ≠ 1) (by omega : x.2 ≠ 1)
    simp [hnp]
  · intro R_prime R_pp M_I M_II M_small heq hlt
    have habs : -|M_II| ≤ M_II := neg_abs_le M_II
    linarith
