import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open ArithmeticFunction

private theorem liouville_eq_one_or_neg_one {n : ℕ} (hn : 0 < n) :
    liouville n = 1 ∨ liouville n = -1 := by
  rw [liouville_apply (Nat.ne_of_gt hn)]
  exact neg_one_pow_eq_or ℤ _

private theorem liouville_sq_real {n : ℕ} (hn : 0 < n) :
    ((liouville n : ℝ) * (liouville n : ℝ)) = 1 := by
  rcases liouville_eq_one_or_neg_one hn with h | h <;> simp [h]

private theorem local_factor_prime {p : ℕ} (hp : 2 < p) :
    (1 + 1 / ((p : ℝ) - 2)) / (1 + (1 / ((p : ℝ) - 2)) / (p : ℝ)) =
      (p : ℝ) / ((p : ℝ) - 1) := by
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : ((p : ℝ) - 1) ≠ 0 := by linarith
  have hp2 : ((p : ℝ) - 2) ≠ 0 := by linarith
  have hden : (1 : ℝ) + (1 / ((p : ℝ) - 2)) / (p : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) := by linarith
    positivity
  rw [div_eq_div_iff hden hp1]
  field_simp [hp0, hp2]
  ring

private theorem squarefree_prod_primeFactors {d : ℕ} (hsq : Squarefree d) :
    (∏ p ∈ d.primeFactors, p) = d :=
  Nat.prod_primeFactors_of_squarefree hsq

private theorem squarefree_totient_eq_prod {d : ℕ} (hsq : Squarefree d) :
    (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
  have hcast : (Nat.totient d : ℚ) = (d : ℚ) * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors d
  have hreal : (Nat.totient d : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa [Rat.cast_prod] using congrArg (fun q : ℚ => (q : ℝ)) hcast
  rw [hreal]
  have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    simpa [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℝ)) (squarefree_prod_primeFactors hsq).symm
  rw [hd_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
  field_simp [hp0]

private theorem prod_local_factor_squarefree {d : ℕ} (hodd : Odd d) (hsq : Squarefree d) :
    (∏ p ∈ d.primeFactors,
      (1 + 1 / ((p : ℝ) - 2)) / (1 + (1 / ((p : ℝ) - 2)) / (p : ℝ))) =
      (d : ℝ) / (Nat.totient d : ℝ) := by
  have hstep :
      (∏ p ∈ d.primeFactors,
        (1 + 1 / ((p : ℝ) - 2)) / (1 + (1 / ((p : ℝ) - 2)) / (p : ℝ))) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := hp_dvd
      omega
    exact local_factor_prime (by have := hp_prime.two_le; omega)
  rw [hstep, Finset.prod_div_distrib]
  have hnum : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    simpa [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℝ)) (squarefree_prod_primeFactors hsq)
  rw [hnum, squarefree_totient_eq_prod hsq]

private theorem list_prod_ge_pow_of_forall_gt (l : List ℕ) (z : ℕ) (h : ∀ p ∈ l, z < p) :
    z ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : z < a := h a (by simp)
    have hl : ∀ p ∈ l, z < p := fun p hp => h p (by simp [hp])
    have ih' := ih hl
    simp only [List.length_cons, List.prod_cons, pow_succ]
    have hmul : z ^ l.length * z ≤ l.prod * a := Nat.mul_le_mul ih' (Nat.le_of_lt ha)
    simpa [mul_comm] using hmul

private theorem liouville_eq_one_of_cuberough_not_prime {z m : ℕ}
    (hm1 : 1 < m) (hmz : m < z ^ 3) (hrough : ∀ p : ℕ, p.Prime → p ∣ m → z < p)
    (hnp : ¬ m.Prime) : liouville m = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hzpos : 0 < z := by
    by_contra hz
    have hz0 : z = 0 := by omega
    subst z
    simp at hmz
  have hlen_le : m.primeFactorsList.length ≤ 2 := by
    by_contra hnot
    have hlen : 3 ≤ m.primeFactorsList.length := by omega
    have hall : ∀ p ∈ m.primeFactorsList, z < p := fun p hp =>
      hrough p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    have hprod := list_prod_ge_pow_of_forall_gt m.primeFactorsList z hall
    rw [Nat.prod_primeFactorsList hm0] at hprod
    have hpow : z ^ 3 ≤ z ^ m.primeFactorsList.length := Nat.pow_le_pow_right hzpos hlen
    omega
  have hpos : 0 < cardFactors m := cardFactors_pos_iff_one_lt.mpr hm1
  have hne1 : cardFactors m ≠ 1 := fun h => hnp (cardFactors_eq_one_iff_prime.mp h)
  rw [← cardFactors_apply] at hlen_le
  have hcf2 : cardFactors m = 2 := by omega
  rw [liouville_apply hm0, hcf2]
  norm_num

/-- Exact structural core of the B-003 parity countermodel: prime-freeness,
local Goldbach factor matching, divisor-sum parity split, bilinear parity lock,
and strict-domination prime existence on cube-root-rough support. -/
theorem Goldbach.ParityCountermodelCore :
    (∀ (W : ℕ → ℝ), (∀ n : ℕ, 0 ≤ W n) →
      (∀ n : ℕ, 0 < n →
        0 ≤ W n * (1 + (ArithmeticFunction.liouville n : ℝ)) ∧
        0 ≤ W n * (1 - (ArithmeticFunction.liouville n : ℝ))) ∧
      (∀ p : ℕ, p.Prime →
        W p * (1 + (ArithmeticFunction.liouville p : ℝ)) = 0)) ∧
    (∀ p : ℕ, p.Prime → 2 < p →
      (1 + 1 / ((p : ℝ) - 2)) / (1 + (1 / ((p : ℝ) - 2)) / (p : ℝ)) =
        (p : ℝ) / ((p : ℝ) - 1)) ∧
    (∀ d : ℕ, 0 < d → Odd d → Squarefree d →
      (∏ p ∈ d.primeFactors,
        (1 + 1 / ((p : ℝ) - 2)) / (1 + (1 / ((p : ℝ) - 2)) / (p : ℝ))) =
        (d : ℝ) / (Nat.totient d : ℝ)) ∧
    (∀ (W : ℕ → ℝ) (d : ℕ) (S : Finset ℕ), 0 < d →
      (∑ m ∈ S, W (d * m) * (1 + (ArithmeticFunction.liouville (d * m) : ℝ))) =
        (∑ m ∈ S, W (d * m)) +
          (ArithmeticFunction.liouville d : ℝ) *
            (∑ m ∈ S, W (d * m) * (ArithmeticFunction.liouville m : ℝ)) ∧
      (∑ m ∈ S, W (d * m) * (1 - (ArithmeticFunction.liouville (d * m) : ℝ))) =
        (∑ m ∈ S, W (d * m)) -
          (ArithmeticFunction.liouville d : ℝ) *
            (∑ m ∈ S, W (d * m) * (ArithmeticFunction.liouville m : ℝ))) ∧
    (∀ (W : ℕ → ℝ) (P : Finset (ℕ × ℕ)),
      (∀ x ∈ P, 0 < x.1 ∧ 0 < x.2) →
      (∑ x ∈ P, W (x.1 * x.2) * (1 + (ArithmeticFunction.liouville (x.1 * x.2) : ℝ)) *
          (ArithmeticFunction.liouville x.1 : ℝ) * (ArithmeticFunction.liouville x.2 : ℝ)) =
        (∑ x ∈ P, W (x.1 * x.2) * (1 + (ArithmeticFunction.liouville (x.1 * x.2) : ℝ))) ∧
      (∑ x ∈ P, W (x.1 * x.2) * (1 - (ArithmeticFunction.liouville (x.1 * x.2) : ℝ)) *
          (ArithmeticFunction.liouville x.1 : ℝ) * (ArithmeticFunction.liouville x.2 : ℝ)) =
        -(∑ x ∈ P, W (x.1 * x.2) * (1 - (ArithmeticFunction.liouville (x.1 * x.2) : ℝ)))) ∧
    (∀ (z : ℕ) (S : Finset ℕ) (A : ℕ → ℝ),
      (∀ m ∈ S, 0 ≤ A m) →
      (∀ m ∈ S, 1 < m ∧ m < z ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p) →
      (∑ m ∈ S, A m * (ArithmeticFunction.liouville m : ℝ)) < (∑ m ∈ S, A m) →
      ∃ p ∈ S, p.Prime ∧ 0 < A p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hW
    refine ⟨?_, ?_⟩
    · intro n hn
      rcases liouville_eq_one_or_neg_one hn with h | h
      · rw [h]
        push_cast
        exact ⟨by linarith [hW n], by norm_num⟩
      · rw [h]
        push_cast
        exact ⟨by norm_num, by linarith [hW n]⟩
    · intro p hp
      have hlp : liouville p = -1 := by
        rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
        norm_num
      rw [hlp]
      norm_num
  · intro p _ hp
    exact local_factor_prime hp
  · intro d _ hodd hsq
    exact prod_local_factor_squarefree hodd hsq
  · intro W d S _
    constructor
    · calc
        (∑ m ∈ S, W (d * m) * (1 + (liouville (d * m) : ℝ)))
            = ∑ m ∈ S, (W (d * m) + (liouville d : ℝ) * (W (d * m) * (liouville m : ℝ))) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [liouville_apply_mul]
              push_cast
              ring
        _ = (∑ m ∈ S, W (d * m)) +
              ∑ m ∈ S, (liouville d : ℝ) * (W (d * m) * (liouville m : ℝ)) :=
              Finset.sum_add_distrib
        _ = (∑ m ∈ S, W (d * m)) +
              (liouville d : ℝ) * (∑ m ∈ S, W (d * m) * (liouville m : ℝ)) := by
              rw [← Finset.mul_sum]
    · calc
        (∑ m ∈ S, W (d * m) * (1 - (liouville (d * m) : ℝ)))
            = ∑ m ∈ S, (W (d * m) - (liouville d : ℝ) * (W (d * m) * (liouville m : ℝ))) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [liouville_apply_mul]
              push_cast
              ring
        _ = (∑ m ∈ S, W (d * m)) -
              ∑ m ∈ S, (liouville d : ℝ) * (W (d * m) * (liouville m : ℝ)) :=
              Finset.sum_sub_distrib _ _
        _ = (∑ m ∈ S, W (d * m)) -
              (liouville d : ℝ) * (∑ m ∈ S, W (d * m) * (liouville m : ℝ)) := by
              rw [← Finset.mul_sum]
  · intro W P hP
    constructor
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hpos : 0 < x.1 * x.2 := Nat.mul_pos (hP x hx).1 (hP x hx).2
      have hsq : (liouville (x.1 * x.2) : ℝ) * (liouville (x.1 * x.2) : ℝ) = 1 :=
        liouville_sq_real hpos
      have hmul : (liouville x.1 : ℝ) * (liouville x.2 : ℝ) = (liouville (x.1 * x.2) : ℝ) := by
        rw [liouville_apply_mul]; push_cast; rfl
      calc
        W (x.1 * x.2) * (1 + (liouville (x.1 * x.2) : ℝ)) *
            (liouville x.1 : ℝ) * (liouville x.2 : ℝ)
            = W (x.1 * x.2) * (1 + (liouville (x.1 * x.2) : ℝ)) *
                ((liouville x.1 : ℝ) * (liouville x.2 : ℝ)) := by ring
        _ = W (x.1 * x.2) * ((liouville (x.1 * x.2) : ℝ) +
              (liouville (x.1 * x.2) : ℝ) * (liouville (x.1 * x.2) : ℝ)) := by
              rw [hmul]; ring
        _ = W (x.1 * x.2) * (1 + (liouville (x.1 * x.2) : ℝ)) := by
              rw [hsq]; ring
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hpos : 0 < x.1 * x.2 := Nat.mul_pos (hP x hx).1 (hP x hx).2
      have hsq : (liouville (x.1 * x.2) : ℝ) * (liouville (x.1 * x.2) : ℝ) = 1 :=
        liouville_sq_real hpos
      have hmul : (liouville x.1 : ℝ) * (liouville x.2 : ℝ) = (liouville (x.1 * x.2) : ℝ) := by
        rw [liouville_apply_mul]; push_cast; rfl
      calc
        W (x.1 * x.2) * (1 - (liouville (x.1 * x.2) : ℝ)) *
            (liouville x.1 : ℝ) * (liouville x.2 : ℝ)
            = W (x.1 * x.2) * (1 - (liouville (x.1 * x.2) : ℝ)) *
                ((liouville x.1 : ℝ) * (liouville x.2 : ℝ)) := by ring
        _ = W (x.1 * x.2) * ((liouville (x.1 * x.2) : ℝ) -
              (liouville (x.1 * x.2) : ℝ) * (liouville (x.1 * x.2) : ℝ)) := by
              rw [hmul]; ring
        _ = -(W (x.1 * x.2) * (1 - (liouville (x.1 * x.2) : ℝ))) := by
              rw [hsq]; ring
  · intro z S A hAnonneg hrough hstrict
    by_contra hno
    push Not at hno
    have hge : ∑ m ∈ S, A m ≤ ∑ m ∈ S, A m * (liouville m : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      by_cases hp : m.Prime
      · have hle : A m ≤ 0 := hno m hm hp
        have h0 : A m = 0 := le_antisymm hle (hAnonneg m hm)
        simp [h0]
      · obtain ⟨hm1, hmz, hr⟩ := hrough m hm
        have hl1 : liouville m = 1 := liouville_eq_one_of_cuberough_not_prime hm1 hmz hr hp
        rw [hl1]
        simp
    linarith
