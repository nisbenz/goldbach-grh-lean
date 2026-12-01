import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

private theorem pow_three_ge_self (k : ℕ) : (k : ℤ) ≤ (3 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : (1 : ℤ) ≤ (3 : ℤ) ^ k := one_le_pow₀ (by decide : (1 : ℤ) ≤ 3)
    push_cast
    rw [pow_succ]
    omega

private theorem odd_abs_sub_iff_even_quot {P c x k : ℤ}
    (hP : Odd P) (hc : Odd c) (hx : Odd x) :
    Odd |c * x - k * P| ↔ Even k := by
  obtain ⟨p, rfl⟩ := hP
  obtain ⟨q, rfl⟩ := hc
  obtain ⟨r, rfl⟩ := hx
  have hparity : Odd (|((2 * q + 1) * (2 * r + 1) - k * (2 * p + 1))|) ↔
      Odd ((2 * q + 1) * (2 * r + 1) - k * (2 * p + 1)) := by
    rcases le_or_gt 0 ((2 * q + 1) * (2 * r + 1) - k * (2 * p + 1)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, odd_neg]
  rw [hparity]
  constructor
  · rintro ⟨m, hm⟩
    have hcalc : (2 * q + 1) * (2 * r + 1) - k * (2 * p + 1) =
        2 * (2 * q * r + q + r - k * p) + 1 - k := by ring
    refine ⟨2 * q * r + q + r - m - k * p, ?_⟩
    omega
  · rintro ⟨m, rfl⟩
    refine ⟨2 * q * r + q + r - m * (2 * p + 1), ?_⟩
    ring

/-- No nonempty subset of odd central representatives is closed under centered
tripling (closing the second arm of the (2,3) commuting square), while for
general odd multipliers the centered image is odd iff the wrap quotient is even,
allowing nonempty odd invariant subsets starting at c = 5 (witness {1, 5} mod 13). -/
theorem Goldbach.LiouvilleTriplingSupport :
    (∀ (P : ℤ) (f : ℤ → ℤ), Odd P → ¬ (3 : ℤ) ∣ P →
      (∀ x : ℤ, f x ≠ 0 → 0 < x ∧ 2 * x < P ∧ Odd x) →
      (∀ x : ℤ, f x ≠ 0 →
        (6 * x < P → f (3 * x) ≠ 0) ∧
        (P < 6 * x ∧ 3 * x < P → f (P - 3 * x) ≠ 0) ∧
        (P < 3 * x → f (3 * x - P) ≠ 0)) →
      ∀ x : ℤ, f x = 0) ∧
    (∀ (P c x k : ℤ), Odd P → Odd c → Odd x →
      (Odd |c * x - k * P| ↔ Even k)) ∧
    (∃ f : ℤ → ℤ, (∃ x : ℤ, f x ≠ 0) ∧
      (∀ x : ℤ, f x ≠ 0 → 0 < x ∧ 2 * x < 13 ∧ Odd x) ∧
      (∀ x : ℤ, f x ≠ 0 → ∃ k : ℤ, f |5 * x - k * 13| ≠ 0 ∧ 2 * |5 * x - k * 13| < 13)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P f hPodd hP3 hsupport hclosed x
    by_contra hx
    have hstep (y : ℤ) (hy : f y ≠ 0) : f (3 * y) ≠ 0 := by
      obtain ⟨hypos, hybound, hyodd⟩ := hsupport y hy
      have hne3 : 3 * y ≠ P := fun h => hP3 ⟨y, by omega⟩
      have hne6 : 6 * y ≠ P := fun h => hP3 ⟨2 * y, by omega⟩
      by_cases hsmall : 6 * y < P
      · exact (hclosed y hy).1 hsmall
      · by_cases hmid : 3 * y < P
        · have hodd_img := (hsupport (P - 3 * y) ((hclosed y hy).2.1 ⟨by omega, hmid⟩)).2.2
          obtain ⟨p, hp⟩ := hPodd
          obtain ⟨q, hq⟩ := hyodd
          obtain ⟨r, hr⟩ := hodd_img
          omega
        · have hodd_img := (hsupport (3 * y - P) ((hclosed y hy).2.2 (by omega))).2.2
          obtain ⟨p, hp⟩ := hPodd
          obtain ⟨q, hq⟩ := hyodd
          obtain ⟨r, hr⟩ := hodd_img
          omega
    let traj : ℕ → ℤ := Nat.rec x (fun _ y => 3 * y)
    have hnz (k : ℕ) : f (traj k) ≠ 0 := by
      induction k with
      | zero => exact hx
      | succ k ih => exact hstep _ ih
    have hexp (k : ℕ) : traj k = (3 : ℤ) ^ k * x := by
      induction k with
      | zero => simp [traj]
      | succ k ih =>
        change 3 * traj k = _
        rw [ih, pow_succ]
        ring
    obtain ⟨hxpos, hxbound, _⟩ := hsupport x hx
    have hPpos : 0 < P := by omega
    let k := P.toNat
    have hbig : P ≤ (3 : ℤ) ^ k := by
      have hk : (k : ℤ) = P := Int.toNat_of_nonneg hPpos.le
      rw [← hk]
      exact pow_three_ge_self k
    obtain ⟨_, hkbound, _⟩ := hsupport (traj k) (hnz k)
    rw [hexp] at hkbound
    have hge : (3 : ℤ) ^ k ≤ (3 : ℤ) ^ k * x :=
      le_mul_of_one_le_right (pow_nonneg (by decide : (0 : ℤ) ≤ 3) k) (by omega)
    omega
  · intro P c x k hP hc hx
    exact odd_abs_sub_iff_even_quot hP hc hx
  · refine ⟨fun x => if x = 1 ∨ x = 5 then 1 else 0, ?_, ?_, ?_⟩
    · exact ⟨1, by decide⟩
    · intro x hx
      by_cases h1 : x = 1
      · subst h1; exact ⟨by decide, by decide, ⟨0, by norm_num⟩⟩
      · by_cases h5 : x = 5
        · subst h5; exact ⟨by decide, by decide, ⟨2, by norm_num⟩⟩
        · simp [h1, h5] at hx
    · intro x hx
      by_cases h1 : x = 1
      · subst h1
        exact ⟨0, by decide, by decide⟩
      · by_cases h5 : x = 5
        · subst h5
          exact ⟨2, by decide, by decide⟩
        · simp [h1, h5] at hx
