import Mathlib

open Finset
namespace Goldbach.ReflectionBalance

private theorem cosh_step (x y t : ℝ) (hy : |y| ≤ 1) :
    Real.cosh (x + t * y) + Real.cosh (x - t * y) ≤
      2 * Real.cosh x * Real.exp (t ^ 2 / 2) := by
  have hy' := abs_le.mp hy
  have hs : (t * y) ^ 2 ≤ t ^ 2 := by
    rw [mul_pow]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy'.2) (show 0 ≤ 1+y by linarith [hy'.1])]
    simpa using mul_le_mul_of_nonneg_left hy2 (sq_nonneg t)
  have hc := (Real.cosh_le_exp_half_sq (t * y)).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs (by norm_num)))
  rw [sub_eq_add_neg, Real.cosh_add, Real.cosh_add, Real.cosh_neg, Real.sinh_neg]
  nlinarith only [mul_le_mul_of_nonneg_left hc (Real.cosh_pos x).le]

private theorem balance_potential {κ ι : Type*} [DecidableEq ι]
    (I : Finset κ) (a : κ → ι → ℝ) (t : ℝ) (S : Finset ι)
    (ha : ∀ i ∈ I, ∀ j ∈ S, |a i j| ≤ 1) :
    ∃ σ : ι → Bool, ∑ i ∈ I, Real.cosh (t * ∑ j ∈ S, if σ j then a i j else -(a i j)) ≤
      (I.card : ℝ) * Real.exp (S.card * (t ^ 2 / 2)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => true, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨σ, hσ⟩ := ih (fun i hi k hk => ha i hi k (mem_insert_of_mem hk))
    let x (i : κ) := t * ∑ k ∈ S, if σ k then a i k else -(a i k)
    let C := (I.card : ℝ) * Real.exp ((S.card : ℝ) * (t ^ 2 / 2)) * Real.exp (t ^ 2 / 2)
    have hc : (∑ i ∈ I, Real.cosh (x i + t * a i j)) +
        ∑ i ∈ I, Real.cosh (x i - t * a i j) ≤ 2 * C := by
      calc
        _ = ∑ i ∈ I, (Real.cosh (x i + t * a i j) + Real.cosh (x i - t * a i j)) := by
          rw [Finset.sum_add_distrib]
        _ ≤ ∑ i ∈ I, (2 * Real.cosh (x i) * Real.exp (t ^ 2 / 2)) :=
          Finset.sum_le_sum fun i hi => cosh_step _ _ _ (ha i hi j (mem_insert_self _ _))
        _ ≤ 2 * C := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          dsimp [C, x]
          nlinarith only [mul_le_mul_of_nonneg_right hσ (Real.exp_pos (t ^ 2 / 2)).le]
    have hC : C = (I.card : ℝ) * Real.exp (((insert j S).card : ℝ) * (t ^ 2 / 2)) := by
      rw [card_insert_of_notMem hj, Nat.cast_add_one, add_mul, one_mul, Real.exp_add]
      dsimp [C]
      ring
    have hrow (b : Bool) (i : κ) :
        t * ∑ k ∈ insert j S, (if (Function.update σ j b) k then a i k else -(a i k)) =
          x i + (if b then t * a i j else -(t * a i j)) := by
      rw [Finset.sum_insert hj, Function.update_self]
      have he : (∑ k ∈ S, if (Function.update σ j b) k then a i k else -(a i k)) =
          ∑ k ∈ S, if σ k then a i k else -(a i k) := by
        exact Finset.sum_congr rfl fun k hk => by
          rw [Function.update_of_ne (show k ≠ j from fun h => hj (h ▸ hk))]
      rw [he]; dsimp [x]
      cases b <;> simp <;> ring
    by_cases hp : ∑ i ∈ I, Real.cosh (x i + t * a i j) ≤ C
    · refine ⟨Function.update σ j true, ?_⟩
      simpa only [hrow, ite_true, Bool.true_eq, decide_true, ← hC] using hp
    · refine ⟨Function.update σ j false, ?_⟩
      have hm : ∑ i ∈ I, Real.cosh (x i - t * a i j) ≤ C := by linarith
      simpa only [hrow, Bool.false_eq_true, ite_false, ← sub_eq_add_neg, ← hC] using hm

/-- Simultaneously balance every row of a finite matrix of entries of absolute value at most one. -/
private theorem exists_signs {κ ι : Type*} (I : Finset κ) (S : Finset ι)
    (hI : I.Nonempty) (hS : S.Nonempty) (a : κ → ι → ℝ)
    (ha : ∀ i ∈ I, ∀ j ∈ S, |a i j| ≤ 1) :
    ∃ σ : ι → Bool, ∀ i ∈ I, |∑ j ∈ S, if σ j then a i j else -(a i j)| ≤
      Real.sqrt (2 * (S.card : ℝ) * Real.log (2 * (I.card : ℝ))) := by
  classical
  let n := (S.card : ℝ)
  let m := (I.card : ℝ)
  let b := Real.sqrt (2 * n * Real.log (2 * m))
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Finset.card_pos.mpr hS
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ I.card from Finset.card_pos.mpr hI)
  have hl : 0 < Real.log (2 * m) := Real.log_pos (by linarith)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb2 : b ^ 2 = 2 * n * Real.log (2 * m) := Real.sq_sqrt (by positivity)
  let t := b / n
  have ht : 0 < t := div_pos hb hn
  have htb : t * b = 2 * Real.log (2 * m) := by
    dsimp [t]; field_simp; nlinarith only [hb2]
  have hnt : n * (t ^ 2 / 2) = Real.log (2 * m) := by
    dsimp [t]; field_simp; nlinarith only [hb2]
  obtain ⟨σ, hσ⟩ := balance_potential I a t S ha
  refine ⟨σ, fun i hi => ?_⟩
  let z := ∑ j ∈ S, if σ j then a i j else -(a i j)
  have hsingle : Real.cosh (t * z) ≤ m * Real.exp (n * (t ^ 2 / 2)) :=
    (Finset.single_le_sum (fun k _ => (Real.cosh_pos
      (t * ∑ j ∈ S, if σ j then a k j else -(a k j))).le) hi).trans hσ
  have hexp : Real.exp |t * z| ≤ 2 * Real.cosh (t * z) := by
    rw [Real.cosh_eq]
    rcases le_total 0 (t * z) with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(t*z))]
    · rw [abs_of_nonpos h]; linarith [Real.exp_pos (t*z)]
  have he : Real.exp |t*z| ≤ Real.exp (t*b) := by
    calc
      _ ≤ 2 * (m * Real.exp (n * (t^2/2))) := by linarith
      _ = Real.exp (t*b) := by
        rw [hnt, htb, two_mul (Real.log _), Real.exp_add,
          Real.exp_log (show 0 < 2 * m by linarith)]
        ring
  have hi' := Real.exp_le_exp.mp he
  rw [abs_mul, abs_of_pos ht] at hi'
  exact (le_of_mul_le_mul_left hi' ht)

end Goldbach.ReflectionBalance


namespace Goldbach.ReflectionNorm

/-- Convert the real and imaginary estimates for a nontrivial Fourier coefficient
of a reflection-hole set into a uniform counting-measure bound. -/
private theorem norm_le_three {M m : ℕ} (hM : 2 ≤ M) (hm : 2 * m ≤ M) (z : ℂ)
    (hre : |z.re| ≤ 1)
    (him : |z.im| ≤ Real.sqrt (2 * (m : ℝ) * Real.log (2 * (M : ℝ)))) :
    ‖z‖ ≤ 3 * Real.sqrt ((M : ℝ) * Real.log M) := by
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hmr : 2 * (m : ℝ) ≤ M := by exact_mod_cast hm
  have hMp : 0 < (M : ℝ) := by linarith
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  have hlogM := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hMr
  have hlogpos : 0 ≤ Real.log M := by linarith
  have hbase : 1 ≤ (M : ℝ) * Real.log M := by
    calc
      1 = (2 : ℝ) * (1/2) := by norm_num
      _ ≤ _ := mul_le_mul hMr (le_trans hlog2 hlogM) (by norm_num) hMp.le
  have hlogtwice : Real.log (2 * (M : ℝ)) ≤ 2 * Real.log M := by
    rw [Real.log_mul (by norm_num) hMp.ne']
    linarith
  have hrad : 2 * (m : ℝ) * Real.log (2 * (M : ℝ)) ≤
      (M : ℝ) * (2 * Real.log M) :=
    mul_le_mul hmr hlogtwice (Real.log_nonneg (by linarith)) hMp.le
  have hsM := Real.sq_sqrt (mul_nonneg hMp.le hlogpos)
  have hsarg := Real.sq_sqrt (mul_nonneg (by positivity : 0 ≤ 2 * (m : ℝ))
      (Real.log_nonneg (by linarith : 1 ≤ 2 * (M : ℝ))))
  have hre2 := (sq_le_sq₀ (abs_nonneg z.re) (by norm_num)).mpr hre
  have him2 := (sq_le_sq₀ (abs_nonneg z.im) (Real.sqrt_nonneg _)).mpr him
  rw [sq_abs] at hre2 him2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [Complex.sq_norm_sub_sq_re z, hre2, him2, hrad, hsM, hsarg, hbase]

end Goldbach.ReflectionNorm


namespace Goldbach.ReflectionHole

open Finset

/-- Reflection of the argument conjugates the standard character. -/
private theorem stdAddChar_neg_eq_conj {M : ℕ} [NeZero M] (x : ZMod M) :
    ZMod.stdAddChar (-x) = starRingEnd ℂ (ZMod.stdAddChar x) := by
  change ((ZMod.toCircle (-x) : Circle) : ℂ) =
    starRingEnd ℂ ((ZMod.toCircle x : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Nontrivial frequencies have zero total character sum over natural representatives. -/
private theorem sum_stdAddChar_range {M : ℕ} [NeZero M] {r : ℕ} (hr : 0 < r) (hrM : r < M) :
    ∑ k ∈ range M, ZMod.stdAddChar (-(r : ZMod M) * (k : ZMod M)) = 0 := by
  classical
  have hr' : (r : ZMod M) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hrM, ZMod.val_zero] at this
    omega
  calc
    _ = ∑ k : ZMod M, ZMod.stdAddChar (k * -(r : ZMod M)) := by
      apply sum_bij' (s := range M) (t := univ) (fun (k : ℕ) _ => (k : ZMod M)) (fun (k : ZMod M) _ => k.val)
      · simp
      · exact fun k _ => mem_range.mpr (ZMod.val_lt k)
      · exact fun k hk => ZMod.val_natCast_of_lt (mem_range.mp hk)
      · exact fun k _ => ZMod.natCast_zmod_val k
      · exact fun k _ => congrArg ZMod.stdAddChar (mul_comm _ _)
    _ = 0 := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M)]
      simp [hr']

/-- Pair the natural representatives k and 2m-k. The real parts coincide,
and only the two self-inverse residues 0 and m lie outside these pairs. -/
private theorem reflection_real_bound {m r : ℕ} [NeZero (2*m)] (hm : 2 ≤ m)
    (hr : 0 < r) (hrM : r < 2*m) :
    |∑ k ∈ Ioo 0 m, (ZMod.stdAddChar (-(r : ZMod (2*m)) * (k : ZMod (2*m)))).re| ≤ 1 := by
  classical
  let f (k : ℕ) : ℝ := (ZMod.stdAddChar (-(r : ZMod (2*m)) * (k : ZMod (2*m)))).re
  have hzero : ∑ k ∈ range (2*m), f k = 0 := by
    have h := congrArg Complex.re (sum_stdAddChar_range hr hrM)
    simpa [Complex.re_sum, f] using h
  have reflect (k : ℕ) (hk : k ≤ 2*m) : f (2*m-k) = f k := by
    dsimp [f]
    rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub, mul_neg, stdAddChar_neg_eq_conj]
    exact Complex.conj_re _
  have hpair : (∑ k ∈ Ico (m+1) (2*m), f k) = ∑ k ∈ Ico 1 m, f k := by
    have h := sum_Ico_reflect f 1 (m := m) (n := 2*m) (by omega)
    rw [show 2*m+1-m = m+1 by omega, show 2*m+1-1 = 2*m by omega] at h
    rw [← h]
    exact sum_congr rfl (fun k hk => reflect k (by have := (mem_Ico.mp hk).2; omega))
  have hinterval : Ioo 0 m = Ico 1 m := by ext k; simp; omega
  change |∑ k ∈ Ioo 0 m, f k| ≤ 1
  rw [hinterval]
  have hlow := sum_Ico_eq_sub f (m := 1) (n := m) (by omega)
  have hhigh := sum_Ico_eq_sub f (m := m+1) (n := 2*m) (by omega)
  rw [hzero, sum_range_succ, hpair] at hhigh
  have h0 : f 0 = 1 := by simp [f, AddChar.map_zero_eq_one]
  simp only [sum_range_one, h0] at hlow
  have hunit : |f m| ≤ 1 := (Complex.abs_re_le_norm _).trans (by simp [ZMod.stdAddChar_apply])
  rw [abs_le] at hunit ⊢
  constructor <;> linarith

end Goldbach.ReflectionHole


namespace Goldbach.ReflectionHole

private def choosePoint (m : ℕ) (σ : ℕ → Bool) (k : ℕ) : ℕ :=
  if σ k then k else 2 * m - k

private def chosenSet (m : ℕ) (σ : ℕ → Bool) : Finset ℕ :=
  (Finset.Ioo 0 m).image (choosePoint m σ)

private theorem point_injective (m : ℕ) (σ : ℕ → Bool) :
    Set.InjOn (choosePoint m σ) (Finset.Ioo 0 m : Finset ℕ) := by
  intro a ha b hb hab
  obtain ⟨ha₀, ham⟩ := Finset.mem_Ioo.mp ha
  obtain ⟨hb₀, hbm⟩ := Finset.mem_Ioo.mp hb
  unfold choosePoint at hab
  split at hab <;> split at hab <;> omega

private theorem chosenSet_card (m : ℕ) (σ : ℕ → Bool) : (chosenSet m σ).card = m - 1 := by
  rw [chosenSet, Finset.card_image_of_injOn (point_injective m σ), Nat.card_Ioo]
  omega

private theorem chosenSet_lt {m : ℕ} {σ : ℕ → Bool} {a : ℕ} (ha : a ∈ chosenSet m σ) :
    a < 2 * m := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hk₀,hkm⟩ := Finset.mem_Ioo.mp hk
  unfold choosePoint
  split <;> omega

private theorem chosenSet_no_pair {m : ℕ} {σ : ℕ → Bool} {a b : ℕ}
    (ha : a ∈ chosenSet m σ) (hb : b ∈ chosenSet m σ) : (a+b) % (2*m) ≠ 0 := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hk₀,hkm⟩ := Finset.mem_Ioo.mp hk
  obtain ⟨hl₀,hlm⟩ := Finset.mem_Ioo.mp hl
  have hz : 0 < choosePoint m σ k + choosePoint m σ l := by
    unfold choosePoint; split <;> split <;> omega
  have hlt : choosePoint m σ k + choosePoint m σ l < 2*m + 2*m := by
    unfold choosePoint; split <;> split <;> omega
  have hne : choosePoint m σ k + choosePoint m σ l ≠ 2*m := by
    unfold choosePoint
    split <;> rename_i hsk <;> split <;> rename_i hsl <;> intro he
    · omega
    · exact hsl ((congrArg σ (show l = k by omega)).trans hsk)
    · exact hsk ((congrArg σ (show k = l by omega)).trans hsl)
    · omega
  by_cases h : choosePoint m σ k + choosePoint m σ l < 2*m
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem sum_chosenSet {G : Type*} [AddCommMonoid G] (m : ℕ) (σ : ℕ → Bool) (f : ℕ → G) :
    ∑ x ∈ chosenSet m σ, f x = ∑ k ∈ Finset.Ioo 0 m, f (choosePoint m σ k) :=
  Finset.sum_image fun _ ha _ hb hab => point_injective m σ ha hb hab

end Goldbach.ReflectionHole

namespace Goldbach.ReflectionHole

open Finset

private theorem balancedSpectrum {m : ℕ} [NeZero (2*m)] (hm : 2 ≤ m)
    (hreal : ∀ r : ℕ, 0 < r → r < 2*m →
      |∑ k ∈ Ioo 0 m, (ZMod.stdAddChar (-(r:ZMod (2*m)) * (k:ZMod (2*m)))).re| ≤ 1) :
    ∃ σ : ℕ → Bool, ∀ r : ℕ, 0 < r → r < 2*m →
      ‖∑ k ∈ Ioo 0 m, ZMod.stdAddChar (-(r : ZMod (2*m)) *
        ((if σ k then k else 2*m-k : ℕ) : ZMod (2*m)))‖ ≤
          3 * Real.sqrt (((2*m : ℕ) : ℝ) * Real.log (2*m : ℕ)) := by
  classical
  let P (r k : ℕ) : ℂ := ZMod.stdAddChar (-(r : ZMod (2*m)) * (k : ZMod (2*m)))
  have norm_P (r k : ℕ) : ‖P r k‖ = 1 := by
    simp [P, ZMod.stdAddChar_apply]
  have reflected (r k : ℕ) (hk : k ∈ Ioo 0 m) :
      P r (2*m-k) = starRingEnd ℂ (P r k) := by
    have hkm : k ≤ 2*m := by obtain ⟨_, h⟩ := mem_Ioo.mp hk; omega
    dsimp [P]
    rw [Nat.cast_sub hkm, ZMod.natCast_self, zero_sub, mul_neg]
    change ((ZMod.toCircle (-_) : Circle) : ℂ) = starRingEnd ℂ ((ZMod.toCircle _ : Circle) : ℂ)
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  obtain ⟨σ, hσ⟩ := Goldbach.ReflectionBalance.exists_signs (range (2*m)) (Ioo 0 m)
    ⟨0, mem_range.mpr (by omega)⟩ ⟨1, mem_Ioo.mpr (by omega)⟩
    (fun r k => (P r k).im) (fun r _ k _ => (Complex.abs_im_le_norm _).trans (norm_P r k).le)
  refine ⟨σ, fun r hr hrM => ?_⟩
  let F : ℂ := ∑ k ∈ Ioo 0 m, P r (if σ k then k else 2*m-k)
  have hre : F.re = ∑ k ∈ Ioo 0 m, (P r k).re := by
    rw [show F.re = _ from Complex.re_sum ..]
    apply sum_congr rfl
    intro k hk
    cases σ k <;> simp [reflected r k hk]
  have him : F.im = ∑ k ∈ Ioo 0 m, if σ k then (P r k).im else -(P r k).im := by
    rw [show F.im = _ from Complex.im_sum ..]
    apply sum_congr rfl
    intro k hk
    cases σ k <;> simp [reflected r k hk]
  have hsize : 2 * (Ioo 0 m).card ≤ 2*m := by simp [Nat.card_Ioo]
  apply Goldbach.ReflectionNorm.norm_le_three (by omega : 2 ≤ 2*m) hsize F
  · rw [hre]; exact hreal r hr hrM
  · rw [him]; simpa only [card_range] using hσ r (mem_range.mpr hrM)

end Goldbach.ReflectionHole

/-- The counting Fourier transform of a reflection-free half-set has uniformly small nonzero coefficients. -/
theorem Goldbach.ReflectionHoleAllEven :
∀ (M : ℕ) [NeZero M], 4 ≤ M → Even M →
  ∃ D : Finset ℕ, D.card = M / 2 - 1 ∧
    (∀ a ∈ D, a < M) ∧
    (∀ a ∈ D, ∀ b ∈ D, (a + b) % M ≠ 0) ∧
    (∀ k : ℕ, 0 < k → k < M / 2 → k ∈ D ∨ M - k ∈ D) ∧
    ∀ r : ℕ, 0 < r → r < M →
      ‖∑ x ∈ D, ZMod.stdAddChar (-(r : ZMod M) * (x : ZMod M))‖ ≤
        1 + 6 * Real.sqrt ((M : ℝ) * Real.log M) := by
  intro M _ hM hE
  obtain ⟨m, hm'⟩ := hE
  rw [← two_mul] at hm'
  subst M
  have hm : 2 ≤ m := by omega
  obtain ⟨σ, hσ⟩ := Goldbach.ReflectionHole.balancedSpectrum hm
    (fun _ hr hrM => Goldbach.ReflectionHole.reflection_real_bound hm hr hrM)
  refine ⟨Goldbach.ReflectionHole.chosenSet m σ, ?_, fun _ ha => Goldbach.ReflectionHole.chosenSet_lt ha,
    fun _ ha _ hb => Goldbach.ReflectionHole.chosenSet_no_pair ha hb, ?_, ?_⟩
  · rw [Goldbach.ReflectionHole.chosenSet_card]; omega
  · intro k hk hkm
    have hkS : k ∈ Finset.Ioo 0 m := Finset.mem_Ioo.mpr ⟨hk, by omega⟩
    have hchoose := Finset.mem_image_of_mem (Goldbach.ReflectionHole.choosePoint m σ) hkS
    change k ∈ (Finset.Ioo 0 m).image _ ∨ 2*m-k ∈ (Finset.Ioo 0 m).image _
    cases hs : σ k
    · exact Or.inr (by simpa [Goldbach.ReflectionHole.choosePoint, hs] using hchoose)
    · exact Or.inl (by simpa [Goldbach.ReflectionHole.choosePoint, hs] using hchoose)
  · intro r hr hrM
    rw [Goldbach.ReflectionHole.sum_chosenSet]
    exact (hσ r hr hrM).trans (by linarith [Real.sqrt_nonneg (((2*m : ℕ):ℝ)*Real.log (2*m : ℕ))])
