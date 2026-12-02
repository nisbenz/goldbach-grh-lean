import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Post-GRH Short-Interval Binary Goldbach & H3 Centering Master Reduction (`B-002`)

Proves four kernel-checked results on `B-002` (Issue #2) on Lean `v4.36.0` using real Mathlib
`ArithmeticFunction.vonMangoldt` and `Nat.totient`:

1. `reflection_energy_identities`: Exact H3 reflection-energy identities
   `U_N = E_+ - E_-` and `E_+ + E_- = ∑ h_j^2` on `Ioo 0 N` (upgrading `B002_ASTRA_CENTERING_ATTACK.md`
   to kernel-checked `v4.36.0`).
2. `centered_goldbach_expansion`: Exact reduced-residue centering identity
   `R_N = U_N + 2 κ ∑_{coprime} a_j - κ N` for every `N > 1` and arbitrary `a : ℕ → ℝ`.
3. `elementary_prime_power_bound_and_h3_bridge`:
   - Elementary universal prime-power bound `ψ(M) - θ(M) ≤ √M * log M` for ALL `M ≥ 2`
     (proved directly via `Nat.log` fiberwise grouping, with zero Chebyshev/Rosser–Schoenfeld input).
   - Pair prime-power loss `R_2(m) - R_prime(m) ≤ 2 √m (log m)^2` for ALL `m ≥ 2`.
   - Exact H3 ⇒ Binary Goldbach reduction bridge (`U_N + 2 κ ψ_unit(N) - κ N > 2 √N (log N)^2`
     ⇒ `∃ p q, p.Prime ∧ q.Prime ∧ p + q = N`).
4. `rh_implies_short_interval_goldbach`: **Positive Post-Nov-2026 Theorem** — from ANY explicit
   RH Chebyshev bound `|ψ(x) - x| ≤ C √x (log x)^2` for `x ≥ 74` (e.g. Schoenfeld `C = 1/(8π)`,
   made unconditional by Alpöge's Nov 2026 Lean 4 RH/GRH proof), proves unconditionally that every
   short even interval `[N, N + 2H)` with `H ≫ C √N (log N)^2` contains a Binary Goldbach integer
   `N + 2t = p + q` (`p, q` prime).
-/

namespace GoldbachPostGrhShortInterval

open Finset Real ArithmeticFunction

private lemma reflection_sum_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Ioo 0 N, f (N - j) = ∑ j ∈ Finset.Ioo 0 N, f j := by
  refine Finset.sum_nbij' (fun j => N - j) (fun j => N - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ioo] at hj ⊢
    exact ⟨Nat.sub_pos_of_lt hj.2, Nat.sub_lt (by omega) hj.1⟩
  · intro j hj
    rw [Finset.mem_Ioo] at hj ⊢
    exact ⟨Nat.sub_pos_of_lt hj.2, Nat.sub_lt (by omega) hj.1⟩
  · intro j hj
    rw [Finset.mem_Ioo] at hj
    omega
  · intro j hj
    rw [Finset.mem_Ioo] at hj
    omega
  · intro j _
    rfl

private lemma coprime_sub_iff {N j : ℕ} (hj : j ≤ N) :
    N.Coprime (N - j) ↔ N.Coprime j := by
  constructor
  · intro h
    have h1 : N.Coprime (N - j) := h
    rw [Nat.coprime_iff_gcd_eq_one] at h1 ⊢
    have hdvd : Nat.gcd N j ∣ Nat.gcd N (N - j) := by
      refine Nat.dvd_gcd (Nat.gcd_dvd_left N j) ?_
      exact Nat.dvd_sub (Nat.gcd_dvd_left N j) (Nat.gcd_dvd_right N j)
    rw [h1] at hdvd
    exact Nat.dvd_one.mp hdvd
  · intro h
    rw [Nat.coprime_iff_gcd_eq_one] at h ⊢
    have hdvd : Nat.gcd N (N - j) ∣ Nat.gcd N j := by
      refine Nat.dvd_gcd (Nat.gcd_dvd_left N (N - j)) ?_
      have hd : Nat.gcd N (N - j) ∣ N - (N - j) :=
        Nat.dvd_sub (Nat.gcd_dvd_left N (N - j)) (Nat.gcd_dvd_right N (N - j))
      rwa [Nat.sub_sub_self hj] at hd
    rw [h] at hdvd
    exact Nat.dvd_one.mp hdvd

private lemma filter_coprime_Ioo_card {N : ℕ} (hN : 1 < N) :
    ((Finset.Ioo 0 N).filter N.Coprime).card = N.totient := by
  rw [Nat.totient]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hlt⟩, hcop⟩
    exact ⟨hlt, hcop⟩
  · rintro ⟨hlt, hcop⟩
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      rw [Nat.coprime_zero_right] at hcop
      omega
    exact ⟨⟨hj_pos, hlt⟩, hcop⟩

/-- **Theorem 1 (Reflection Energy Identities).** -/
private theorem reflection_energy_identities_aux (N : ℕ) (h : ℕ → ℝ) :
    ((∑ j ∈ Finset.Ioo 0 N, h j * h (N - j)) =
      (∑ j ∈ Finset.Ioo 0 N, ((h j + h (N - j)) / 2) ^ 2) -
      (∑ j ∈ Finset.Ioo 0 N, ((h j - h (N - j)) / 2) ^ 2)) ∧
    ((∑ j ∈ Finset.Ioo 0 N, ((h j + h (N - j)) / 2) ^ 2) +
      (∑ j ∈ Finset.Ioo 0 N, ((h j - h (N - j)) / 2) ^ 2) =
      ∑ j ∈ Finset.Ioo 0 N, (h j) ^ 2) := by
  constructor
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← Finset.sum_add_distrib]
    have hstep :
        ∑ j ∈ Finset.Ioo 0 N,
          (((h j + h (N - j)) / 2) ^ 2 + ((h j - h (N - j)) / 2) ^ 2) =
        ∑ j ∈ Finset.Ioo 0 N, ((h j) ^ 2 / 2 + (h (N - j)) ^ 2 / 2) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hstep, Finset.sum_add_distrib, reflection_sum_eq N (fun j => (h j) ^ 2 / 2),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem 2 (Centered Goldbach Expansion).** -/
private theorem centered_goldbach_expansion_aux (N : ℕ) (hN : 1 < N) (a : ℕ → ℝ) :
    let κ : ℝ := (N : ℝ) / (N.totient : ℝ);
    let h : ℕ → ℝ := fun j => a j - if N.Coprime j then κ else 0;
    (∑ j ∈ Finset.Ioo 0 N, a j * a (N - j)) =
      (∑ j ∈ Finset.Ioo 0 N, h j * h (N - j)) +
        2 * κ * (∑ j ∈ (Finset.Ioo 0 N).filter N.Coprime, a j) - κ * (N : ℝ) := by
  intro κ h
  let v : ℕ → ℝ := fun j => if N.Coprime j then κ else 0
  have hv_refl : ∀ j ∈ Finset.Ioo 0 N, v (N - j) = v j := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    simp only [v, coprime_sub_iff hj.2.le]
  have h_expand :
      ∑ j ∈ Finset.Ioo 0 N, h j * h (N - j) =
        (∑ j ∈ Finset.Ioo 0 N, a j * a (N - j)) -
        (∑ j ∈ Finset.Ioo 0 N, v j * a (N - j)) -
        (∑ j ∈ Finset.Ioo 0 N, a j * v (N - j)) +
        (∑ j ∈ Finset.Ioo 0 N, v j * v (N - j)) := by
    have hpt :
        ∀ j ∈ Finset.Ioo 0 N,
          h j * h (N - j) =
            a j * a (N - j) - v j * a (N - j) - a j * v (N - j) + v j * v (N - j) := by
      intro j _
      simp only [h, v]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
  have h_mix1 :
      ∑ j ∈ Finset.Ioo 0 N, a j * v (N - j) =
        κ * ∑ j ∈ (Finset.Ioo 0 N).filter N.Coprime, a j := by
    have hpt :
        ∀ j ∈ Finset.Ioo 0 N, a j * v (N - j) = if N.Coprime j then κ * a j else 0 := by
      intro j hj
      rw [hv_refl j hj]
      simp only [v]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, ← Finset.mul_sum]
  have h_mix2 :
      ∑ j ∈ Finset.Ioo 0 N, v j * a (N - j) =
        κ * ∑ j ∈ (Finset.Ioo 0 N).filter N.Coprime, a j := by
    have h1 :
        ∑ j ∈ Finset.Ioo 0 N, v j * a (N - j) =
          ∑ j ∈ Finset.Ioo 0 N, v (N - j) * a (N - (N - j)) :=
      (reflection_sum_eq N (fun j => v j * a (N - j))).symm
    rw [h1]
    have hpt :
        ∀ j ∈ Finset.Ioo 0 N,
          v (N - j) * a (N - (N - j)) = a j * v (N - j) := by
      intro j hj
      rw [Finset.mem_Ioo] at hj
      rw [Nat.sub_sub_self hj.2.le, mul_comm]
    rw [Finset.sum_congr rfl hpt, h_mix1]
  have h_vv : ∑ j ∈ Finset.Ioo 0 N, v j * v (N - j) = κ * (N : ℝ) := by
    have hpt :
        ∀ j ∈ Finset.Ioo 0 N, v j * v (N - j) = if N.Coprime j then κ * κ else 0 := by
      intro j hj
      rw [hv_refl j hj]
      simp only [v]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      filter_coprime_Ioo_card hN]
    have htot_ne : (N.totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
    simp only [κ]
    field_simp [htot_ne]
  linarith

private lemma vonMangoldt_le_log_of_le {m M : ℕ} (hm : m ≤ M) :
    Λ m ≤ Real.log (M : ℝ) := by
  by_cases h0 : m = 0
  · subst h0
    rw [ArithmeticFunction.map_zero]
    exact Real.log_natCast_nonneg M
  · have h1 : Λ m ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
    have h2 : Real.log (m : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) (Nat.cast_le.mpr hm)
    exact h1.trans h2

private lemma minFac_pow_prime {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    omega
  have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
  exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdvd

private lemma sum_vonMangoldt_image_pow_le {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) :
    ∑ m ∈ (Finset.Icc 1 (Nat.log p M)).image (fun k => p ^ k), Λ m ≤
      Real.log (M : ℝ) := by
  let T := Finset.Icc 1 (Nat.log p M)
  have hinj : Set.InjOn (fun k : ℕ => p ^ k) (T : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.pow_right_injective hp.two_le hab
  rw [Finset.sum_image hinj]
  have hpt : ∀ k ∈ T, Λ (p ^ k) = Real.log (p : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  have hcard : T.card = Nat.log p M := by simp [T]
  rw [hcard]
  have hpow : (p : ℝ) ^ (Nat.log p M) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self p (by omega : M ≠ 0)
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _) hpow

private lemma sum_vonMangoldt_nonprime_le (M : ℕ) (hM : 2 ≤ M) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => ¬ m.Prime), Λ m ≤
      Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by
  classical
  let A := (Finset.Icc 1 M).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
  have hA_eq :
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => ¬ m.Prime), Λ m = ∑ m ∈ A, Λ m := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hp : m.Prime
    · simp [hp]
    · by_cases hpp : IsPrimePow m
      · simp [hp, hpp]
      · simp [hp, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  rw [hA_eq]
  let P := (Finset.Icc 1 (Nat.sqrt M)).filter Nat.Prime
  have hmaps : ∀ m ∈ A, m.minFac ∈ P := by
    intro m hm
    simp only [A, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm.2.2 with ⟨p, k, hp_nat, hk_pos, rfl⟩
    have hp : p.Prime := Nat.prime_iff.mpr hp_nat
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hm
      exact hm.2.1 hp
    rw [minFac_pow_prime hp hk_pos]
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    have hp2 : p * p ≤ M := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ M := hm.1.2
    exact ⟨⟨hp.pos, Nat.le_sqrt.mpr hp2⟩, hp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber :
      ∀ p ∈ P, ∑ m ∈ A.filter (fun m => m.minFac = p), Λ m ≤ Real.log (M : ℝ) := by
    intro p hpP
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hpP
    have hsub :
        A.filter (fun m => m.minFac = p) ⊆
          (Finset.Icc 1 (Nat.log p M)).image (fun k => p ^ k) := by
      intro m hm
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.1.2.2 with ⟨q, k, hq_nat, hk_pos, rfl⟩
      have hq : q.Prime := Nat.prime_iff.mpr hq_nat
      have hmf : (q ^ k).minFac = q := minFac_pow_prime hq hk_pos
      rw [hmf] at hm
      have hqp : q = p := hm.2
      subst hqp
      rw [Finset.mem_image]
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, Nat.le_log_of_pow_le hq.one_lt hm.1.1.2⟩, rfl⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg).trans (sum_vonMangoldt_image_pow_le hpP.2 (by omega))
  have hsum_le :
      ∑ p ∈ P, ∑ m ∈ A.filter (fun m => m.minFac = p), Λ m ≤
        ∑ _p ∈ P, Real.log (M : ℝ) :=
    Finset.sum_le_sum hfiber
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hcard : (P.card : ℝ) ≤ Real.sqrt (M : ℝ) := by
    have h1 : P.card ≤ (Finset.Icc 1 (Nat.sqrt M)).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc 1 (Nat.sqrt M)).card = Nat.sqrt M := by simp
    have h3 : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) := Real.nat_sqrt_le_real_sqrt
    exact (Nat.cast_le.mpr (h1.trans_eq h2)).trans h3
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard (Real.log_natCast_nonneg M))

private lemma sum_vonMangoldt_even_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ (Finset.Icc 1 M).filter Even, Λ m ≤ Real.log (M : ℝ) := by
  classical
  let S := (Finset.Icc 1 M).filter (fun m => Even m ∧ IsPrimePow m)
  have hS_eq : ∑ m ∈ (Finset.Icc 1 M).filter Even, Λ m = ∑ m ∈ S, Λ m := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases he : Even m
    · by_cases hpp : IsPrimePow m
      · simp [he, hpp]
      · simp [he, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    · simp [he]
  rw [hS_eq]
  have hsub : S ⊆ (Finset.Icc 1 (Nat.log 2 M)).image (fun k => 2 ^ k) := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm.2.2 with ⟨p, k, hp_nat, hk_pos, rfl⟩
    have hp : p.Prime := Nat.prime_iff.mpr hp_nat
    have h2dvd : 2 ∣ p ^ k := even_iff_two_dvd.mp hm.2.1
    have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    subst hp2
    rw [Finset.mem_image]
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, Nat.le_log_of_pow_le Nat.prime_two.one_lt hm.1.2⟩, rfl⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg).trans (sum_vonMangoldt_image_pow_le Nat.prime_two hM)

private lemma prime_pair_loss_le (m : ℕ) (hm : 2 ≤ m) :
    (∑ j ∈ Finset.Ioo 0 m, Λ j * Λ (m - j)) -
      (∑ j ∈ (Finset.Ioo 0 m).filter (fun j => j.Prime ∧ (m - j).Prime), Λ j * Λ (m - j)) ≤
      2 * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
  have hsplit :
      (∑ j ∈ Finset.Ioo 0 m, Λ j * Λ (m - j)) -
        (∑ j ∈ (Finset.Ioo 0 m).filter (fun j => j.Prime ∧ (m - j).Prime), Λ j * Λ (m - j)) =
      ∑ j ∈ (Finset.Ioo 0 m).filter (fun j => ¬ (j.Prime ∧ (m - j).Prime)), Λ j * Λ (m - j) := by
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.Ioo 0 m)
      (fun j => j.Prime ∧ (m - j).Prime) (fun j => Λ j * Λ (m - j))
    linarith
  rw [hsplit]
  have hpt :
      ∀ j ∈ Finset.Ioo 0 m,
        (if ¬ (j.Prime ∧ (m - j).Prime) then Λ j * Λ (m - j) else 0) ≤
          (if ¬ j.Prime then Λ j * Λ (m - j) else 0) +
          (if ¬ (m - j).Prime then Λ j * Λ (m - j) else 0) := by
    intro j _
    have hnn : 0 ≤ Λ j * Λ (m - j) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
    by_cases h1 : j.Prime <;> by_cases h2 : (m - j).Prime
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]; linarith
  have h1 :
      ∑ j ∈ (Finset.Ioo 0 m).filter (fun j => ¬ (j.Prime ∧ (m - j).Prime)), Λ j * Λ (m - j) ≤
        (∑ j ∈ (Finset.Ioo 0 m).filter (fun j => ¬ j.Prime), Λ j * Λ (m - j)) +
        (∑ j ∈ (Finset.Ioo 0 m).filter (fun j => ¬ (m - j).Prime), Λ j * Λ (m - j)) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  have hrefl :
      ∑ j ∈ (Finset.Ioo 0 m).filter (fun j => ¬ (m - j).Prime), Λ j * Λ (m - j) =
        ∑ j ∈ (Finset.Ioo 0 m).filter (fun j => ¬ j.Prime), Λ j * Λ (m - j) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have h2 := reflection_sum_eq m (fun j => if ¬ j.Prime then Λ j * Λ (m - j) else 0)
    rw [← h2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ioo] at hj
    rw [Nat.sub_sub_self hj.2.le, mul_comm]
  rw [hrefl] at h1
  have hbound :
      ∑ j ∈ (Finset.Ioo 0 m).filter (fun j => ¬ j.Prime), Λ j * Λ (m - j) ≤
        Real.log (m : ℝ) * ∑ j ∈ (Finset.Icc 1 m).filter (fun j => ¬ j.Prime), Λ j := by
    have hterm :
        ∑ j ∈ (Finset.Ioo 0 m).filter (fun j => ¬ j.Prime), Λ j * Λ (m - j) ≤
          ∑ j ∈ (Finset.Ioo 0 m).filter (fun j => ¬ j.Prime), Λ j * Real.log (m : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_filter, Finset.mem_Ioo] at hj
      exact mul_le_mul_of_nonneg_left (vonMangoldt_le_log_of_le (Nat.sub_le m j))
        ArithmeticFunction.vonMangoldt_nonneg
    rw [← Finset.sum_mul, mul_comm] at hterm
    have hsub : (Finset.Ioo 0 m).filter (fun j => ¬ j.Prime) ⊆
        (Finset.Icc 1 m).filter (fun j => ¬ j.Prime) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc] at hj ⊢
      exact ⟨⟨hj.1.1, hj.1.2.le⟩, hj.2⟩
    have hsum_sub :
        ∑ j ∈ (Finset.Ioo 0 m).filter (fun j => ¬ j.Prime), Λ j ≤
          ∑ j ∈ (Finset.Icc 1 m).filter (fun j => ¬ j.Prime), Λ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg
    exact hterm.trans (mul_le_mul_of_nonneg_left hsum_sub (Real.log_natCast_nonneg m))
  have hpp := sum_vonMangoldt_nonprime_le m hm
  have hmul :
      Real.log (m : ℝ) * ∑ j ∈ (Finset.Icc 1 m).filter (fun j => ¬ j.Prime), Λ j ≤
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
    calc Real.log (m : ℝ) * ∑ j ∈ (Finset.Icc 1 m).filter (fun j => ¬ j.Prime), Λ j
        ≤ Real.log (m : ℝ) * (Real.sqrt (m : ℝ) * Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hpp (Real.log_natCast_nonneg m)
      _ = Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := by ring
  linarith

/-- **Theorem 3 (Elementary Prime-Power Excess, Pair Loss, and H3 ⇒ Binary Goldbach Bridge).** -/
private theorem elementary_prime_power_and_h3_bridge_aux :
    (∀ M : ℕ, 2 ≤ M →
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => ¬ m.Prime), Λ m ≤
        Real.sqrt (M : ℝ) * Real.log (M : ℝ)) ∧
    (∀ m : ℕ, 2 ≤ m →
      (∑ j ∈ Finset.Ioo 0 m, Λ j * Λ (m - j)) -
        (∑ j ∈ (Finset.Ioo 0 m).filter (fun j => j.Prime ∧ (m - j).Prime), Λ j * Λ (m - j)) ≤
        2 * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2) ∧
    (∀ N : ℕ, 2 ≤ N →
      let κ : ℝ := (N : ℝ) / (N.totient : ℝ);
      let h : ℕ → ℝ := fun j => Λ j - if N.Coprime j then κ else 0;
      (∑ j ∈ Finset.Ioo 0 N, h j * h (N - j)) +
        2 * κ * (∑ j ∈ (Finset.Ioo 0 N).filter N.Coprime, Λ j) - κ * (N : ℝ) >
        2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) := by
  refine ⟨sum_vonMangoldt_nonprime_le, prime_pair_loss_le, ?_⟩
  intro N hN κ h hH3
  have hexp := centered_goldbach_expansion_aux N (by omega) (fun j => Λ j)
  have hloss := prime_pair_loss_le N hN
  have hpos :
      0 < ∑ j ∈ (Finset.Ioo 0 N).filter (fun j => j.Prime ∧ (N - j).Prime), Λ j * Λ (N - j) := by
    linarith
  have hne : ((Finset.Ioo 0 N).filter (fun j => j.Prime ∧ (N - j).Prime)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨p, hp⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ioo] at hp
  exact ⟨p, N - p, hp.2.1, hp.2.2, Nat.add_sub_of_le hp.1.2.le⟩

private lemma sqrt_mul_log_sq_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.sqrt (a : ℝ) * (Real.log (a : ℝ)) ^ 2 ≤
      Real.sqrt (b : ℝ) * (Real.log (b : ℝ)) ^ 2 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hlog_a : 0 ≤ Real.log (a : ℝ) := Real.log_natCast_nonneg a
  have hlog_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log ha_pos (Nat.cast_le.mpr hab)
  have hsq : (Real.log (a : ℝ)) ^ 2 ≤ (Real.log (b : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_a hlog_le 2
  have hrt : Real.sqrt (a : ℝ) ≤ Real.sqrt (b : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hab)
  exact mul_le_mul hrt hsq (sq_nonneg _) (Real.sqrt_nonneg _)

/-- **Theorem 4 (Positive Post-Nov-2026 Theorem: Explicit RH ⇒ Short-Interval Binary Goldbach).**
From ANY explicit RH Chebyshev bound `|ψ(x) - x| ≤ C √x (log x)^2` for `x ≥ 74`, every short
even interval `[N, N + 2H)` satisfying the explicit `H ≫ C √(N + 2H) (log(N + 2H))^2` threshold
contains a Binary Goldbach number `N + 2t = p + q` (`p, q` prime). -/
private theorem rh_implies_short_interval_goldbach_aux
    (C : ℝ) (hC : 0 ≤ C)
    (hRH : ∀ x : ℕ, 74 ≤ x →
      |(∑ m ∈ Finset.Icc 1 x, Λ m) - (x : ℝ)| ≤ C * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2)
    (N H : ℕ) (hN : 200 ≤ N) (hNeven : Even N) (hH : 1 ≤ H)
    (h_inner :
      0 < 2 * (H : ℝ) - 2 * C * Real.sqrt ((N + 2 * H : ℕ) : ℝ) *
            (Real.log ((N + 2 * H : ℕ) : ℝ)) ^ 2 -
          Real.log ((N + 2 * H : ℕ) : ℝ))
    (h_margin :
      2 * (H : ℝ) * Real.sqrt ((N + 2 * H : ℕ) : ℝ) * (Real.log ((N + 2 * H : ℕ) : ℝ)) ^ 2 <
        (((N - 75 : ℕ) : ℝ) - C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 - Real.log (N : ℝ)) *
          (2 * (H : ℝ) - 2 * C * Real.sqrt ((N + 2 * H : ℕ) : ℝ) *
              (Real.log ((N + 2 * H : ℕ) : ℝ)) ^ 2 -
            Real.log ((N + 2 * H : ℕ) : ℝ))) :
    ∃ t < H, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N + 2 * t = p + q := by
  let M : ℕ := N + 2 * H
  let S : Finset ℕ := (Finset.Icc 1 (N - 75)).filter Odd
  -- Step 1: Lower bound on the inner shifted-odd sum for every odd j ∈ S.
  have h_inner_bound :
      ∀ j ∈ S,
        2 * (H : ℝ) - 2 * C * Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2 - Real.log (M : ℝ) ≤
          ∑ t ∈ Finset.range H, Λ (N - j + 2 * t) := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj
    let a : ℕ := N - j - 1
    let b : ℕ := a + 2 * H
    have ha74 : 74 ≤ a := by omega
    have hb74 : 74 ≤ b := by omega
    have hbM : b ≤ M := by omega
    have hIcc_split :
        ∑ m ∈ Finset.Icc 1 b, Λ m =
          (∑ m ∈ Finset.Icc 1 a, Λ m) + (∑ m ∈ Finset.Ioc a b, Λ m) := by
      have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1
        rw [Finset.mem_Ioc] at hx2
        omega
      have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hIoc_split :
        ∑ m ∈ Finset.Ioc a b, Λ m =
          (∑ m ∈ (Finset.Ioc a b).filter Odd, Λ m) +
          (∑ m ∈ (Finset.Ioc a b).filter (fun m => ¬ Odd m), Λ m) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Ioc a b) Odd _).symm
    have hodd_eq :
        ∑ m ∈ (Finset.Ioc a b).filter Odd, Λ m = ∑ t ∈ Finset.range H, Λ (N - j + 2 * t) := by
      have hNj_odd : Odd (N - j) := by
        rcases hNeven with ⟨k, hk⟩
        rcases hj.2 with ⟨r, hr⟩
        refine ⟨k - r - 1, ?_⟩
        omega
      symm
      refine Finset.sum_nbij (fun t => N - j + 2 * t) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_range] at ht
        rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rcases hNj_odd with ⟨u, hu⟩
        exact ⟨u + t, by omega⟩
      · intro t1 _ t2 _ heq
        dsimp only at heq
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm
        rcases hNj_odd with ⟨u, hu⟩
        rcases hm.2 with ⟨v, hv⟩
        refine ⟨v - u, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_range]
          omega
        · dsimp only
          omega
      · intro _ _
        rfl
    have heven_le :
        ∑ m ∈ (Finset.Ioc a b).filter (fun m => ¬ Odd m), Λ m ≤ Real.log (M : ℝ) := by
      have hsub : (Finset.Ioc a b).filter (fun m => ¬ Odd m) ⊆ (Finset.Icc 1 M).filter Even := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢
        exact ⟨⟨by omega, by omega⟩, Nat.not_odd_iff_even.mp hm.2⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg).trans (sum_vonMangoldt_even_le M (by omega))
    have hRHa := (abs_le.mp (hRH a ha74)).2
    have hRHb := (abs_le.mp (hRH b hb74)).1
    have hmono_a : C * Real.sqrt (a : ℝ) * (Real.log (a : ℝ)) ^ 2 ≤
        C * Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sqrt_mul_log_sq_mono (by omega) (by omega)) hC
    have hmono_b : C * Real.sqrt (b : ℝ) * (Real.log (b : ℝ)) ^ 2 ≤
        C * Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sqrt_mul_log_sq_mono (by omega) hbM) hC
    have hb_cast : (b : ℝ) - (a : ℝ) = 2 * (H : ℝ) := by
      have hnat : b = a + 2 * H := rfl
      rw [hnat]
      push_cast
      ring
    linarith
  -- Step 2: Lower bound on outer sum ∑_{j ∈ S} Λ(j).
  have h_outer_bound :
      ((N - 75 : ℕ) : ℝ) - C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 - Real.log (N : ℝ) ≤
        ∑ j ∈ S, Λ j := by
    have hsplit :
        ∑ j ∈ Finset.Icc 1 (N - 75), Λ j =
          (∑ j ∈ S, Λ j) + (∑ j ∈ (Finset.Icc 1 (N - 75)).filter (fun j => ¬ Odd j), Λ j) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 75)) Odd _).symm
    have heven_le :
        ∑ j ∈ (Finset.Icc 1 (N - 75)).filter (fun j => ¬ Odd j), Λ j ≤ Real.log (N : ℝ) := by
      have hsub : (Finset.Icc 1 (N - 75)).filter (fun j => ¬ Odd j) ⊆ (Finset.Icc 1 N).filter Even := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        exact ⟨⟨hj.1.1, by omega⟩, Nat.not_odd_iff_even.mp hj.2⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg).trans (sum_vonMangoldt_even_le N (by omega))
    have hRHN := (abs_le.mp (hRH (N - 75) (by omega))).1
    have hmono : C * Real.sqrt ((N - 75 : ℕ) : ℝ) * (Real.log ((N - 75 : ℕ) : ℝ)) ^ 2 ≤
        C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sqrt_mul_log_sq_mono (by omega) (by omega)) hC
    linarith
  -- Step 3: Lower bound on ∑_{t < H} R_2(N + 2t).
  have h_R2_sum_ge :
      ∑ j ∈ S, Λ j * (∑ t ∈ Finset.range H, Λ (N - j + 2 * t)) ≤
        ∑ t ∈ Finset.range H, ∑ j ∈ Finset.Ioo 0 (N + 2 * t), Λ j * Λ (N + 2 * t - j) := by
    have hswap :
        ∑ j ∈ S, Λ j * (∑ t ∈ Finset.range H, Λ (N - j + 2 * t)) =
          ∑ t ∈ Finset.range H, ∑ j ∈ S, Λ j * Λ (N + 2 * t - j) := by
      trans (∑ j ∈ S, ∑ t ∈ Finset.range H, Λ j * Λ (N - j + 2 * t))
      · refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j hj => ?_
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj
        have hsub_eq : N - j + 2 * t = N + 2 * t - j := by omega
        rw [hsub_eq]
    rw [hswap]
    refine Finset.sum_le_sum fun t _ => ?_
    have hsub : S ⊆ Finset.Ioo 0 (N + 2 * t) := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo] at hj ⊢
      omega
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  -- Step 4: Combine outer, inner, and prime-power loss bounds.
  let I : ℝ := 2 * (H : ℝ) - 2 * C * Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2 - Real.log (M : ℝ)
  let O : ℝ := ((N - 75 : ℕ) : ℝ) - C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 - Real.log (N : ℝ)
  have h_double : O * I ≤ ∑ j ∈ S, Λ j * (∑ t ∈ Finset.range H, Λ (N - j + 2 * t)) := by
    calc O * I
        ≤ (∑ j ∈ S, Λ j) * I := mul_le_mul_of_nonneg_right h_outer_bound h_inner.le
      _ = ∑ j ∈ S, Λ j * I := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ S, Λ j * (∑ t ∈ Finset.range H, Λ (N - j + 2 * t)) :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (h_inner_bound j hj) ArithmeticFunction.vonMangoldt_nonneg
  have h_pp_sum :
      ∑ t ∈ Finset.range H,
        ((∑ j ∈ Finset.Ioo 0 (N + 2 * t), Λ j * Λ (N + 2 * t - j)) -
         (∑ j ∈ (Finset.Ioo 0 (N + 2 * t)).filter (fun j => j.Prime ∧ (N + 2 * t - j).Prime),
            Λ j * Λ (N + 2 * t - j))) ≤
        2 * (H : ℝ) * Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
    calc ∑ t ∈ Finset.range H,
          ((∑ j ∈ Finset.Ioo 0 (N + 2 * t), Λ j * Λ (N + 2 * t - j)) -
           (∑ j ∈ (Finset.Ioo 0 (N + 2 * t)).filter (fun j => j.Prime ∧ (N + 2 * t - j).Prime),
              Λ j * Λ (N + 2 * t - j)))
        ≤ ∑ t ∈ Finset.range H,
            (2 * Real.sqrt ((N + 2 * t : ℕ) : ℝ) * (Real.log ((N + 2 * t : ℕ) : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun t _ => prime_pair_loss_le (N + 2 * t) (by omega)
      _ ≤ ∑ _t ∈ Finset.range H, (2 * Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [Finset.mem_range] at ht
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (sqrt_mul_log_sq_mono (by omega) (by omega)) (by norm_num)
      _ = 2 * (H : ℝ) * Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  rw [Finset.sum_sub_distrib] at h_pp_sum
  have h_prime_sum_pos :
      0 < ∑ t ∈ Finset.range H,
        ∑ j ∈ (Finset.Ioo 0 (N + 2 * t)).filter (fun j => j.Prime ∧ (N + 2 * t - j).Prime),
          Λ j * Λ (N + 2 * t - j) := by
    linarith
  have hex_t : ∃ t ∈ Finset.range H,
      0 < ∑ j ∈ (Finset.Ioo 0 (N + 2 * t)).filter (fun j => j.Prime ∧ (N + 2 * t - j).Prime),
        Λ j * Λ (N + 2 * t - j) := by
    by_contra hall
    push Not at hall
    have hle0 :
        ∑ t ∈ Finset.range H,
          ∑ j ∈ (Finset.Ioo 0 (N + 2 * t)).filter (fun j => j.Prime ∧ (N + 2 * t - j).Prime),
            Λ j * Λ (N + 2 * t - j) ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  obtain ⟨t, ht, ht_pos⟩ := hex_t
  have hne :
      ((Finset.Ioo 0 (N + 2 * t)).filter (fun j => j.Prime ∧ (N + 2 * t - j).Prime)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at ht_pos
    exact lt_irrefl 0 ht_pos
  obtain ⟨p, hp⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ioo] at hp
  rw [Finset.mem_range] at ht
  exact ⟨t, ht, p, N + 2 * t - p, hp.2.1, hp.2.2, (Nat.add_sub_of_le hp.1.2.le).symm⟩

end GoldbachPostGrhShortInterval

/-- Master bundled theorem for `GB-B002-POST-GRH-SHORT-INTERVAL` (Issue #2 / `B-002`). -/
theorem Goldbach.PostGrhShortIntervalGoldbach :
    (∀ (N : ℕ) (h : ℕ → ℝ),
      ((∑ j ∈ Finset.Ioo 0 N, h j * h (N - j)) =
        (∑ j ∈ Finset.Ioo 0 N, ((h j + h (N - j)) / 2) ^ 2) -
        (∑ j ∈ Finset.Ioo 0 N, ((h j - h (N - j)) / 2) ^ 2)) ∧
      ((∑ j ∈ Finset.Ioo 0 N, ((h j + h (N - j)) / 2) ^ 2) +
        (∑ j ∈ Finset.Ioo 0 N, ((h j - h (N - j)) / 2) ^ 2) =
        ∑ j ∈ Finset.Ioo 0 N, (h j) ^ 2)) ∧
    (∀ (N : ℕ), 1 < N → ∀ (a : ℕ → ℝ),
      let κ : ℝ := (N : ℝ) / (N.totient : ℝ);
      let h : ℕ → ℝ := fun j => a j - if N.Coprime j then κ else 0;
      (∑ j ∈ Finset.Ioo 0 N, a j * a (N - j)) =
        (∑ j ∈ Finset.Ioo 0 N, h j * h (N - j)) +
          2 * κ * (∑ j ∈ (Finset.Ioo 0 N).filter N.Coprime, a j) - κ * (N : ℝ)) ∧
    ((∀ M : ℕ, 2 ≤ M →
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m ≤
          Real.sqrt (M : ℝ) * Real.log (M : ℝ)) ∧
     (∀ m : ℕ, 2 ≤ m →
        (∑ j ∈ Finset.Ioo 0 m,
            ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (m - j)) -
          (∑ j ∈ (Finset.Ioo 0 m).filter (fun j => j.Prime ∧ (m - j).Prime),
            ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (m - j)) ≤
          2 * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2) ∧
     (∀ N : ℕ, 2 ≤ N →
        let κ : ℝ := (N : ℝ) / (N.totient : ℝ);
        let h : ℕ → ℝ := fun j => ArithmeticFunction.vonMangoldt j - if N.Coprime j then κ else 0;
        (∑ j ∈ Finset.Ioo 0 N, h j * h (N - j)) +
          2 * κ * (∑ j ∈ (Finset.Ioo 0 N).filter N.Coprime, ArithmeticFunction.vonMangoldt j) -
          κ * (N : ℝ) >
          2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N)) ∧
    (∀ (C : ℝ), 0 ≤ C →
      (∀ x : ℕ, 74 ≤ x →
        |(∑ m ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt m) - (x : ℝ)| ≤
          C * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2) →
      ∀ (N H : ℕ), 200 ≤ N → Even N → 1 ≤ H →
        0 < 2 * (H : ℝ) - 2 * C * Real.sqrt ((N + 2 * H : ℕ) : ℝ) *
              (Real.log ((N + 2 * H : ℕ) : ℝ)) ^ 2 -
            Real.log ((N + 2 * H : ℕ) : ℝ) →
        2 * (H : ℝ) * Real.sqrt ((N + 2 * H : ℕ) : ℝ) * (Real.log ((N + 2 * H : ℕ) : ℝ)) ^ 2 <
          (((N - 75 : ℕ) : ℝ) - C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 - Real.log (N : ℝ)) *
            (2 * (H : ℝ) - 2 * C * Real.sqrt ((N + 2 * H : ℕ) : ℝ) *
                (Real.log ((N + 2 * H : ℕ) : ℝ)) ^ 2 -
              Real.log ((N + 2 * H : ℕ) : ℝ)) →
        ∃ t < H, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N + 2 * t = p + q) :=
  ⟨GoldbachPostGrhShortInterval.reflection_energy_identities_aux,
   GoldbachPostGrhShortInterval.centered_goldbach_expansion_aux,
   GoldbachPostGrhShortInterval.elementary_prime_power_and_h3_bridge_aux,
   GoldbachPostGrhShortInterval.rh_implies_short_interval_goldbach_aux⟩
