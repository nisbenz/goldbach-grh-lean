# Audit: `Goldbach.MeanSquareMomentWall` (`GB-B010-MEAN-SQUARE-MOMENT-WALL`, Issue #7 / `B-010`)

**Date:** 2026-12-02  
**Blocker:** `B-010` (GitHub Issue #7 — remains **OPEN**)  
**Holder:** `gemini-b010-momentwall`  
**Lean module:** `attack/lean/Goldbach/MeanSquareMomentWall.lean` (Lean `v4.36.0`)  
**Statement file:** `attack/audit/B010_MEAN_SQUARE_MOMENT_WALL.statement`  
**SHA-256:** `8a1d97a4efe65c668714c90009517181e5f5c8283003f894db5d4176ac7ab866`  
**Strict checker verdict:** **`ACCEPTED`** (`run 30e9e1dd883c46258137f43383b02646`, exit 0, 4 kernel-replayed constants, `defs = []`, axioms `[propext, Classical.choice, Quot.sound]`)

## What Is Kernel-Checked (Unconditionally on Real Mathlib `Real.rpow` & `intervalIntegral`)

1. **General `L^p` moment-to-pointwise threshold & Markov count (`p ≥ 1`):**
   If `∑_{n ∈ I} |E n|^p ≤ C N^β` (`C > 0, N ≥ 1`), then `|E n₀| ≤ C^(1/p) N^(β/p)` for all `n₀ ∈ I`, `∑ |E n|^p < M^p ⇒ |E n₀| < M`, and `#{n ∈ I | δ N ≤ |E n|} ≤ C δ^(-p) N^(β - p)`.
2. **Constructive isolated-outlier sharpness for EVERY `p ≥ 1, β ≥ p`:**
   For every `p ≥ 1`, `C > 0`, `N ≥ 1`, `β ≥ p`, finite `I`, and prescribed `n₀ ∈ I`, there exists `E : ℕ → ℝ` with exact moment `∑_{n ∈ I} |E n|^p = C N^β` and `E n₀ = -(C^(1/p) N^(β/p)) ≤ -(C^(1/p) N)`. This simultaneously covers GRH (`p=2, β=5/2`), Li–Liu fourth-moment (`p=4, β=9/2`), Guth–Maynard, Pintz–Althöfer, and even optimal `β = p` with logarithmic factors.
3. **Unconditional Bessel-product floor (`B` = `sup ‖S - M‖`):**
   For ANY continuous `S, M : ℝ → ℂ` on `[0, 1]` with `‖S α - M α‖ ≤ B`:
   - `∫_0^1 ‖S - M‖^2 ≤ B^2`,
   - `√(∫_0^1 ‖S‖^2) - √(∫_0^1 ‖M‖^2) ≤ B`, and
   - Whenever `∫_0^1 ‖S‖^2 - ∫_0^1 ‖M‖^2 ≥ Δ ≥ 0`,
     $$\Delta \le \sqrt{2}\, B\, \sqrt{\int_0^1 (\|S(\alpha)\|^2 + \|M(\alpha)\|^2)\,d\alpha}.$$
   Combined with `Goldbach.PostGrhMinorArcL2Wall` (`Δ ≥ (1/50) N log N - 15 N` for EVERY `Q ≥ 1`), this proves unconditionally that **no** improvement to `sup ‖S - M‖` (not even beyond GRH) can ever drive the circle-method Bessel `L^2` single-coefficient allowance below linear scale `O(N)`.

**Status:** `B-010` / Issue #7 remains **OPEN**; closing it requires a genuinely signed minor-arc estimate at a fixed target `N` or a moment bound with total budget strictly `< N^p` (`β < p`).
