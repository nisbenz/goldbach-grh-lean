# Audit: `Goldbach.ZeroPairGammaKernel` (`GB-B011-ZERO-PAIR-GAMMA-KERNEL`, Issue #8 / `B-011`)

**Date:** 2026-12-02  
**Blocker:** `B-011` (GitHub Issue #8 — remains **OPEN**)  
**Holder:** `gemini-b011-zeropair`  
**Lean module:** `attack/lean/Goldbach/ZeroPairGammaKernel.lean` (Lean `v4.36.0`)  
**Statement file:** `attack/audit/B011_ZERO_PAIR_GAMMA_KERNEL.statement`  
**SHA-256:** `9cebe838aa97a2191bd97a576d9e43e7e0ea6bce9d677de2a5dde9bd80bd0c2d`  
**Strict checker verdict:** **`ACCEPTED`** (`run 3eb9e47168f745b9b8147666c7344728`, exit 0, 48 kernel-replayed constants, `defs = []`, axioms `[propext, Classical.choice, Quot.sound]`)

## What Is Kernel-Checked (Unconditionally on Real Mathlib `Complex.Gamma`)

1. **Exact Gamma reflection modulus identities (no Stirling asymptotics needed):**
   - `∀ t : ℝ, ‖Γ(1/2 + i t)‖^2 = π / cosh(π t)`
   - `∀ t : ℝ, t ≠ 0 → ‖Γ(1 + i t)‖^2 = π t / sinh(π t)`
2. **Exact same-sign two-sided `T^(-1/2)` law:** For all `γ, γ' ≥ 1`,
   $$\frac{\sqrt{\pi}}{\sqrt{\gamma + \gamma'}} \le \left\|\frac{\Gamma(1/2 + i\gamma)\,\Gamma(1/2 + i\gamma')}{\Gamma(1 + i(\gamma + \gamma'))}\right\| \le \frac{\sqrt{2\pi}}{\sqrt{\gamma + \gamma'}}.$$
3. **Exact opposite-sign exponential damping:** For all `γ, γ'' ≥ 1` with `γ ≠ γ''`,
   $$\left\|\frac{\Gamma(1/2 + i\gamma)\,\Gamma(1/2 - i\gamma'')}{\Gamma(1 + i(\gamma - \gamma''))}\right\|^2 \le \frac{2\pi}{|\gamma - \gamma''|}\, e^{-2\pi\min(\gamma, \gamma'')}.$$
4. **Exact `T^(3/2) (log T)^2` same-sign block lower bound:** For any `T ≥ 1`, `c ≥ 0`, and finite set `S ⊂ [T, 2T]` with `|S| ≥ c T log T`,
   $$\sum_{\gamma \in S}\sum_{\gamma' \in S} \left\|\frac{\Gamma(1/2 + i\gamma)\,\Gamma(1/2 + i\gamma')}{\Gamma(1 + i(\gamma + \gamma'))}\right\| \ge \frac{\sqrt{\pi}}{2}\, c^2\, T^{3/2} (\log T)^2.$$
5. **Exact twisted Gauss sum resonance failure at `q ∣ N`, `χ' = conj χ`:**
   For every `q ≥ 1`, every `N` with `q ∣ N`, and every unimodular `χ` on `(ℤ/qℤ)ˣ`,
   $$\sum_{\substack{a < q \\ \gcd(q, a) = 1}} \chi(a)\overline{\chi(a)}\, e\!\left(-\frac{a N}{q}\right) = \varphi(q),$$
   proving that square-root cancellation `√q` fails at every divisor `q ∣ N`.

**Status:** `B-011` / Issue #8 remains **OPEN**; resolving it requires a signed two-input phase-cancellation estimate retaining the common phase `N^{i(γ+γ')}`.
