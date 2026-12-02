# Checkpoint — B-002 (ERH route research analysis)

- Date: 2026-11-26 (session date from harness; repo protocol date)
- Holder: subagent (research analysis only; no lease taken via `desk.py`)
- Mode: READ-ONLY on git; writes restricted to
  `audit/ERH_ROUTE_ANALYSIS.md`, `agents/CHECKPOINT_B-002.md`, scratch
  `/tmp/opencode/goldbach_erh/`.

## Status
COMPLETE — analysis written; no proof claimed, no map status changed.
B-002 remains `open`.

## Read so far
1. `AGENTS.md` (full, 111 lines) — binding protocol; §0 checked-only rule, §4 subagent discipline, §8 "open including under ERH".
2. `ARCHITECTURE.md` (full, 60 lines).
3. `audit/REPO_AUDIT.md` (full, 368 lines) — 35 claims; axiom audit (17 axioms); 25-blocker catalogue; exact hypotheses table (§5).
4. `map/blockers.json` (read-only) — B-002 is `open`, difficulty `hard`, program `analytic`; related B-010/B-011/B-005.
5. `goldbach-grh-lean/proof/strong_goldbach_erh_attack.md` (full, 204 lines) — eqs (1)–(9), automorphic parity theorem, LWW support computation, Chen reduction.
6. `goldbach-grh-lean/proof/strong_goldbach_research.md` (full, 214 lines) — H1/H2/H3, 1/4 mean-square gap, zero-pair kernel (4), T^{3/2}log²T, parity/reflection countermodels.
7. `goldbach-grh-lean/proof/weak_goldbach_proof.md` lines 1–12 — exact GRH wording: "every nontrivial zero of every primitive Dirichlet L-function, including the Riemann zeta function".
8. Mathlib cache `/home/eequaled/lean-lake-cache/packages/mathlib/Mathlib/`:
   - `NumberTheory/LSeries/RiemannZeta.lean:185` defines `RiemannHypothesis : Prop` (zeta only).
   - `NumberTheory/LSeries/Dirichlet.lean` header: Dirichlet L-series API, nonvanishing for `re s > 1` only; NO RH/GRH definition.
   - `NumberTheory/ArithmeticFunction/Liouville.lean:27-31` defines `liouville`, `liouville_apply`.
   - `NumberTheory/ArithmeticFunction/Misc.lean:258-267` defines `cardFactors`/notation `Ω n = n.primeFactorsList.length`.
   - Grep across all cached packages: only zeta `RiemannHypothesis` in Mathlib; no `ERH`/Dirichlet-GRH def.
9. AINTLIB sibling (not Mathlib): `DedekindResidue/DedekindResidue/CompletedZeta/GRH.lean:40-42` defines `GeneralizedRiemannHypothesis (K)` for Dedekind zeta as nonvanishing on `Re>1/2` away from pole — precedent for threading GRH as a hypothesis, not an axiom.

## Key preliminary findings (all to be labelled in final doc)
- The repo's "Dirichlet GRH" IS ERH on the Dirichlet family; assuming ERH explicitly adds no new exponent to the repo's circle-method error terms. Genuinely stronger hypotheses would be Artin/Dedekind GRH or Grand RH (automorphic).
- 1/4 gap: mean-square `≤1600N^{5/2}L³` → single-coefficient allowance `40N^{5/4}L^{3/2}`; positivity needs `~N`; gap exactly 1/4.
- Zero-pair block: `T^{3/2}log²T` from `asymp T^{-1/2}` gamma quotient × `(T log T)²` pairs; at `T≈N` needs `N^{1/2}log²N` saving.
- Docs do NOT claim ERH closes pointwise Goldbach; parity/reflection obstructions survive as failures of specified deductions, not logical independence.

## Files written (measured with `wc -c -l -w`)
- `audit/ERH_ROUTE_ANALYSIS.md` — 24,125 bytes, 422 lines, 3,444 words.
- `agents/CHECKPOINT_B-002.md` — 3,887 bytes, 47 lines (this file, final).

## Closing notes
- Analysis contains: labelled [Q]/[P]/[I]/[SRC]/[U] claims; ERH definition and
  Mathlib search result (only zeta `RiemannHypothesis`); exact exponent ledger;
  one proposed micro-blocker B-017 (Liouville prime-detector identity, easy–
  medium, NOT proved); honest verdict (open under ERH; obstruction survives as
  failure of specified deductions, not independence).
- No Lean build, no checker run, no git operation by this subagent; no file
  under `map/`, `lean/`, `desk/`, `checker/`, `news/` or the cloned repo touched.
- No success claim about Goldbach; no status flip.

## Wave 2 — Astra (astra-b002)

- [P] 2026-11-27 16:20 UTC. Read the required sources, confirmed issue #2 and the local blocker open, obtained lease `788f7e551cc34a7abc7ecf2a94d25ec0`, and posted the start comment. Research target is Theorem 3, a direct finite scan and an assessment of signed estimates.
- [P] Endpoint interval and all 24,999 finite rows computed. Independent full sums reproduced selected rows. The minimum is at 4294. The averaged-center analysis now includes a cyclic example with a prescribed hole and large correlations at every other even center simultaneously.
- [P] Completed the [Wave 2 audit](../audit/B002_ASTRA_CENTERING_ATTACK.md), including rational certificate and direct scan source. Both finite algebra declarations passed Lean 4.16.0 with exactly the three allowed dependencies. [U] They remain proposed for the pinned 4.36.0 project.
- [P] Derived a negative main term for the sum of the centered differences and leading energy asymptotics on the two sparse families. [U] The signed lower bound for a specified target is open under ERH. Logged the precise failure to transfer across centers.
- [P] Released lease `788f7e551cc34a7abc7ecf2a94d25ec0` with reason `missing_lemma`. Confirmed the desk lists B-002 as open, no lease for this holder, and issue #2 open with both progress comments. [Closing comment](https://github.com/nisbenz/goldbach-grh-lean/issues/2#issuecomment-7223333483)


## Wave 3–5 (Post-Nov-2026 Attack Campaign) — `gemini-b002-postgrh` (2026-12-02)

- Audited `lsernau/grh-lean` (`GUIDE.md`, `INDEX.md`, `MainInequality.lean`, `OneSidedBound.lean`, `Heights.lean`, `TwistedLattice.lean`, `PrimeSums.lean`, `Count.lean`) directly against Binary Goldbach.
- Completed 3 strict-checked Lean `v4.36.0` modules (3/3 `ACCEPTED`, `defs=[]`, standard axioms only, 262 newly kernel-replayed constants):
  1. `Goldbach.ArakelovBostGoldbach` (`GB-B002-ARAKELOV-BOST-GOLDBACH`, run `e1d471ac24604e5ca226a97dcc2293ab`, 19 constants, sha256 `0fac1fa3c3dfc5ad2e97a0803d1056f202da67edf182b9ec5eab74475465b9f2`): Arakelov product-formula & Bost-slope (`IndexLe` + jet-divisibility) Goldbach criteria, reflected Gelfond–Schnirelmann partial-fraction decoupling (`N * lcm(1..N-1)` clears all `∑ c_k/(k(N-k))`), `p`-adic reflection-unit invisibility, Chebyshev budget split, and concrete `s_20 = -1/190` zero-Goldbach-prime witness.
  2. `Goldbach.PostGrhShortIntervalGoldbach` (`GB-B002-POST-GRH-SHORT-INTERVAL`, run `b8cc29583d9d402f8ae2aeb759b31707`, 71 constants, sha256 `c68065883314146f8f5394d2315fc0df41c191e3e11303a41ea2267367cbd69a`): `v4.36.0` H3 reflection-energy & centering identities, universal elementary prime-power bound `ψ(M)-θ(M) ≤ √M log M` & H3 ⇒ Binary Goldbach bridge, and **positive post-Nov-2026 theorem**: explicit RH ⇒ short-interval Binary Goldbach (`∃ t < H, N + 2t = p + q` for `H ≫ C √N log^2 N`).
  3. `Goldbach.PostGrhMinorArcL2Wall` (`GB-B002-POST-GRH-MINOR-ARC-L2-WALL`, run `9e3cd5a1ea47416c849c89495d0ca95c`, 172 constants, sha256 `59c07a7c6ffb630035a2e5ec201ca304b022a86472150ae7d6464bc9a4b9d21f`): exact Parseval, single-arc dual `L^2` cap `min(N, N^2/(qQ))`, **Universal Disjoint Major-Arc `L^2` Ceiling** (`≤ (15/16) N log N + 15 N` for EVERY `Q ≥ 1`), and minor-arc `L^2` deficit strictly exceeding any linear Goldbach main term `c · N`.
- Full audit report: `attack/audit/B002_POST_GRH_ATTACK.md`.
- Status: `B-002` remains **OPEN**; pointwise Strong Goldbach (`E(X) = 0`) is still open even post-Nov-2026 GRH.
