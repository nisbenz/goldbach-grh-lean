# CHECKPOINT — B-003 (parity obstruction to level < 1)

## Status: ANALYSIS COMPLETE — no proof, no status change claimed

- Corrected lease obtained with the new `--id` flag:
  `python3 desk/desk.py next --holder agent-b003 --id B-003`
  → lease id `4661f464d04948ccba5ce67fe42e42d0`, blocker **B-003** (confirmed returned),
  created 2026-11-26T22:37:46Z, expires 23:22:46Z. Earlier B-012 lease was released
  before any work (see prior checkpoint entry); desk was fixed by parent with `--id`.
- Renewal: not required — total working time well under 30 minutes.

## Work done

1. Read `AGENTS.md`, `ARCHITECTURE.md`, `audit/REPO_AUDIT.md` (binding context).
2. Quoted the exact construction [Q] from `goldbach-grh-lean/proof/strong_goldbach_research.md`
   lines 120–172 and `strong_goldbach_erh_attack.md` lines 97–103, 128–147, with line refs.
3. Derived the divisor-test algebra [P]: (A) sign split, (B) source expansion, (C)
   $(1+h(p))/(1+h(p)/p)=p/(p-1)$, hence main term $N/\varphi(d)$ for both signs;
   relative-error exponent (D), positive exactly for fixed $\theta<1$ with
   $\eta<(1-\theta)/(2(2-\theta))$.
4. Implemented and ran the numerical countermodel in `/tmp/opencode/b003/countermodel.py`
   at $X=10^5$, $\theta=0.6$, $\eta=0.1$; output captured in
   `/tmp/opencode/b003/countermodel_output.txt`. Real numbers: 0 primes in plus support,
   $\sum_p a^+_p=0.0$; 337 divisor tests with summed absolute error 14007 < predicted
   50119; bilinear $B^+/U^+=1.000000000000000$ and $B^-/U^-=-1$ exactly over 11449 pairs.
5. Wrote `audit/B003_PARITY_ANALYSIS.md` with tagged claims, real output, and a `Verdict` section.
6. Verdict [I]: strict domination cannot be deduced from the linear/RH/automorphic tests
   that the plus model passes, because $B^+=U^+$ identically there. This rejects a class
   of deductions only; it does not rule out an independent bilinear theorem for genuine
   $\Lambda$ coefficients, and it is not a logical independence result.

## Honest status

- No Lean, no kernel check, no proof claim, no `map/` status change. Claims tagged [Q]/[P]/[I]/[U];
  the RH-dependent (5)/(7) remain [U]/conditional per `audit/REPO_AUDIT.md` C21.
- No git operations. No writes to `map/`, `lean/`, `checker/`, `news/`, or the cloned repo.
- Lease released at end with reason `analysis_complete_no_proof`.
- Expected parent re-verification: `grep -n 'Verdict' audit/B003_PARITY_ANALYSIS.md`,
  `wc -c` both files, re-run `python3 /tmp/opencode/b003/countermodel.py`.

## Wave 2 — Astra (astra-w2-b003)

[P] 2026-11-27 16:36 UTC. Issues #3 and #9 and the local map are open. B-003 lease `b0bcd0672ae24911a0806ef0b068b4ba` acquired. The measurement will keep every k in the box and use the literal shifted Mangoldt weight. [Issue start](https://github.com/nisbenz/goldbach-grh-lean/issues/3#issuecomment-7223458874)

[P] The scratch scan reproduced all five Wave 1 genuine off-diagonals, then found positive values on all nine chosen highly composite or primorial multiples. The independently assembled local-product predictor agrees in sign on 273/288 sampled even targets. At N=30030 the uncentered genuine signed mass equals the entire raw mass. The common local factor from primes dividing N accounts for much of the observed family dependence. [P] The three requested declarations compile in the pinned v4.16.0 environment, with the allowed axiom list on each. The scratch port defines the missing arithmetic Liouville function explicitly.

[P] The full report, including durable copies of the measurement and Lean sources, is [B003_B012_ASTRA_DISPERSION_PROJECTION.md](../audit/B003_B012_ASTRA_DISPERSION_PROJECTION.md). The verified local compile exited 0 and printed exactly [propext, Classical.choice, Quot.sound] on each theorem. Source declarations matched; the banned-token scan was empty. [U] v4.36.0 strict checks are pending. The positive side of the genuine quadratic form, the genuine signed Type II cancellation and the Vaughan recombination remain open. [P] The desk released `b0bcd0672ae24911a0806ef0b068b4ba` with reason `missing_lemma`; both local blockers and GitHub issues were open on the final check. [Issue #3 findings](https://github.com/nisbenz/goldbach-grh-lean/issues/3#issuecomment-7223639224) · [Issue #9 cross-note](https://github.com/nisbenz/goldbach-grh-lean/issues/9#issuecomment-7223641312)


## Persistent 5-Wave Campaign — `gemini-b003-5waves` (2026-12-01 / 2026-12-02)

All 5 waves targeted **B-003 (Issue #3)**, passed Lean 4.36.0 `strict_check.py` with `defs=[]` and axioms strictly `[propext, Quot.sound, Classical.choice]`, and were accompanied by independent Python verifiers and audit reports. **B-003 and Strong (Binary) Goldbach remain OPEN.**

1. **Wave 1 (`GB-B003-PARITY-COUNTERMODEL-CORE`):** Formalized the exact structural core of the B-003 parity countermodel in `Goldbach.ParityCountermodelCore` (prime-freeness $a_p^+ = 0$, local Goldbach factor matching $\prod_{p\mid d} \frac{1+h(p)}{1+h(p)/p} = d/\varphi(d)$, divisor-sum parity split, exact bilinear lock $B^+ = U^+$ and $B^- = -U^-$, and cube-root-rough strict-domination prime existence). Strict run `82caae44d5b0478f943b078e455efef4` (`ACCEPTED`, 23 constants), desk submission `68b325c2d24a4246b1b1e3492544a50e`. Audit: [B003_PARITY_COUNTERMODEL_CORE.md](../audit/B003_PARITY_COUNTERMODEL_CORE.md).
2. **Wave 2 (`GB-B003-LIOUVILLE-TRIPLING-SUPPORT`):** Closed the second arm ($c=3$) of CaptainSude's $(2,3)$ commuting square on filtered odd central representatives (`Goldbach.LiouvilleTriplingSupport`): proved unconditionally no nonempty odd subset is closed under centered tripling when $3\nmid P$, proved the exact wrap-parity law $\mathrm{Odd}\,|cx-kP| \iff \mathrm{Even}\,k$, and gave the sharp phase-transition witness $\{1,5\}\bmod 13$ at $c=5$. Python orbit census up to $P \le 2000$ confirmed 0/301 hits for $c=3$, sparse single-multiplier orbits for $c\ge 5$, and 0 hits for all tested commuting odd pairs $(c_1,c_2)$. Strict run `3477faa0b4024747b2fc833dae4b35d5` (`ACCEPTED`, 14 constants), desk submission `7c8263289d374ff781975d58464f6405`. Audit: [B003_LIOUVILLE_TRIPLING_SUPPORT.md](../audit/B003_LIOUVILLE_TRIPLING_SUPPORT.md).
3. **Wave 3 (`GB-B003-SIEVE-PARITY-INDISTINGUISHABILITY`):** Audited `papers/2606.14804.pdf` ("Mapping Mathematical Hardness") directly (found no resolution of the parity barrier, elementary $\min$-subadditivity upper bound only, and algebraic sign/ratio errors on pp. 10–11) and proved `Goldbach.SieveParityIndistinguishability`: primorial pairing subadditivity with zero-pair positive-bound witness, exact Chen $P_2$-weight positivity ($\ge 1/2$) on semiprimes, and the abstract linear-sieve parity barrier ($\sum c A \le \varepsilon$ whenever a nonnegative prime-free model matches $A$ within $\varepsilon$). Strict run `ddf42c5396d84c1d90fe0f38f9d5e22d` (`ACCEPTED`, 22 constants), desk submission `4db7545f9c754b8085edf90838c37bf4`. Audit: [B003_SIEVE_PARITY_INDISTINGUISHABILITY.md](../audit/B003_SIEVE_PARITY_INDISTINGUISHABILITY.md).
4. **Wave 4 (`GB-B003-LIOUVILLE-ROOT-OF-UNITY-FILTER`):** Formalized the root-of-unity multiplicative filter proposed in `B003_LIOUVILLE_FILTERED_REFLECTION.md` (`Goldbach.LiouvilleRootOfUnityFilter`): exact complex orthogonality $F(0) = \frac{1}{K}\sum_{j<K} F(\zeta_K^j)$, exact non-aliasing threshold $2^K > N^2 \implies \Omega(a)+\Omega(b) < K$, exact low-frequency concentration bound showing $\operatorname{Re} F(\zeta_K)/F(1) \to 1$ under Erdős–Kac (ruling out any absolute-value/triangle-inequality bound on the filter — confirmed numerically up to $N=200{,}000$ where $|F(\zeta_K)|/F(1) = 0.8534$ and $\sum_{j\ne 0}|F(\zeta_K^j)|/(KF(0)) = 3.59$), and saturation of the $rst+r$ composite threshold even for squarefree summands. Strict run `af0e979052764a508f5b810912e96656` (`ACCEPTED`, 30 constants), desk submission `64e5b2cb5ac44a9796872409fb3fc451`. Audit: [B003_LIOUVILLE_ROOT_OF_UNITY_FILTER.md](../audit/B003_LIOUVILLE_ROOT_OF_UNITY_FILTER.md).
5. **Wave 5 (`GB-B003-BILINEAR-PARITY-SEPARATION`):** Strict-checked on v4.36.0 the weighted cube-root-rough prime-mass identity $2P = S - B$, exact dispersion decomposition $O \ge -D$ and Cauchy–Schwarz bounds $T_b^2 \le \|b\|_2^2(D+O)$ / $V^2 \le |J|(D+O)$, exact left-prime-erasure invisibility on all $d, k > 1$ boxes, and the Vaughan-recombination bridge (`Goldbach.BilinearParitySeparation`). Numerically showed asymmetric boxes $(N^{0.20}, N^{0.35}] \times (N^{0.45}, N^{0.65}]$ restore genuine $B/U < 1$ across primorials (`30030`, `60060`, `510510`, `1021020`) where the balanced box collapsed to $B/U = 1$. Strict run `aef74b26c7b848aa9ad7313896b5b796` (`ACCEPTED`, 12 constants). Audit: [B003_BILINEAR_PARITY_SEPARATION.md](../audit/B003_BILINEAR_PARITY_SEPARATION.md).
