# GOLDBACH ATTACK — failure log

Started 2026-11-26 on pivot from chess/P-vNP. Inherit the standing rules from the previous track:
log every failure with root cause + derived rule; never claim unverified results; parent re-verifies
subagent output; no PRs/pushes; conditional results keep their hypothesis.

(no failures yet)

### 2026-11-26 — audit finding: "sorry-free" ≠ "axiom-free"
- `grep -rniE` found 17 `axiom` declarations in the cloned Lean sources (5 in Analytic.lean,
  10 in BinaryExceptional.lean, 2 in Main.lean) but only comment-level `sorry` hits. The README
  says "sorry-free", which is true but misleading: the theorems are derived from axioms, so they
  are conditional, not checked. Rule: always grep `axiom` AND capture `#print axioms`; never
  promote a theorem to `checked` on a green build alone. Numeric verifier PASS validates
  constants, not assumptions.

### 2026-11-26 — Mathlib cache host stalled (audit)
- `lake exe cache get` on Lean v4.16.0 timed out twice (300 s, 90 s), exit 124; mathlib cache host
  unresolvable, so `lake build` of the cloned repo could not run. Rule: when a pin's cache is
  unreachable, do NOT report Lean claims as verified; our own clean project uses v4.36.0 with the
  pinned Mathlib rev already cached locally. Keep the unverified label until a build passes.

### 2026-11-27 — desk --hard mis-targets; finite build killed by restarts
- `desk.py next --hard` ranked "research" above "hard", so agents targeting B-003/B-010/B-011 got
  B-012/B-004. Rule: when delegating a specific blocker, add `--id <id>` (now implemented and
  tested) rather than relying on `--hard`. Agents correctly released wrong leases.
- `Finite50000.lean` (2.58 MB, 25k witnesses) generated twice but its `lake build` was killed by
  two server restarts; no `.olean` produced. Discarded — never keep an unverified artifact that
  could be mistaken for a checked result. Keep the checked up-to-10000 certificate instead.

### 2026-11-27 — B-012, transferring factorization cancellation to prime mass

- [P] On the balanced factorization range d,k>1, all products counted by (U−B)/2 have at least three prime factors. On the cube-root-rough subset every product in this range has exactly two factors, so B=U for genuine weights as well. A small signed ratio on the unrestricted box does not imply rough prime mass.
- [I] Check the overlap of the negative-sign support with the detector before transferring a bilinear inequality. [U] A pointwise signed estimate for genuine shifted Mangoldt coefficients and a rough supply exceeding reflected higher-power contamination are still missing. [B-012 audit](audit/B012_BILINEAR_PARITY_ATTACK.md)

### 2026-11-27 — B-013, limits of the fiber prime-count test

[I] A positive surplus of prime counts across opposite quotient fibers forces a pair. The surplus was −1, −2 and −6 at N = 338, 578 and 1058 despite positive prime-only correlations. At N = 2p², sieving each fiber by 3, 5 and 7 shows that the surplus is negative for every p > 1190. The failure comes from comparing sparse prime supports with the entire fiber size. Use the surplus as a one-sided witness only. A general argument still needs a target-specific overlap estimate. [B-013 audit, §4](audit/B013_REFLECTION_HOLE_ATTACK.md)

[I] The B-013 handoff's release command used an unsupported `--reason` flag. The local CLI takes `release LEASE_ID REASON`; retrying with the positional reason returned `released`. Check `release --help` when using the handoff syntax in this checkout.

### 2026-11-27 — B-002, averaging over reflection centers

- [P] A cyclic weight can have zero convolution at a prescribed even center and convolution within a constant times √(M log M) of 2M at every other even center. Smoothing across target values therefore loses information needed for the specified target. The Hardy–Littlewood prediction and the direct scan also give predominantly negative centered differences.
- [I] For a transfer from averaged prime correlations, identify an independent one-sided bound for the average minus the value at the specified target. [U] ERH progression bounds and the available mean square leave that estimate open for the genuine von Mangoldt weights. [B-002 centering audit](audit/B002_ASTRA_CENTERING_ATTACK.md)

### 2026-11-27 — B-004 / B-014, fixed-target conductor estimate

- [P] At product cutoff `Y=q^2`, the optimized absolute tail and primitive-congruence count both allow `q^(1-2η+ε)`. Projecting the induced actual moment first eliminates the cutoff tail at `Y=N²/4` but leaves the single convolution `m+n=N`. A fixed narrow PSD profile has zero unit mass and positive model at 8, 16, 32 and 64.
- [I] Count a new gain only after bounding the signed subtracted residual on that target, or exhibiting a margin against the proper-power and detector remainders. For numerical comparisons, record the weight and its normalization. The original fixed-weight relation (16) has a conditional asymptotic remainder while the isolated variable-weight identity at twice a prime square deletes exactly one log-square. See [B-004 audit](/home/nisbenz/.t3/projects/weak-goldbach/attack/audit/B004_B014_GWX_RATIOS_ATTACK.md).

### 2026-11-27 — B-015 / B-005, finite narrowing exhausts its supply

[P] The sharper Selberg coefficient 8 still gives a logarithmically divergent loss toward exponent 1. The prime-free plus model even realizes a normalized loss of at least log((a−1)/(b−1)) for fixed 1<b<a<2 before the extra rough cutoff. Capping the marked-divisor charge at one on the sharper cube-root-of-m range removes all slack but leaves the exact genuine rough prime count to estimate. [I] A successful switch needs an independent target-uniform signed estimate that excludes the model. [U] The analytic blockers remain open. [Full audit](audit/B015_B005_SIEVE_NARROWING_ATTACK.md)

### 2026-11-27 — B-010 / B-011, limitations of moment and full-line estimates

[P] A modulated interval realizes order √N coefficients of size comparable to N under the companion energy and supremum bounds. The resulting moment power p+1/2 is sharp for those inputs and still permits a negative coefficient at the chosen target. A full-line zero block admits a beta-integral bound of order T times two local zero-density factors, whereas the H1 finite arc damps a block exponentially in T. [I] Keep the actual integration interval and the target sign throughout any transfer to H1/H2. For scratch Lean modules record the local axiom audit and the vendored checker's project-path verdict separately. For Dirichlet Hardy-Z scans check primitivity before evaluation because FLINT aborts on imprimitive input. [Wave 2 audit](audit/B010_B011_ASTRA_ZEROPAIR_MOMENTS.md)

### 2026-11-27 — B-003 / B-012, sign of the genuine off-diagonal

[P] All five Wave 1 reference boxes had negative off-diagonals. The nine Wave 2 highly composite or primorial multiples all have positive values. At N=30030 all positive genuine raw mass has positive Liouville sign. The common unit restriction at primes dividing N and the signed row center explain much of the family dependence. [I] Test the positive side across factorizations of N and verify the actual Vaughan coefficient before transferring a projection estimate. [U] The pointwise genuine upper bound and the full Type I/II recombination remain open. [Wave 2 audit](audit/B003_B012_ASTRA_DISPERSION_PROJECTION.md)

### 2026-11-27 — B-007, false ladder PASS and limits of bounded replay

- [P] With explicit M=6 and L=99 the C++ first-rung search wrapped through zero and reported 18,446,744,073,709,551,557 as a prime ≤2. [I] Validate the lower domain before the search and recheck both endpoints independently before accepting a ladder.
- [P] One high-window HIP process exited on signal 11. Its cause remains unknown. A synchronized retry and three synchronized repeats passed with the CPU checksum. [I] Discard interrupted tiles and retain failed runs in the verification record.
- [P] The 2,000-witness-bound legacy comparison exceeded 16 seconds. The packed Lean 4.16 proof through 10,000 passed an exact-type kernel replay, but the vendored gate rejected its scratch module path before checking mathematics. [I] Keep local replay and project acceptance distinct. [U] A complete independent binary run through 4 × 10¹⁸ is still missing. [B-007 audit](audit/B007_COMPUTATIONAL_VERIFICATION_AUDIT.md)

### 2026-11-27 — B-011 / B-010, differentiated errors and unsigned energy

[P] The full-line zero-pair beta kernel differentiates both prime-counting error primitives, removing both reciprocal-zero weights. A bound for the primitive therefore gives no summable derivative tail by direct substitution. The companion model also has a genuine global error norm at least (1/√2 − 1/2 − o(1))√(N log N), excluding the proposed global norm repair. [I] Localize the differentiated explicit formula before applying a mean-value estimate. For H1/H2 keep the finite Farey windows and the target sign. [U] Removing heights above log⁴ N costs o(N), but the signed low-height residual remains open. [Wave 3 derivations](audit/B011_W3_PERSISTENT_BETA_PUSH.md)

### 2026-11-27 — B-004 / B-015 / B-005, Wave 3 threshold tests

[P] Smooth subtraction on a fixed balanced box eliminates the finer prime-square grid to square-root precision under Dirichlet GRH. The surviving grid retains the single-target Goldbach discrepancy. Lowering the rough cutoff raises the capped signed mass by the actual increase in rough mass to within twice the upper cutoff times log N. [I] Track this moving signed cost and the surviving fixed shift when testing a proposed margin. The switched upper sieve narrows the semiprime band, but its loss still diverges at the prime endpoint. [Wave 3 report](audit/B004_B015_W3_PERSISTENT_THRESHOLD_PUSH.md)

## B-005 / B-012 / B-015 · Wave 4 · 2026-11-27

[P] At common level one the switched lower-minus-upper margin is exactly minus twice the three-prime simplex integral. Its maximum is zero. A fixed exponent above one contradicts the progression main term on prime moduli larger than the target. [U] A genuine, target-uniform signed comparison on smaller factors from exponent 0.4383 to 1/2, or a one-sided semiprime-band saving with near-full distribution, is still missing. [I] Specify the comparison sequence, coefficient class and endpoints before transferring a Type II range to primes. [Derivation and obstruction](audit/B005_B012_W4_DECISIVE_PARITY_PHASE_DIAGRAM.md)

### 2026-11-27 — B-011 / B-002, mixed term and signed low-zero pairs

[P] On square-root Farey cells the primitive mixed Gauss product leaves one character sum with a cost of order √N per denominator even on a common central interval. Arbitrary overlap choices can also change the pole square by order N. [I] Specify the cells before using a signed center sum. Increasing the order to N^(2/3) makes the entire mixed term negligible. [U] On that dissection the missing estimate is a one-sided bound for distinct low-zero character pairs of large product conductor at each specified target. Their underlying field has squared energy ≫ N log N. [Wave 4 report](audit/B011_B002_W4_DECISIVE_LOWZERO_PUSH.md)

## 2026-11-27 — Wave 5 Phase 1 Three-Strike Breakthrough Gate (B-012, B-004/B-014, B-011)
- **B-012 / B-005 (Strike 1A):** Audited Lichtman (`arXiv:2611.28392v1`, 20 Nov 2026) and Pascadi (`arXiv:2611.34917v1`, 25 Nov 2026) from arXiv LaTeX. *Exact obstacles:* (1) Lichtman's exact prime-interval partition requires prime divisors in $\ge 3k \ge 3$ intervals, so every semiprime has $T(qr)=0$ identically, and Goldbach reflection turns determinant $a-b$ into $N(b-a)$ outside the kernel cutoff; (2) under prime EH, the optimized Selberg square for the central semiprime band has infimum coefficient exactly $2$, while direct Cauchy–Schwarz needs a normalized off-diagonal $< 4$ not given by Pascadi's cited theorems.
- **B-004 / B-014 (Strike 1B):** Audited Lee (`arXiv:2610.32672v2`), GWX (`arXiv:2611.18825v1`), and Pascadi (`arXiv:2611.34917v1`) from arXiv LaTeX. *Exact obstacles:* (1) Lee's opposing time weights depend on $m/n$ ratios and do not transfer to Goldbach reflection $N-p$ (Mellin shift $\asymp N \gg U^{1/4}$); (2) at fixed displacement $\eta = 1/16$, GWX requires $\vartheta < 1 - 2\eta = 7/8$ strictly while ERH hits $7/8 + \varepsilon$ ($29/32 + \varepsilon$ across Lee's $[3/64, 5/64]$ box); (3) Pascadi's $207/389$ is height-aspect with $O(1/\log T)$ numerator shifts and falls outside the conductor block.
- **B-011 / B-002 (Strike 1C):** *Exact obstacle:* Reversing the explicit formula and summing over $q$ first at $Q = \lfloor N^{2/3}\rfloor$ under ERH keeps the ordered von Mangoldt Goldbach coefficient at the zero frequency, forcing the nonzero frequencies to sum to $-N\mathfrak{S}(N)/e + O(N/\sqrt{\log N})$ — making an $o(N)$ nonzero-frequency bound mathematically impossible. Complete critical-line root isolation at $N=128,160,192$ confirms within-modulus cancellation beats across-modulus cancellation, leaving pointwise signed control open.
- **Derived rule:** All four modern attack families (ERH ultra-low zeros + cross-$q$ summation, GWX/Lee fixed-shift ratios + Pascadi, Ford–Maynard/Selberg central semiprime dispersion, and LWW/Lichtman Möbius cancellation) now have exact, verified structural barrier proofs. Stop spending research tokens on these blocked routes; proceed to Phase 2 Branch C (checked-ground Lean hardening & final closure report) unless a genuinely new mathematical idea appears.

## 2026-11-27 — Wave 6 New-Frontiers Strikes (B-005 Function-Field Transfer, B-012 GL_2 Determinant)
- **B-005 (Strike 2A):** Dissected GWX's unconditional function-field Goldbach proof (`m4.tex:2778-3265`) and Reciprocal Ratios/Chowla (`m4.tex:3475-3577`). *Positive structural insight:* The exact cutoff identity transfers to $\mathbb{Z}$, already gives the full $N\mathfrak{S}(N)+o(N)$ main term at unconditional BV cutoff, and its long-divisor tail $T_D$ escapes LWW/Lichtman's semiprime zero-support wall ($\ge 1/2 - o(1)$ squarefree quotients hit every separated prime band). *Exact obstacle:* Bounding $T_D$ rowwise costs $O(L^2)$ (requiring uniform reflected saving $L^{-2}$, vs Lichtman's fixed-shift $L^{-1/2+\varepsilon}$), while a second divisor switch gives two primitive affine forms $d=u+qt, z=v-kt$ of determinant $+N$ where no $\mathbb{Z}$-analogue of $\ell$-adic discriminant cohomology is known (even under ERH or GWX's fixed-$h$ Chowla appendix).
- **B-012 (Strike 2B):** Attacked the Wave 5 Cauchy–Schwarz off-diagonal ($o_N < 4$) via $\mathrm{GL}_2$ spectral theory on $q_2 p_1 - q_1 p_2 = N(q_2 - q_1)$. *Exact obstacles:* (1) $s_N^2 - o(1) \le o_N \le 2s_N + o(1)$ under prime EH makes $o_N < 4 \iff s_N < 2$ strictly, with cofactor sieve squares hitting exact infimum $4$; (2) $h\overline{q_1} \equiv -N \pmod{q_2}$ kills the inverse $q_1$ Kloosterman phase after Poisson summation, collapsing the $\mathrm{GL}_2$ spectral twist back to three correlated prime weights across unconditional, Selberg ($\theta_2 = 0$), and $\mathrm{GL}_2$ Grand RH.

## W39. Clipping the cofactor progression can leave one term

The Wave 35 lower bound counts residue-class points in the first divisor interval. The other two divisor intervals can remove all but one of those points, even with lattice modulus one. For a prime p > 3, an even positive k of order p^(1/3), n = 5kp, and cofactors (2k,3k,k,k), use (p-1,2p-2] for the first divisor and (2p-1,4p-2] for both others. The only triple is (p,3p,2p). A direct Python enumeration at p = 17, 101, 1009 and 10007 gave one term in every case, with Möbius product 1 and parity products 4 and 0. Both exponents tend to 3/4. This rules out a uniform polynomial lower bound for every fully restricted row. Bound the mass of short rows before applying any long-progression estimate.

## W41. The constant term of a low-degree pointwise majorant

A nonnegative trigonometric majorant for [0,δ) has value at least one at zero. On the q equally spaced grid points, every nonconstant mode of degree below q has average zero. Thus the majorant's mean is at least 1/q and its constant-term excess over δ is at least 1/q−δ. In the coprime dyadic W38 box this obstructs paying the smoothing cost in absolute values at q much smaller than D₁D₂/n. It gives no lower bound for the signed Möbius discrepancy. At n=4096, D₁=D₂=250, q=8 the absolute Möbius mass is 18162, giving excess at least 539992584/500000, whereas the signed unlogged discrepancy was about −23.34. Retain the high frequencies or exploit the signs of the approximation error.

## W42. Dilation concentrates the reduced shifts at n=2p

For n=2p with p an odd prime and the cofactors below p, write ad/(bc)=t/u in lowest terms. Every off-diagonal lift satisfies t z−u y = (a−c)n/gcd(ad,bc), a nonzero multiple of p. The quadratic character modulo p has absolute complete-period mean correlation 1/p at every nonzero residue shift, yet at these selected shifts it has correlation (p−1)/p. Its product on each nonzero cofactor row equals the fixed sign χ(tu). At n=4006 all 14170 eligible terms saturated the sum of absolute correlations over reduced slopes; the genuine Möbius signed total was −224. An unrestricted additive-shift average alone cannot control the selected fibers. A successful transfer must exploit more about the coefficients, the distribution between slopes, or the sampled residues.

## W39 strict checker integration

The original wrapper rejected Goldbach modules before Lean ran because its library names and definitions root belonged to the upstream project. The first adapted executable reached Mathlib initialization, then reported a missing native implementation of IO.getRandomBytes in run a0364d0bdaa441b98e29c6374e737018. Lake must link interpreter support into an executable that initializes the imported environment and elaborates the recorded statement. The adapter now enables that build option. A checker fault supplies no verdict on the submitted theorem.

## W44. Taking absolute values after exact CRT inversion

In coprime dyadic boxes with n/(ab) ≤ 1/2, the exact zero-or-one hit has absolute discrepancy at least n/(ab) at every pair, including every pair with a hit. The absolute Möbius-weighted discrepancy therefore costs at least a constant times n log(D₁)log(D₂) throughout the power-scale interior. At n=12000 and (D₁,D₂)=(300,320), the unsigned log-weighted cost divided by n was 9.2821, while the signed value divided by n was −0.0291. Any estimate targeting o(n) must preserve signs across pairs. An exact Fourier expansion alone cannot improve this absolute bound.

## W45. Removing even character modes does not force pointwise parity domination

At Q=46, q=31, n=512 the signed sine pairing of the local Farey–Hilbert transform is 227.115669 for the log-weighted Möbius coefficients and −12.270549 and −51.739436 for the two log-weighted parity models, before the outer factor alpha(q). All three rows have zero contribution from even multiplicative characters. Mode parity alone cannot order the three absolute row sizes. The odd twisted coefficient sums and their phases still require control.

### Wave 46. Separate prime factors in the last reciprocal bands

For fixed integer h ≥ 1, take both divisors strictly between n/(h+1) and n/h. Any nonnegative combination ka+lb is below n if k+l ≤ h and above n otherwise. The signed, distinct-prime part of the W38 discrepancy is therefore exactly −n times the off-diagonal sum of (log p/p)(log q/q). At n=1,000,000 its magnitude divided by n is 0.4789805 for h=1 and 0.1639170 for h=2. The 1+λ model vanishes on these atoms and the 1−λ model multiplies their magnitude by four. Estimating each such prime atom by o(n) fails. Any saving needs cancellation with other divisor classes or bands.

### Wave 49. The full frequency length in the balanced spectral estimate

At D=E comparable to n^(3/5), the multiplier in the normalized reciprocal sum is n and the natural frequency length is H comparable to n^(1/5). The first term sqrt(nH)/D in Pascadi's balanced amplifier estimate is already of order one at this endpoint, independently of the amplifier length or the spectral gap. The normalized error budget also has a factor H. The displayed estimate cannot prove o(n) on this substitution. Shorter frequencies are a different case. The exact exponent test first passed on 2026-11-28 for the cutoffs 7/151 and 7/125 in the unconditional spectral-gap and Selberg cases, respectively.

The first detached strict-check job could not find Node in the user-service path. The checker recorded faults d5399a7828f44aefa903804d67850428 and 114a256a35de497282aa61b4610903b4 before judging either file. The repeated job supplies the same Node executable directory used in the successful interactive checks.

The first independent Wave 48 replay after supplying Node exhausted host memory while holding two overlapping Lean environments. The user service reported an OOM kill, with a 3.2 GiB memory peak and a 1.4 GiB swap peak. No proof verdict was recorded from that process. For an unsplit candidate whose imports already belong to the trusted external library environment, the adapter now reads its complete compiled constants directly and feeds them to the same kernel replay. The strict rerun accepted Wave 48 in run `c7fdaeefc1d74578b1f8a9004d335925`. Larger import graphs still use the original traversal.

During final ledger validation, an old scratch script named `queue.py` shadowed Python's standard module and started an unintended verification job. It was stopped before reporting a verdict. The scratch script was renamed, and the independent ledger validator ran in isolated Python mode. The type comparison was also corrected to accept both a proof term and a tactic proof after the recorded type. All 13 source and statement digests then matched their strict acceptances.
### 2026-11-27 — strict_check vendored checker incompatible with `Goldbach` tree
- `python3 attack/checker/strict_check.py /home/eequaled/goldbach/attack/lean/Goldbach/Parity.lean
  <statement-file> check` first FAULTed on a relative path (`cwd=attack`, so `attack/...` was
  resolved twice); with an absolute path it returned `REJECTED (not-a-project-module): ... is not a
  module of PEqualNP or CheckerSuite under lean/`. The vendored `check-lean.mjs` expects a complete
  `PEqualNP`/`CheckerSuite` + `PEqualNP.Defs` tree, committed `lean/lakefile.toml`,
  `lean/lake-manifest.json`, `lean/lean-toolchain`, prebuilt Mathlib, and its own `checklemma`
  verifier; `attack/vendor/pequalnp/lean/` contains only `CheckLemma.lean`, and
  `attack/vendor/pequalnp/README.md` explicitly says not to claim it works on our tree until a run
  is recorded. `attack/lean/` is a `Goldbach` tree. This is **not** a proof rejection.
- A first `strict_check.py` invocation used `attack/lean/...` from repo root; Python saw the file,
  Node (cwd `attack`) did not. Rule: `strict_check.py` needs an absolute path or a path relative to
  `attack`, not one relative to repo root.
- The proof itself is verified by `attack/checker/check.py file` (no banned tokens), `lake build
  Goldbach.Parity` (kernel, v4.36.0), `#print axioms` (only `propext`, `Classical.choice`,
  `Quot.sound`), and a scratch exact-statement `example` in `/tmp`. `attack/vendor/pequalnp/` was
  not modified (Apache-2.0). Rule: do not claim `strict_check.py` ACCEPTED; if map status is used,
  cite `check.py` + axiom audit + exact-statement check and record the strict-checker incompatibility;
  keep `B-003` `open`.

## 2026-11-29 — strict_check FAULT (timeout) on ParityStrictDomination re-verification

- **What happened.** `python3 attack/checker/strict_check.py attack/lean/Goldbach/ParityStrictDomination.lean
  <stmt> check` (synced upstream wrapper + `goldbach_adapter`, holder `agent`, lease
  `e8269ec5a7a241ec8c4755afccd5fa44`, B-012) returned **STRICT VERDICT: FAULT (exit 3; run
  5b735b3357dd4e39a3e98f7d0d9597ee)**: `node check-lean.mjs ... timed out after 1800 seconds`.
  Harness had previously killed a first attempt (server restart); retry ran full 1800s.
- **What DID pass (not a strict verdict, do not conflate).** `check.py file` PASS/ACCEPTED run
  `babe66b16fb14d2d9edb38e9163908b2`; `lake build Goldbach.ParityStrictDomination` OK (18257 jobs);
  banned-token scan clean; `#print axioms` only `[propext, Classical.choice, Quot.sound]`.
  File is untracked, previously agent-authored, parent re-verified.
- **Root cause (best current understanding, marked unverified).** vendored `check-lean.mjs` builds a
  fresh `goldbach_verifier` instance in a temp dir (no prewarmed mathlib cache; full project rebuild
  inside 1800s budget); earlier pre-sync runs instead returned `REJECTED (not-a-project-module)`.
  Not a proof REJECTED; nothing about the Lean proof itself was contradicted. We did not inspect
  `check-lean.mjs` internals beyond `goldbach_adapter.prepare`.
- **Derived rule.** Strict verdict requires reading `STRICT VERDICT`. FAULT != REJECTED != ACCEPTED;
  never report strict success on FAULT. A full-project temp rebuild may need a longer budget or a
  prewarmed cache; `check.py` + `lake build` + `#print axioms` remain the repo's real verdicts here.
  Separately, plain `lake build` fails for `Goldbach` target: missing `attack/lean/Goldbach.lean`
  root (pre-existing upstream; not introduced by sync; not added).
- **Map.** No `checked` claim added; B-012 remains `open`; nothing submitted on this lease.

## 2026-11-30 — B-003 Liouville transfer and strict-checker setup

- The Liouville construction scales both summands by a common factor. When
  the base sum exceeds 2, any factor greater than 1 prevents simultaneous
  primality. The no-positive-pair reflection also doubles both summands,
  which takes them out of the set of integers with all prime factors greater
  than a cutoff of at least 2. A new bound for the simultaneous exclusion of
  small factors is still needed.
- The initial mathlib fetch failed at Batteries with an HTTP/2 framing
  error. A one-command HTTP/1.1 Git override recovered the pinned revision.
  The first strict check, run `432808fc65ad4739b4d8a1e0832a3efa`, faulted
  because the targeted cache supported the module build but lacked the
  umbrella `Mathlib.olean` required by the strict driver. The full cache
  download satisfied that prerequisite.
- For a transfer, inspect whether the source proof's transformations
  preserve the new support. On a fresh checkout, verify the strict
  checker's cache prerequisite before judging a submitted proof.

## 2026-11-30 — Liouville roughness threshold proof iteration

- The first elaboration rewrote the factorization input as well as the
  product bound's right-hand side, and used an unnamed namespace and an
  untyped intermediate tactic expression. The corrected proof derives the
  product inequality first and rewrites the resulting hypothesis with the
  product and factor-count identities. It uses private helpers and gives the
  intermediate inequalities explicit types.
- The upstream existence proof still supplies no joint avoidance of small
  factors. At the precise boundary `p^3+p`, even a witness with all factors
  at least `p` can contain a composite. Keep the strict inequality in any
  subsequent application, or account for the possible composite witnesses.

## 2026-11-30 — restricting the upstream Liouville reflection assertion

The positive-positive claim at twice a prime fails with the joint
small-factor filter. At total 14, even the least sufficient cutoff, 3,
excludes every positive-positive pair. The unfiltered claim remains
usable in its original proof. Also, multiplicative sign twists hide
square divisors. Use the exact joint factor restriction, or account for
all excluded valuations rather than only their parity.

## 2026-11-30 — centered dilation on filtered Liouville signs

Every centered doubling orbit hits an even representative when the
positive modulus is odd and not divisible by 3. Shrinking the support
cannot restore the exact symmetry. For odd replacement multipliers
in the range tested by the audit, the parity change comes from the
multiple of the modulus subtracted by the central representative.
Track that wrap term before transferring multiplicative identities.

The first Lean build used a tactic outside the theorem's imports to
show a nonnegative power. The corrected proof uses `pow_nonneg`
directly and preserves the recorded statement.

## 2026-11-30 — absolute short-window transfer on Liouville support

The absolute Fourier transfer from a center-free window loses the
diagonal energy of the actual filtered sequence, even on minor arcs.
It is therefore too large to prove a pointwise lower bound at the
expected pair scale. Keep the target phase and the Fourier square in
any use of the shifted average.

The first Lean builds of the shift-energy inequality omitted the ordered
finite-sum lemma's import and left part of a quadratic expression outside
its sum binder. The corrected file imports the ordered finite sums and
groups the summand explicitly.

## 2026-11-30 — retaining rational frequencies in a short target window

A nonnegative window of mass one can equal one at a rational frequency
only if all occupied shifts have the same corresponding phase. Matching
every small denominator imposes their least common multiple. Signed
Ramanujan weights avoid that spacing constraint and recover a positive
truncated model under the cited local mean square. They still leave
the phase-sensitive center-to-window difference.

With the narrow complex imports, `norm_one` is unavailable. The corrected
Lean proof uses `Complex.norm_natCast` to evaluate the norm of one and
keeps the recorded finite statement unchanged.

## 2026-11-30 — Gauss sums at the square-root scale

Bounding the imprimitive Gauss sum by a worst-case common divisor
before averaging over moduli can lose the whole conductor saving.
Expand its common-divisor weight first and count multiples of
each divisor. This keeps moduli sharing factors with the target.

The first Lean build of the finite multiples identity left a
natural-number cast from the generic scalar sum. The corrected
proof simplifies it with `Nat.cast_id`.

## 2026-11-30 — bounding pairs by their character ratio

Counting low-ratio conductors one character at a time loses the
orthogonality on complete blocks and only saves for conductors below
about the fourth root of the target. Complete the block indexed by
the divisor first, then select exact conductors by Möbius inversion.
The resulting square-root-scale estimate reaches ratio conductors
below any fixed power less than one of the modulus.

The first Lean attempt applied the divisor-complement sum identity
backwards and introduced a second quotient. The corrected proof
reindexes once and then applies the zeta–Möbius identity.

## 2026-11-30 — common divisors and the near-full conductor cutoff

A worst-case divisor-function factor of the target is too large for
a logarithmic conductor comparison. Apply a positive gcd moment
after summing over moduli, and retain the conductor-inversion
weights when discarding the exceptional moduli.

The first Lean build relied on omega to cancel subtraction outside
opaque products and left a scalar undistributed over a finite sum.
The corrected proof uses the exact positive-subtraction identity
and the finite sum distribution lemma.

## 2026-11-30 — divisor switching in the mixed prime error

The unweighted progressions below the Bombieri–Vinogradov
cutoff and the signed arithmetic model do not cover the
Möbius-weighted prime records at divisors near the square-root
scale. Keep the remaining prime indicator in the switched sum.

The first Lean attempt did not split the conditional term and
rewrote the modulus inside its own quotient when transporting
squarefreeness. The corrected proof splits the conditional and
states squarefreeness of the divisor product before rewriting.

## 2026-11-30 — `CheckLemma` multi-module double-Mathlib load & stale `.lake/check.lock` (`B-002`)

- **What happened.** Initial strict-check run `ebcc3a9a53e6401e88bee005ee0a5b40` on a 3-import `Goldbach.BinaryExceptionalFull` rejected with `unknown constant 'IntervalIntegrable'` because only 5 Mathlib modules were passed to `--statement-import`. Retrying with all 17 Mathlib modules while still importing `Goldbach.BinaryExceptionalEngine`, `Goldbach.BinarySingularSeriesAndTails`, and `Goldbach.BinaryCircleMethodL2` entered `CheckLemma`'s multi-module `importModules` branch, which loads Mathlib a second time on top of `stmtEnv`, exhausting physical RAM and saturating swap on this 15 GiB host (killed cleanly after >600s). Killing that process left behind a stale `attack/lean/.lake/check.lock` directory, which later stalled the refactored single-file run for ~9 minutes until removed.
- **Fix & derived rules.** (1) On 15 GiB hosts, keep every `strict_check.py`-checked `Goldbach.*` module on the single-file fast path (only pinned Mathlib imports, all passed via `--statement-import`, ~2.9–3.4 GiB peak RSS) and verify cross-module definitional composition separately via a single-Mathlib-load `lake env lean --stdin` instantiation + `#print axioms`. (2) After killing any interrupted `strict_check.py` / `check-lean.mjs` run, verify no stray `check-lean.mjs` process exists and remove any stale `attack/lean/.lake/check.lock` before re-running. Following both rules, `Goldbach.BinaryExceptionalFull` passed `strict_check.py` (`9ecfa72e7d5442c1a55dbecdb0938eca`, `ACCEPTED`, 290 constants, 2.91 GiB peak RSS) and the 4-module instantiation passed in `28.68s` (`2.29 GiB` peak RSS).


### 2026-12-01 - B-012 complementary modulus after the mixed-divisor switch

The bound on the complementary quotient contains a positive power of the logarithm. It does not place every surviving modulus below the square-root scale. With `t=N=360, d=11, k=2, p=19, e=1` the switched modulus is 31. An admissible family makes its ratio to the square root unbounded, even on unit residue classes. The large marked-divisor tail admits an absolute bound, while the small marked divisors retain a signed prime sum. Check the transformed range and its Möbius weight before invoking a prime-progression estimate. [Derivation and finite verifier](audit/B012_LIOUVILLE_DUAL_COFACTOR_SWITCH.md). No Lean verdict; B-012 remains open.


### 2026-12-02 — B-003 5-wave obstruction findings (`arXiv:2606.14804`, centered tripling, root-of-unity filter, left-prime erasure)

- **Centered tripling ($c=3$) and odd commuting pairs (Wave 2):** `Goldbach.LiouvilleTriplingSupport` (strict run `3477faa0b4024747b2fc833dae4b35d5`) proves unconditionally that no nonempty odd central subset is closed under centered tripling ($3 \nmid P$), closing the second arm of CaptainSude's $(2,3)$ commuting square. For odd $c \ge 5$, even wrap quotients ($k = 2$) unlock sparse single-multiplier orbits (witness $\{1, 5\} \bmod 13$), but all tested commuting odd pairs $(5,7), (5,11), (7,11), (5,13), (7,13)$ have zero nonempty common odd subsets across all primes $P \le 2000$. Rule: do not attempt to localize exact multiplicative dilation symmetries of CaptainSude's proof onto filtered rough supports.
- **Audit of `papers/2606.14804.pdf` (Wave 3):** Direct inspection confirmed `arXiv:2606.14804` does NOT bypass or quantitatively prove the parity barrier; its primorial pairing function $B_Q(x)$ is an elementary $\min$-subadditivity upper bound (never a lower bound, witnessed by `Goldbach.SieveParityIndistinguishability`, strict run `ddf42c5396d84c1d90fe0f38f9d5e22d`), and pp. 10–11 contain sign/ratio errors in eq. (2.5) and the monotone difference of $\tilde{\rho}_{Q_k}$. Rule: treat `2606.14804` as non-actionable for B-003.
- **Root-of-unity multiplicative filter concentration wall (Wave 4):** `Goldbach.LiouvilleRootOfUnityFilter` (strict run `af0e979052764a508f5b810912e96656`) proves exact orthogonality $F(0) = \frac{1}{K}\sum_{j<K} F(\zeta_K^j)$ for $2^K > N^2$, but also proves the cosine concentration lower bound showing $\operatorname{Re} F(\zeta_K)/F(1) \to 1$ because valuations concentrate near $2\log\log N \ll K \approx 2\log_2 N$ (confirmed numerically at $N = 200{,}000$: $|F(\zeta_K)|/F(1) = 0.8534$, $\sum_{j\ne 0}|F(\zeta_K^j)|/(K F(0)) = 3.59$). Rule: any triangle-inequality estimate on the root-of-unity filter fails by $\gg (\log N)^2/\log\log N$; inter-harmonic signed cancellation is mandatory.
- **Composite-box left-prime erasure (Wave 5):** While asymmetric boxes $(N^{0.20}, N^{0.35}] \times (N^{0.45}, N^{0.65}]$ restore genuine $B/U < 1$ on primorials where the balanced box collapsed to $1$, `Goldbach.BilinearParitySeparation` (strict run `aef74b26c7b848aa9ad7313896b5b796`) proves left-prime erasure leaves every $d, k > 1$ box sum identically unchanged. Rule: composite-box separation alone only bounds Type II; prime existence still requires either $d = 1$ rough strict domination or complete Vaughan recombination.


### 2026-12-02 — `B-002` Post-Nov-2026 Attack Campaign (`gemini-b002-postgrh`)
- **Tooling pitfall 1 (`.statement` format):** Putting `theorem Goldbach.Foo :` in a `.statement` file causes `strict_check.py` `REJECTED (statement): expected term` (`run c21e316abae64f87afbc747756d29cde`). **Rule:** `.statement` files contain ONLY the bare proposition term (no `theorem ... :` prefix).
- **Tooling pitfall 2 (`μ` scope shadowing):** Opening `scoped ArithmeticFunction.Moebius` before `intervalIntegral` code causes `μ` to shadow the measure parameter in `intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)`. **Rule:** Open `ArithmeticFunction.Moebius` only after measure/integral sections, or qualify `ArithmeticFunction.moebius`.
- **Mathematical obstacles established (strict-checked, `B-002` remains OPEN):**
  1. **Arakelov / Bost-slope / Gelfond–Schnirelmann composite-partner contamination (`ArakelovBostGoldbach`):** Alpöge's Nov 2026 `TwistedLattice` / `MainInequality` proof controls linear prime sums via local `p`-adic divisibility, whereas Binary Goldbach requires suppressing primes `p < N` with composite `N - p` (which is locally invisible in `ℤ_p`: `p < N, p ∤ N ⇒ gcd(N - p, p) = 1`; numerically `84.13%` of `θ(200000)` and `34.16%` even after Chen `N^(1/3)` sifting). Bivariate reflected rational sums `∑ c_k / (k(N - k))` decouple unconditionally via `N * lcm(1..N-1)`.
  2. **Universal disjoint major-arc `L^2` wall (`PostGrhMinorArcL2Wall`):** For EVERY cutoff `Q ≥ 1` (even `Q > √N`), disjoint major arcs capture at most `(15/16) N log N + 15 N` of `‖S_N‖_2^2 ~ N log N`, leaving unexplained `L^2` mass exceeding any linear Goldbach main term `c · N`. Pointwise Binary Goldbach requires signed minor-arc phase cancellation (`H3` / `B-010` / `B-011`).
