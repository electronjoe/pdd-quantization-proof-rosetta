# Formal Verification Manifest — Pairwise distortion distribution for compression and quantization

- **Edition:** arXiv:2611.11967v1
- **Authors:** Carl Nuzman, Jeongmin Chae, Kursat Rasim Mestav, Urbashi Mitra
- **Resolution profile:** `quick`
- **Proof Rosetta URL:** https://electronjoe.github.io/pdd-quantization-proof-rosetta/
- **Repository:** https://github.com/electronjoe/pdd-quantization-proof-rosetta
- **Verification tier:** Local Lean audit (`lean_ci`: `enabled`, `lean_ci_level`: `paranoid`)

## Verification Summary

| Category | Total | Unconditionally closed | Conditional | Subproofs checked | Open | With witness | Needs confirmation | Machine verified (CI) | Author reviewed |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Headline results | 5 | 4 | 0 | 1 | 0 | 0/5 | 3 | 0/5 | 0/5 |
| Supporting results | 1 | 1 | 0 | 0 | 0 | 0/1 | 1 | 0/1 | 0/1 |
| **All stated results** | 6 | 5 | 0 | 1 | 0 | 0/6 | 4 | 0/6 | 0/6 |

## Active Scope Caveats

- **Proposition 1** (`prop:dim_bound`) — **`chosen reading`** (C5: Wu-Verdu (2010) ball-probability representation of d_I(X)) *(Needs author confirmation)*: Paper: Defines d_I(X) = lim_{m->inf} H(<X>_m)/log m in Sec. 1 and invokes Wu-Verdu (2010) Prop. 4 (lines 274-278) to write d_I(X) = lim_{r->0+} E_{X1}[log P_{X2}[||X1-X2||_p <= r]] / log r. | Lean: Takes the Wu-Verdu ball-probability limit directly as the defining limit for dI. | Why: Matches the exact quantity bounded in the manuscript's proof (lines 290-302), leaving the external citation Wu-Verdu (2010) Prop. 4 unformalized.
- **Proposition 1** (`prop:dim_bound`) — **`added hypothesis`** (C5/C6: Eventual integrability of x |-> log P_{X2}[||x - X2||_p <= r]) *(Needs author confirmation)*: Paper: Implicitly assumes E_{X1}[log P_{X2}[||X1 - X2||_p <= r]] is finite/well-defined for small r > 0. | Lean: Explicitly assumes forall^f r in nhdsWithin 0 (Ioi 0), Integrable (fun x => Real.log ((mu {y | lpNorm p (x - y) <= r}).toReal)) mu. | Why: Prevents Lean's Bochner integral from defaulting to 0 on a non-integrable function (where expectation would mathematically be -infinity).
- **Proposition 1** (`prop:dim_bound`) — **`noncomputable` statement definitions**: `Statements.lpNorm`, `Statements.pdd`. Verify whether any explicit/algorithmic claim is affected.
- **Proposition 2** (`prop:pdd_rcq`) — **`other form`** (C5, C7: Extended-real ([0, infinity]) Lebesgue integral formulation of mu_L >= int_0^inf (1 - F_tilde(r))^L dr): Paper: Writes mu_L >= int_0^inf (1 - F_tilde_{D,rho}(r))^L dr without stating a finiteness assumption on mu_L. | Lean: Formulates both sides as ENNReal lintegrals (expectedRcqDistortion and lintegral over Set.Ioi 0). | Why: Equivalent to real-valued integrals whenever finite, and strictly cleaner because non-negative expectations/integrals never require an unstated finiteness hypothesis or risk Bochner default-to-0 behavior.
- **Proposition 2** (`prop:pdd_rcq`) — **`noncomputable` statement definitions**: `Statements.codebookMin`, `Statements.expectedRcqDistortion`, `Statements.pdd`. Verify whether any explicit/algorithmic claim is affected.
- **Lemma 1** (`lemma:alpha`) — **`chosen reading`** (C4: Quantification of r in F_tilde_{D,rho}(r) <= beta * r^alpha) *(Needs author confirmation)*: Paper: States F_tilde_{D,rho}(r) <= beta * r^alpha without explicitly quantifying the range of r (the proof uses it on [0, beta^(-1/alpha)]). | Lean: Quantifies globally as forall r : Real, 0 <= r -> pdd mu rho r <= beta * r ^ alpha. | Why: Mathematically equivalent to holding on (0, beta^(-1/alpha)] because pdd <= 1 <= beta * r^alpha for all r >= beta^(-1/alpha) and pdd(0) <= lim_{r->0+} beta * r^alpha = 0.
- **Lemma 1** (`lemma:alpha`) — **`other form`** (C5: Euler Beta function definition B(x, y) = Gamma(x) Gamma(y) / Gamma(x + y)): Paper: Writes B(L + 1, alpha^(-1)) and evaluates int_0^1 (1 - tau)^L tau^(1/alpha - 1) dtau in the proof. | Lean: Defines betaFun x y := Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) and proves equality with the Beta integral in Routine.beta_integral_real. | Why: Standard equivalent definition of the Euler Beta function for positive arguments.
- **Lemma 1** (`lemma:alpha`) — **Classical `noncomputable` definitions** (4 constants, incl. `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, …; no algorithmic/computability conflict flagged).
- **Proposition 3** (`prop:sym`) — **`stronger`** (C3: Distortion kernel f ('non-negative integrable f' vs. 'non-negative measurable f')): Paper: States 'for non-negative integrable f' (line 465), then immediately applies Proposition 3 to non-integrable f(z) = ||z||_2^2 (lines 480-484). | Lean: Assumes only Measurable f and forall x, 0 <= f x (strictly weaker hypothesis -> strictly stronger theorem). | Why: Every Lebesgue-integrable f >= 0 on R^N has V_f(r) = +infinity for all r > 0 by Markov's inequality, and MSE f(z) = ||z||_2^2 is not integrable; dropping integrability strictly strengthens the theorem and makes Corollary 1's invocation of Proposition 3 valid.
- **Proposition 3** (`prop:sym`) — **`noncomputable` statement definitions**: `Statements.diffDensity`, `Statements.pdd`. Verify whether any explicit/algorithmic claim is affected.
- **Proposition 3** (`prop:sym`) — **Lean proves more**: Relaxes the manuscript's erroneous hypothesis 'non-negative integrable f' (which is violated by MSE f(z) = ||z||_2^2 in lines 480-484 and would force V_f(r) = +infinity for all r > 0) to 'non-negative measurable f', and also exports the intermediate global maximum bound p_Y(y) <= p_Y(0) for all y in R^N.
- **Corollary 1** (`cor:gaussian`) — **`restriction`** (C2: Positive definiteness of covariance matrix Sigma) *(Needs author confirmation)*: Paper: Writes 'Suppose D ~ N(0, Sigma)' without stating Sigma > 0 explicitly, while the proof evaluates p_Y(0) = (4pi)^(-N/2) det(Sigma)^(-1/2). | Lean: Explicitly requires S.PosDef (symmetric positive definite), ensuring det(S) > 0 and existence of the density mvGaussianDensity S. | Why: Matches the non-degenerate regime required by the manuscript's proof; the excluded singular PSD case (det(Sigma) = 0) yields only the trivial 0 <= mu_L bound.
- **Corollary 1** (`cor:gaussian`) — **Classical `noncomputable` definitions** (5 constants, incl. `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, …; no algorithmic/computability conflict flagged).
- **Corollary 2** (`cor:sparse`) — **`weaker conclusion`** (C7: Stated lower bound mu_L >= (8 sigma^2 / k) C(N, k) Gamma(k/2 + 1)^(2/k) B(L + 1, 2/k) — FORMALLY REFUTED): Paper: Claims mu_L >= (8 sigma^2 / k) C(N, k) Gamma(k/2 + 1)^(2/k) B(L + 1, 2/k) for all N >= 2k and all L >= 1. | Lean: Statements.cor_sparse states this exact inequality, and Proofs.cor_sparse_false proves ¬ Statements.cor_sparse (audited in evidence/audit-cor-sparse-refutation.json): at N = 2, k = 1, L = 1, sigma = 1, exact mu_1 = 2 while the claimed lower bound is 2*pi/3 > 2. | Why: For any L >= 1, mu_L <= mu_1 = E[||X - C_1||_2^2] = 2k*sigma^2 (constant in N), while the stated RHS diverges as C(N, k) and already exceeds mu_1 at the minimal case k = 1, N = 2, L = 1. The sketch proof misapplies Lemma 1 to a wrong-direction small-r asymptotic lower bound and drops the 2/k exponent on C(N, k).
- **Corollary 2** (`cor:sparse`) — **`noncomputable` statement definitions**: `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, `Statements.kSparseMeasure`, `Statements.sparseCoordMeasure`. Verify whether any explicit/algorithmic claim is affected.

## Open Shortcomings & Refinement Backlog

### P1: Needs author confirmation (3)

- **Proposition 1** (`prop:dim_bound`) — `chosen reading` on C5: Wu-Verdu (2010) ball-probability representation of d_I(X); `added hypothesis` on C5/C6: Eventual integrability of x |-> log P_{X2}[||x - X2||_p <= r]. *Next:* Confirm the unattended reading(s) in author review or report a difference.
- **Lemma 1** (`lemma:alpha`) — `chosen reading` on C4: Quantification of r in F_tilde_{D,rho}(r) <= beta * r^alpha; dependents: Corollary 1, Corollary 2. *Next:* Confirm the unattended reading(s) in author review or report a difference.
- **Corollary 1** (`cor:gaussian`) — `restriction` on C2: Positive definiteness of covariance matrix Sigma. *Next:* Confirm the unattended reading(s) in author review or report a difference.

### P3: Open weaker-conclusion and noncomputable obligations (6)

- **Proposition 1** (`prop:dim_bound`) — noncomputable: `Statements.lpNorm`, `Statements.pdd`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.
- **Proposition 2** (`prop:pdd_rcq`) — noncomputable: `Statements.codebookMin`, `Statements.expectedRcqDistortion`, `Statements.pdd`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.
- **Lemma 1** (`lemma:alpha`) — noncomputable: `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, `Statements.pdd`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.
- **Proposition 3** (`prop:sym`) — noncomputable: `Statements.diffDensity`, `Statements.pdd`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.
- **Corollary 1** (`cor:gaussian`) — noncomputable: `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, `Statements.mvGaussianDensity`, `Statements.mvGaussianMeasure`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.
- **Corollary 2** (`cor:sparse`) — weaker conclusion: C7: Stated lower bound mu_L >= (8 sigma^2 / k) C(N, k) Gamma(k/2 + 1)^(2/k) B(L + 1, 2/k) — FORMALLY REFUTED; noncomputable: `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, `Statements.kSparseMeasure`, `Statements.sparseCoordMeasure`. *Next:* Prove the omitted weaker-conclusion clause(s) and verify whether noncomputable definitions affect algorithmic/explicitness claims.

### P4: Missing hypothesis witnesses and unresolved default-value flags (6)

- **Proposition 1** (`prop:dim_bound`) — No checked example shows the hypotheses can hold (`skip`: skip search). *Next:* Add a non-degenerate --witness example.
- **Proposition 2** (`prop:pdd_rcq`) — No checked example shows the hypotheses can hold (`skip`: skip search). *Next:* Add a non-degenerate --witness example.
- **Lemma 1** (`lemma:alpha`) — No checked example shows the hypotheses can hold (`skip`: skip search). *Next:* Add a non-degenerate --witness example.
- **Proposition 3** (`prop:sym`) — No checked example shows the hypotheses can hold (`skip`: skip search). *Next:* Add a non-degenerate --witness example.
- **Corollary 1** (`cor:gaussian`) — No checked example shows the hypotheses can hold (`skip`: skip search). *Next:* Add a non-degenerate --witness example.
- **Corollary 2** (`cor:sparse`) — No checked example shows the hypotheses can hold (`skip`: skip search). *Next:* Add a non-degenerate --witness example.

### P5: Deferred Mathlib bridging lemmas and undistilled proofs (5)

- **Proposition 1** (`prop:dim_bound`) — Exploratory proof (undistilled). *Next:* Distill exploratory proof into Routine/ and mark distilled: true.
- **Proposition 2** (`prop:pdd_rcq`) — Exploratory proof (undistilled). *Next:* Distill exploratory proof into Routine/ and mark distilled: true.
- **Lemma 1** (`lemma:alpha`) — Exploratory proof (undistilled). *Next:* Distill exploratory proof into Routine/ and mark distilled: true.
- **Proposition 3** (`prop:sym`) — Exploratory proof (undistilled). *Next:* Distill exploratory proof into Routine/ and mark distilled: true.
- **Corollary 1** (`cor:gaussian`) — Exploratory proof (undistilled). *Next:* Distill exploratory proof into Routine/ and mark distilled: true.

## Pinned Environment & Statement Digests

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474` (https://github.com/leanprover-community/mathlib4.git)
- **Third-party external packages:** None
- **Aggregate axiom profile:** Standard classical axioms (Classical.choice, Quot.sound, propext)
- **Aggregate statement digest (SHA-256):** `b397a0c389d3a4d595af630f8abe8fd4a6ba540145699df3259851eac5e54bcd`
- **Pinned `Statements/` files:** `lean/Statements.lean` (`ce22ecb2810a`), `lean/Statements/Claims.lean` (`853f72e8e039`), `lean/Statements/Defs.lean` (`8fc15d3a6be5`)

| Claim | Tier | Resolution | Declaration | Axiom profile | Witness | Statement SHA-256 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Proposition 1 (`prop:dim_bound`) | headline | Unconditionally closed | `Assembly.prop_dim_bound` | Standard classical axioms (Classical.choice, Quot.sound, propext) | Missing | `9fc842e5b951` |
| Proposition 2 (`prop:pdd_rcq`) | headline | Unconditionally closed | `Assembly.prop_pdd_rcq` | Standard classical axioms (Classical.choice, Quot.sound, propext) | Missing | `b63ee62b311e` |
| Lemma 1 (`lemma:alpha`) | supporting | Unconditionally closed | `Assembly.lemma_alpha` | Standard classical axioms (Classical.choice, Quot.sound, propext) | Missing | `4cbbdbc89164` |
| Proposition 3 (`prop:sym`) | headline | Unconditionally closed | `Assembly.prop_sym` | Standard classical axioms (Classical.choice, Quot.sound, propext) | Missing | `a819b9c644bf` |
| Corollary 1 (`cor:gaussian`) | headline | Unconditionally closed | `Assembly.cor_gaussian` | Standard classical axioms (Classical.choice, Quot.sound, propext) | Missing | `c1e03953145b` |
| Corollary 2 (`cor:sparse`) | headline | Subproofs checked | `Statements.cor_sparse` | Standard classical axioms (Classical.choice, Quot.sound, propext) | Missing | `65bbbb9dca39` |

## Proof Size & Distillation Metrics

| Claim | Checked Lean LoC | Reachable local defs | Reachable local theorems | Distillation |
| :--- | :---: | :---: | :---: | :--- |
| Proposition 1 (`prop:dim_bound`) | 472 | 3 | 3 | Exploratory (undistilled) |
| Proposition 2 (`prop:pdd_rcq`) | 501 | 4 | 4 | Exploratory (undistilled) |
| Lemma 1 (`lemma:alpha`) | 548 | 6 | 8 | Exploratory (undistilled) |
| Proposition 3 (`prop:sym`) | 242 | 3 | 1 | Exploratory (undistilled) |
| Corollary 1 (`cor:gaussian`) | 1021 | 12 | 14 | Exploratory (undistilled) |
| Corollary 2 (`cor:sparse`) | 125 | 12 | — | — |

## Kernel-Extracted Dependency Grounding

- **Used in both paper & Lean proof:** 3
- **Paper-only dependency (Lean proved independently):** 0
- **Lean-only prerequisite:** 0
- **Paper dependency (Lean proof not yet audited):** 1

## Paste-Ready LaTeX Snippet

```latex
\paragraph{Formal Verification and Scope.}
We formalized results from this manuscript in Lean~4 using Proof Rosetta (currently in \texttt{quick} triage profile): 4/5 headline results unconditionally closed, 1 with subproofs checked; and 1/1 supporting results unconditionally closed. Current Lean checks were audited locally (no GitHub Actions CI verification receipt is attached to this revision). Active formalization scope caveats: Proposition 1 (chosen reading on C5: Wu-Verdu (2010) ball-probability representation of d\_I(X); awaits author confirmation); Proposition 1 (added hypothesis on C5/C6: Eventual integrability of x |-> log P\_\{X2\}[||x - X2||\_p <= r]; awaits author confirmation); Proposition 1 (uses classical real/measure definitions: 2 noncomputable constants); Proposition 2 (other form on C5, C7: Extended-real ([0, infinity]) Lebesgue integral formulation of mu\_L >= int\_0\textasciicircum{}inf (1 - F\_tilde(r))\textasciicircum{}L dr); Proposition 2 (uses classical real/measure definitions: 3 noncomputable constants); Lemma 1 (chosen reading on C4: Quantification of r in F\_tilde\_\{D,rho\}(r) <= beta * r\textasciicircum{}alpha; awaits author confirmation); Lemma 1 (other form on C5: Euler Beta function definition B(x, y) = Gamma(x) Gamma(y) / Gamma(x + y)); Lemma 1 (uses classical real/measure definitions: 4 noncomputable constants); Proposition 3 (stronger on C3: Distortion kernel f ('non-negative integrable f' vs. 'non-negative measurable f')); Proposition 3 (uses classical real/measure definitions: 2 noncomputable constants); Proposition 3 (Lean proves stronger result: Relaxes the manuscript's erroneous hypothesis 'non-negative integrable f' (which is violated by MSE f(z) = ||z||\_2\textasciicircum{}2 in lines 480-484 and would force V\_f(r) = +infinity for all r > 0) to 'non-negative measurable f', and also exports the intermediate global maximum bound p\_Y(y) <= p\_Y(0) for all y in R\textasciicircum{}N.); Corollary 1 (restriction on C2: Positive definiteness of covariance matrix Sigma; awaits author confirmation); Corollary 1 (uses classical real/measure definitions: 5 noncomputable constants); Corollary 2 (weaker conclusion on C7: Stated lower bound mu\_L >= (8 sigma\textasciicircum{}2 / k) C(N, k) Gamma(k/2 + 1)\textasciicircum{}(2/k) B(L + 1, 2/k) --- FORMALLY REFUTED); Corollary 2 (noncomputable: \texttt{Statements.betaFun}, \texttt{Statements.codebookMin}, \texttt{Statements.expectedRcqDistortion}, \texttt{Statements.kSparseMeasure}, \texttt{Statements.sparseCoordMeasure}). Deferred checks and open refinement items: unattended readings awaiting author confirmation (Proposition 1, Lemma 1, Corollary 1); missing non-vacuity hypothesis witnesses (Proposition 1, Proposition 2, Lemma 1, Proposition 3, Corollary 1, Corollary 2); undistilled exploratory proofs (Proposition 1, Proposition 2, Lemma 1, Proposition 3, Corollary 1). Pinned verification artifacts: Lean toolchain \texttt{leanprover/lean4:v4.33.1}; Mathlib commit \texttt{0df444a360ea}; axiom profile: Standard classical axioms (Classical.choice, Quot.sound, propext); statement digest \texttt{b397a0c389d3}. The interactive Proof Rosetta and full audit logs are available at \url{https://electronjoe.github.io/pdd-quantization-proof-rosetta/}. Plain-English and structured explanations, as well as any external numerical scripts, are outside Lean's kernel check.
```
