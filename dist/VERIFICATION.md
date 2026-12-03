# Formal Verification Manifest — Pairwise distortion distribution for compression and quantization

- **Edition:** arXiv:2611.11967v1
- **Authors:** Carl Nuzman, Jeongmin Chae, Kursat Rasim Mestav, Urbashi Mitra
- **Resolution profile:** `quick`
- **Proof Atlas URL:** Local-only (not publicly hosted)
- **Verification tier:** Local Lean audit (`lean_ci`: `not configured`, `lean_ci_level`: `standard`)

## Verification Summary

| Category | Total | Unconditionally closed | Conditional | Subproofs checked | Open | With witness | Needs confirmation | Machine verified (CI) | Author reviewed |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Headline results | 5 | 4 | 0 | 1 | 0 | 0/5 | 0 | 0/5 | 0/5 |
| Supporting results | 1 | 1 | 0 | 0 | 0 | 0/1 | 0 | 0/1 | 0/1 |
| **All stated results** | 6 | 5 | 0 | 1 | 0 | 0/6 | 0 | 0/6 | 0/6 |

## Active Scope Caveats

- **Proposition 1** (`prop:dim_bound`) — **`noncomputable` statement definitions**: `Statements.lpNorm`, `Statements.pdd`. Verify whether any explicit/algorithmic claim is affected.
- **Proposition 2** (`prop:pdd_rcq`) — **`noncomputable` statement definitions**: `Statements.codebookMin`, `Statements.expectedRcqDistortion`, `Statements.pdd`. Verify whether any explicit/algorithmic claim is affected.
- **Lemma 1** (`lemma:alpha`) — **Classical `noncomputable` definitions** (4 constants, incl. `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, …; no algorithmic/computability conflict flagged).
- **Proposition 3** (`prop:sym`) — **`noncomputable` statement definitions**: `Statements.diffDensity`, `Statements.pdd`. Verify whether any explicit/algorithmic claim is affected.
- **Corollary 1** (`cor:gaussian`) — **Classical `noncomputable` definitions** (5 constants, incl. `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, …; no algorithmic/computability conflict flagged).
- **Corollary 2** (`cor:sparse`) — **Classical `noncomputable` definitions** (5 constants, incl. `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, …; no algorithmic/computability conflict flagged).

## Open Shortcomings & Refinement Backlog

### P3: Open weaker-conclusion and noncomputable obligations (6)

- **Proposition 1** (`prop:dim_bound`) — noncomputable: `Statements.lpNorm`, `Statements.pdd`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.
- **Proposition 2** (`prop:pdd_rcq`) — noncomputable: `Statements.codebookMin`, `Statements.expectedRcqDistortion`, `Statements.pdd`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.
- **Lemma 1** (`lemma:alpha`) — noncomputable: `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, `Statements.pdd`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.
- **Proposition 3** (`prop:sym`) — noncomputable: `Statements.diffDensity`, `Statements.pdd`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.
- **Corollary 1** (`cor:gaussian`) — noncomputable: `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, `Statements.mvGaussianDensity`, `Statements.mvGaussianMeasure`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.
- **Corollary 2** (`cor:sparse`) — noncomputable: `Statements.betaFun`, `Statements.codebookMin`, `Statements.expectedRcqDistortion`, `Statements.kSparseMeasure`, `Statements.sparseCoordMeasure`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.

### P4: Missing hypothesis witnesses and unresolved default-value flags (6)

- **Proposition 1** (`prop:dim_bound`) — No checked example shows the hypotheses can hold (`skip`: skip search); unresolved default-value flags: `ENNReal.toReal` in `Statements.pdd` [not assessed], `ENNReal.toReal` in `Statements.prop_dim_bound` [not assessed], `HDiv.hDiv` in `Statements.prop_dim_bound` [not assessed], `MeasureTheory.integral` in `Statements.prop_dim_bound` [not assessed], `Real.log` in `Statements.prop_dim_bound` [not assessed]. *Next:* Add a non-degenerate --witness example and resolve 5 default-value flag(s).
- **Proposition 2** (`prop:pdd_rcq`) — No checked example shows the hypotheses can hold (`skip`: skip search); unresolved default-value flags: `ENNReal.ofReal` in `Statements.expectedRcqDistortion` [not assessed], `ENNReal.toReal` in `Statements.pdd` [not assessed], `ENNReal.ofReal` in `Statements.prop_pdd_rcq` [not assessed]. *Next:* Add a non-degenerate --witness example and resolve 3 default-value flag(s).
- **Lemma 1** (`lemma:alpha`) — No checked example shows the hypotheses can hold (`skip`: skip search); unresolved default-value flags: `HDiv.hDiv` in `Statements.betaFun` [not assessed], `ENNReal.ofReal` in `Statements.expectedRcqDistortion` [not assessed], `ENNReal.ofReal` in `Statements.lemma_alpha` [not assessed], `HDiv.hDiv` in `Statements.lemma_alpha` [not assessed], `Inv.inv` in `Statements.lemma_alpha` [not assessed], `ENNReal.toReal` in `Statements.pdd` [not assessed]. *Next:* Add a non-degenerate --witness example and resolve 6 default-value flag(s).
- **Proposition 3** (`prop:sym`) — No checked example shows the hypotheses can hold (`skip`: skip search); unresolved default-value flags: `MeasureTheory.integral` in `Statements.diffDensity` [not assessed], `ENNReal.toReal` in `Statements.pdd` [not assessed], `ENNReal.ofReal` in `Statements.prop_sym` [not assessed], `MeasureTheory.integral` in `Statements.prop_sym` [not assessed]. *Next:* Add a non-degenerate --witness example and resolve 4 default-value flag(s).
- **Corollary 1** (`cor:gaussian`) — No checked example shows the hypotheses can hold (`skip`: skip search); unresolved default-value flags: `HDiv.hDiv` in `Statements.betaFun` [not assessed], `ENNReal.ofReal` in `Statements.cor_gaussian` [not assessed], `HDiv.hDiv` in `Statements.cor_gaussian` [not assessed], `ENNReal.ofReal` in `Statements.expectedRcqDistortion` [not assessed], `Inv.inv` in `Statements.mvGaussianDensity` [not assessed], `Matrix.inv` in `Statements.mvGaussianDensity` [not assessed], `ENNReal.ofReal` in `Statements.mvGaussianMeasure` [not assessed]. *Next:* Add a non-degenerate --witness example and resolve 7 default-value flag(s).
- **Corollary 2** (`cor:sparse`) — No checked example shows the hypotheses can hold (`skip`: skip search); unresolved default-value flags: `HDiv.hDiv` in `Statements.betaFun` [not assessed], `ENNReal.ofReal` in `Statements.cor_sparse` [not assessed], `HDiv.hDiv` in `Statements.cor_sparse` [not assessed], `ENNReal.ofReal` in `Statements.expectedRcqDistortion` [not assessed], `Inv.inv` in `Statements.kSparseMeasure` [not assessed]. *Next:* Add a non-degenerate --witness example and resolve 5 default-value flag(s).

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
We formalized results from this manuscript in Lean~4 using Proof Atlas (currently in \texttt{quick} triage profile): 4/5 headline results unconditionally closed, 1 with subproofs checked; and 1/1 supporting results unconditionally closed. Current Lean checks were audited locally (no GitHub Actions CI verification receipt is attached to this revision). Active formalization scope caveats: Proposition 1 (uses classical real/measure definitions: 2 noncomputable constants); Proposition 2 (uses classical real/measure definitions: 3 noncomputable constants); Lemma 1 (uses classical real/measure definitions: 4 noncomputable constants); Proposition 3 (uses classical real/measure definitions: 2 noncomputable constants); Corollary 1 (uses classical real/measure definitions: 5 noncomputable constants); Corollary 2 (uses classical real/measure definitions: 5 noncomputable constants). Deferred checks and open refinement items: missing non-vacuity hypothesis witnesses (Proposition 1, Proposition 2, Lemma 1, Proposition 3, Corollary 1, Corollary 2); 30 unresolved Lean default-value flags (Proposition 1, Proposition 2, Lemma 1, Proposition 3, Corollary 1, Corollary 2); undistilled exploratory proofs (Proposition 1, Proposition 2, Lemma 1, Proposition 3, Corollary 1). Pinned verification artifacts: Lean toolchain \texttt{leanprover/lean4:v4.33.1}; Mathlib commit \texttt{0df444a360ea}; axiom profile: Standard classical axioms (Classical.choice, Quot.sound, propext); statement digest \texttt{b397a0c389d3}. The Proof Atlas is currently maintained locally. Plain-English and structured explanations, as well as any external numerical scripts, are outside Lean's kernel check.
```
