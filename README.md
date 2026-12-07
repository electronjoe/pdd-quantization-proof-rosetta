# Proof Rosetta: *Pairwise distortion distribution for compression and quantization*

[![Verify Lean claims](https://github.com/electronjoe/pdd-quantization-proof-rosetta/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/electronjoe/pdd-quantization-proof-rosetta/actions/workflows/verify-lean.yml)
[![Publish Proof Rosetta](https://github.com/electronjoe/pdd-quantization-proof-rosetta/actions/workflows/pages.yml/badge.svg)](https://github.com/electronjoe/pdd-quantization-proof-rosetta/actions/workflows/pages.yml)

**Live Proof Rosetta Explorer & Dashboard:** <https://electronjoe.github.io/pdd-quantization-proof-rosetta/>
**Bound Manuscript Edition:** C. Nuzman, J. Chae, K. R. Mestav, and U. Mitra, *Pairwise distortion distribution for compression and quantization*, [arXiv:2611.11967v1](https://arxiv.org/abs/2611.11967v1) (Nov 2026; bound TeX source `main_2026_v5_sign_corrected.tex`).

## Verification Manifest Summary

Full machine-generated manifest: [`dist/VERIFICATION.md`](dist/VERIFICATION.md).

- **Profile & CI Tier:** `quick` triage profile with **paranoid** offline GitHub Actions Lean CI (hash-locked `Challenge.lean` / `Solution.lean` cross-environment verification + independent kernel replay via built-in `leanchecker --fresh` / `Comparator`).
- **Lean & Mathlib Pin:** `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`).
- **Axiom Profile:** Standard classical Lean axioms only (`Classical.choice`, `Quot.sound`, `propext`); zero `sorry` in `Statements/`, `Routine/`, `Proofs/`, `Assembly.lean`, and `Solution.lean`.
- **Headline & Supporting Claim Status (5/6 unconditionally closed; 1/6 formally refuted):**

| Claim | Reference | Status | Lean Declaration | Notes |
| --- | --- | --- | --- | --- |
| `prop:dim_bound` | Proposition 1 (p. 2) | **Unconditionally closed** | `Assembly.prop_dim_bound` | Uses Wu–Verdú ball-probability representation of $d_I(X)$ + eventual integrability guard (*needs author confirmation*) |
| `prop:pdd_rcq` | Proposition 2 (p. 2) | **Unconditionally closed** | `Assembly.prop_pdd_rcq` | `ENNReal` `lintegral` formulation; no unstated integrability assumption |
| `lemma:alpha` | Lemma 1 (p. 3) | **Unconditionally closed** | `Assembly.lemma_alpha` | Composed with Prop. 2 via `Assembly.lean`; global `∀ r ≥ 0` reading (*needs author confirmation*) |
| `prop:sym` | Proposition 3 (p. 3) | **Unconditionally closed** | `Assembly.prop_sym` | Strictly stronger: relaxes erroneous *"integrable $f$"* to *"measurable $f$"* (see edit below) |
| `cor:gaussian` | Corollary 1 (p. 3) | **Unconditionally closed** | `Assembly.cor_gaussian` | Composed with Prop. 3 & Lemma 1 via `Assembly.lean`; assumes `Σ.PosDef` (*needs author confirmation*) |
| `cor:sparse` | Corollary 2 (p. 3) | **Blocked (formally refuted)** | `Proofs.cor_sparse_false : ¬ Statements.cor_sparse` | Mathematically false as stated; counterexample verified in Lean 4 (see below) |

## Verified Manuscript Discrepancies & Proposed Edits

All proposed manuscript edits are recorded verbatim against the SHA-256-bound TeX source in [`manuscript-edits.json`](manuscript-edits.json):

1. **Corollary 2 (`cor:sparse`) is mathematically false as stated (`cor-sparse-false-bound`):**
   - For any $L \ge 1$, the true expected distortion satisfies $\mu_L \le \mu_1 = \mathbb{E}[\|X - C_1\|_2^2] = 2k\sigma^2$ (constant in $N$).
   - At the minimal valid parameters $k = 1, N = 2, L = 1$ (satisfying $N \ge 2k$) and any $\sigma > 0$, exact $\mu_1 = 2\sigma^2$, whereas the stated lower bound evaluates to $\frac{8\sigma^2}{1}\binom{2}{1}\Gamma(3/2)^2 B(2,2) = \frac{2\pi}{3}\sigma^2 \approx 2.094\sigma^2 > 2\sigma^2$, and diverges as $\Theta(\binom{N}{k})$ as $N \to \infty$.
   - Formally refuted in Lean 4 by `Proofs.cor_sparse_false : ¬ Statements.cor_sparse` ([`lean/Proofs/CorSparseRefutation.lean`](lean/Proofs/CorSparseRefutation.lean), audited in [`evidence/audit-cor-sparse-refutation.json`](evidence/audit-cor-sparse-refutation.json)).
   - Three distinct defects appear in the sketch proof (lines 535–547): (i) line 540 states a wrong-direction small-$r$ asymptotic lower bound $\tilde{F}(r) \ge \dots + O(r^{(k+1)/2})$ when Lemma 1 requires a global upper bound on $[0, \beta^{-1/\alpha}]$ (and even the leading term fails to globally upper-bound $\tilde{F}(r)$ because disjoint-support terms dominate at moderate $r$); (ii) inverting $\beta r^{k/2}$ drops the $2/k$ exponent on $\binom{N}{k}$; and (iii) line 536 states two $k$-element supports *"intersect on anywhere from $0$ to $2k$ elements"* (should be $0$ to $k$, with $X_1, X_2$).

2. **Proposition 3 (`prop:sym`) overly restrictive integrability hypothesis (`prop-sym-measurable-f`):**
   - Line 465 assumes $f$ is *"non-negative integrable"*, yet lines 480–484 immediately apply Proposition 3 to MSE distortion $f(z) = \|z\|_2^2$, which is not Lebesgue-integrable on $\mathbb{R}^N$ for any $N \ge 1$ (and global integrability of $f \ge 0$ forces $V_f(r) = +\infty$ for every $r > 0$ by Markov's inequality, making the bound vacuous).
   - Only measurability of $f$ is used in the proof and formalized in `Statements.prop_sym`.

## Local Reproduction

```bash
cd lean
lake exe cache get
lake build Statements Routine Proofs Assembly Solution
lake env leanchecker --fresh Solution
```

To re-run the full Proof Rosetta assembly audit, challenge-harness integrity check, and static site build locally:

```bash
python3 tools/proof-atlas/scripts/atlas.py challenge . --check
python3 tools/proof-atlas/scripts/atlas.py build .
python3 tools/proof-atlas/scripts/atlas.py manifest .
python3 tools/proof-atlas/scripts/atlas.py release-check . --check
```

## AI-Use & Model Provenance Disclosure

This Proof Rosetta repository—including the Lean 4 statement formalizations, proofs, formal counterexample refutation, blind correspondence readings, and manuscript-edit analyses—was produced with AI assistance using **Gemini 4 Neon (High)** orchestrating the `build-proof-atlas` skill. Every formal theorem and counterexample is independently kernel-checked by Lean 4 (`v4.33.1`) and re-verified on GitHub Actions in offline `paranoid` CI mode; all prose explanations, plain-English summaries, and correspondence assessments remain outside Lean's kernel check and are explicitly marked for author review where applicable.
