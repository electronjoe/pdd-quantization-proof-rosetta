# Lessons Learned — Proof Atlas Feedback Log

This file records concrete friction points, script/tooling observations, Lean formalization edge cases, and actionable suggestions for improving the `build-proof-atlas` skill encountered while building the Proof Atlas for *Pairwise distortion distribution for compression and quantization* (arXiv:2611.11967v1).

## 1. arXiv Import & Inventory (`import_arxiv.py`)

- **Leaked temporary path in console output:** `import_arxiv.py` printed `6 claims | /root/tmp_tyo0ndu/project/dist/progress.html` on its first output line before moving the staged directory to `/root/pdd_quantization_proof_atlas`, while printing the final destination paths on the last two lines. *Actionable fix:* suppress or update the intermediate `atlas.py build` log inside `import_arxiv.py` so only destination paths are printed.
- **Unmatched PDF pages (`prop:dim_bound`, `cor:sparse`):** Automatic PDF page matching matched 4/6 claims and missed `prop:dim_bound` (Proposition 1, page 2) and `cor:sparse` (Corollary 2, page 3), likely due to IEEE two-column line wrapping around `Corollary 2 (k-sparse vectors). Suppose X` and `Proposition 1. For distortion functions...`. Manual verification via PyMuPDF resolved both immediately.
- **Zero auto-detected dependency candidates:** `import-review.json` reported `0 dependency candidates` even though `cor:gaussian` and `cor:sparse` explicitly cite `Lemma~\ref{lemma:alpha}` in their proofs (`\emph{Proof:}` / `\emph{Sketch proof:}` rather than `\begin{proof}...\end{proof}`). *Actionable fix:* broaden candidate-dependency scanning to recognize informal proof headers (`\noindent\emph{Proof}`, `\emph{Sketch proof:}`, etc.) ending at `\qed` or the next environment/section.

## 2. Mathematical Discrepancies & Refuted Claims

- **Representing a formally refuted manuscript claim (`cor:sparse`):** Proof Atlas natively supports `closed`, `conditional`, `open`, `drafted`, `attempted`, and `blocked`, but has no dedicated `refuted` / `counterexample` status or `verify_ci.py` support for verifying a Lean refutation theorem (`¬ Statements.cor_sparse`) as a first-class CI-verified badge. *Actionable suggestion:* add a first-class `refuted` status (with `refutation` audit receipt checking `¬ Expected` against `Statements/`, re-verified in `verify_ci.py` and displayed as a distinct **Refuted (Lean counterexample)** badge in the explorer and `VERIFICATION.md`).

## 3. Assembly & Audit Tooling (`atlas.py assemble`)

- **Silent character iteration when `assembly.statements` / `assembly.routine` is a string:** Passing `"statements": "Statements"` instead of `"statements": ["Statements"]` inside `work[label].assembly` caused `atlas.py assemble --audit` to iterate over the characters of `"Statements"` and fail with `[Errno 2] No such file or directory: '.../lean/S'`. *Actionable fix:* normalize string values to single-element lists (`[val] if isinstance(val, str) else list(val)`) or validate with an explicit type error.

## 4. Hosting & Paranoid CI Configuration (`hosting.py`)

- **`--github` and `--lean-ci` are mutually exclusive in `hosting.py`:** Running `hosting.py PROJECT --github OWNER/REPO --visibility public --pages --lean-ci --lean-ci-level paranoid` fails with `argument --lean-ci: not allowed with argument --github`, requiring two separate invocations (`--github ... --pages`, then `--lean-ci --lean-ci-level paranoid`). *Actionable fix:* allow `--lean-ci` / `--no-lean-ci` alongside `--github` in a single setup command so scripted and documented invocations work in one step.
- **Workflow filename mismatch (`references/github-pages.yml` vs `.github/workflows/pages.yml`):** The template in `SKILL.md` is located at `references/github-pages.yml`, which naturally leads agents to install it as `.github/workflows/github-pages.yml`, but `hosting.py --publish` hardcodes `.github/workflows/pages.yml` (lines 76 and 104). *Actionable fix:* either rename `references/github-pages.yml` to `references/pages.yml` (or detect either filename in `hosting.py`) and state the exact destination `.github/workflows/pages.yml` explicitly in `SKILL.md`.
