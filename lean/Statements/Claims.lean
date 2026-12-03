import Statements.Defs

open MeasureTheory Filter Topology

namespace Statements

/-- **Proposition 1 (`prop:dim_bound`)**: For distortion functions `ρ(x, y) = ‖x - y‖_p^ν`
(`1 ≤ p ≤ ∞`, `ν > 0`), if both the pairwise dimension limit `d_P` and the Wu–Verdú
ball-probability limit for the Rényi information dimension `d_I` exist, then `ν * d_P ≤ d_I`. -/
def prop_dim_bound : Prop :=
  ∀ (N : ℕ) (p : ENNReal) [Fact (1 ≤ p)] (ν : ℝ),
    0 < ν →
    ∀ (μ : Measure (Fin N → ℝ)) [IsProbabilityMeasure μ] (dP dI : ℝ),
      (∀ᶠ r in 𝓝[>] (0 : ℝ),
        Integrable (fun x => Real.log ((μ {y | lpNorm p (x - y) ≤ r}).toReal)) μ) →
      Tendsto (fun r => Real.log (pdd μ (fun x y => (lpNorm p (x - y)) ^ ν) r) / Real.log r)
        (𝓝[>] 0) (𝓝 dP) →
      Tendsto (fun r => (∫ x, Real.log ((μ {y | lpNorm p (x - y) ≤ r}).toReal) ∂μ) / Real.log r)
        (𝓝[>] 0) (𝓝 dI) →
      ν * dP ≤ dI

/-- **Proposition 2 (`prop:pdd_rcq`)**: For a random codebook of `L ≥ 1` i.i.d. codewords
drawn from `μ` and any non-negative measurable distortion `ρ`, the expected distortion
satisfies `μ_L ≥ ∫₀^∞ (1 - F̃_{μ, ρ}(r))^L dr`. -/
def prop_pdd_rcq : Prop :=
  ∀ (N L : ℕ) (hL : 0 < L)
    (μ : Measure (Fin N → ℝ)) [IsProbabilityMeasure μ]
    (ρ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ),
    Measurable (Function.uncurry ρ) →
    (∀ x y, 0 ≤ ρ x y) →
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - pdd μ ρ r) ^ L) ≤
      expectedRcqDistortion hL μ ρ

/-- **Lemma 1 (`lemma:alpha`)**: If `F̃_{μ, ρ}(r) ≤ β r^α` for `α, β > 0` and all `r ≥ 0`,
then `μ_L ≥ α⁻¹ β^(-1/α) B(L + 1, α⁻¹)`. -/
def lemma_alpha : Prop :=
  ∀ (N L : ℕ) (hL : 0 < L)
    (μ : Measure (Fin N → ℝ)) [IsProbabilityMeasure μ]
    (ρ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (α β : ℝ),
    Measurable (Function.uncurry ρ) →
    (∀ x y, 0 ≤ ρ x y) →
    0 < α → 0 < β →
    (∀ r, 0 ≤ r → pdd μ ρ r ≤ β * r ^ α) →
    ENNReal.ofReal (α⁻¹ * β ^ (-(1 / α)) * betaFun ((L : ℝ) + 1) α⁻¹) ≤
      expectedRcqDistortion hL μ ρ

/-- **Proposition 3 (`prop:sym`)**: For a symmetric probability density `p_X(-x) = p_X(x)`
with finite `E[p_X(X)] = ∫ p_X(x)² dx` and a non-negative measurable difference distortion
`ρ(x, y) = f(x - y)`, the difference density `p_Y` satisfies `p_Y(0) = E[p_X(X)]`,
`p_Y(y) ≤ p_Y(0)`, and `F̃_{μ, ρ}(r) ≤ p_Y(0) V_f(r)`. -/
def prop_sym : Prop :=
  ∀ (N : ℕ) (pX : (Fin N → ℝ) → ℝ) (f : (Fin N → ℝ) → ℝ),
    Measurable pX →
    (∀ x, 0 ≤ pX x) →
    (∫⁻ x, ENNReal.ofReal (pX x) = 1) →
    (∀ x, pX (-x) = pX x) →
    Integrable (fun x => pX x ^ 2) volume →
    Measurable f →
    (∀ x, 0 ≤ f x) →
    let μ := volume.withDensity (fun x => ENNReal.ofReal (pX x))
    diffDensity pX 0 = ∫ x, pX x ∂μ ∧
    (∀ y, diffDensity pX y ≤ diffDensity pX 0) ∧
    (∀ r, ENNReal.ofReal (pdd μ (fun x y => f (x - y)) r) ≤
      ENNReal.ofReal (diffDensity pX 0) * volume {y : Fin N → ℝ | f y ≤ r})

/-- **Corollary 1 (`cor:gaussian`)**: For a zero-mean multivariate Gaussian `𝒩(0, Σ)` on `ℝ^N`
(`N ≥ 1`, `Σ` symmetric positive definite) under MSE distortion,
`μ_L ≥ (8 / N) Γ(N / 2 + 1)^(2 / N) det(Σ)^(1 / N) B(L + 1, 2 / N)`. -/
def cor_gaussian : Prop :=
  ∀ (N L : ℕ) (hL : 0 < L)
    (S : Matrix (Fin N) (Fin N) ℝ),
    0 < N →
    S.PosDef →
    ENNReal.ofReal
      ((8 / (N : ℝ)) * (Real.Gamma ((N : ℝ) / 2 + 1)) ^ (2 / (N : ℝ)) *
        (S.det) ^ (1 / (N : ℝ)) * betaFun ((L : ℝ) + 1) (2 / (N : ℝ))) ≤
      expectedRcqDistortion hL (mvGaussianMeasure S) mseDist

/-- **Corollary 2 (`cor:sparse`)** (exact manuscript claim — refuted in `Proofs/CorSparseRefutation.lean`):
For a uniformly supported `k`-sparse Gaussian vector in `ℝ^N` (`N ≥ 2k`, `k ≥ 1`, `σ > 0`)
under MSE distortion, `μ_L ≥ (8 σ² / k) C(N, k) Γ(k / 2 + 1)^(2 / k) B(L + 1, 2 / k)`. -/
def cor_sparse : Prop :=
  ∀ (N k L : ℕ) (hL : 0 < L) (σ : ℝ),
    0 < k → 2 * k ≤ N → 0 < σ →
    ENNReal.ofReal
      ((8 * σ ^ 2 / (k : ℝ)) * (Nat.choose N k : ℝ) *
        (Real.Gamma ((k : ℝ) / 2 + 1)) ^ (2 / (k : ℝ)) *
        betaFun ((L : ℝ) + 1) (2 / (k : ℝ))) ≤
      expectedRcqDistortion hL (kSparseMeasure N k σ) mseDist

end Statements
