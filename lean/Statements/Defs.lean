import Prelude

open MeasureTheory Filter Topology

namespace Statements

/-- The `ℓ_p` norm on `ℝ^N` (`1 ≤ p ≤ ∞`) via Mathlib's `PiLp`. -/
noncomputable def lpNorm {N : ℕ} (p : ENNReal) (x : Fin N → ℝ) : ℝ :=
  ‖(WithLp.equiv p (Fin N → ℝ)).symm x‖

/-- Mean-squared error (squared Euclidean) distortion `‖x - y‖₂²` on `ℝ^N`. -/
def mseDist {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (x i - y i) ^ 2

/-- Pairwise distortion distribution (PDD) `F̃_{μ, ρ}(r) = P_{X₁, X₂ ~ μ}[ρ(X₁, X₂) ≤ r]`. -/
noncomputable def pdd {N : ℕ} (μ : Measure (Fin N → ℝ))
    (ρ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (r : ℝ) : ℝ :=
  ((μ.prod μ) {p : (Fin N → ℝ) × (Fin N → ℝ) | ρ p.1 p.2 ≤ r}).toReal

/-- Minimum distortion from a vector `x` to a nonempty `L`-codeword codebook `c`. -/
noncomputable def codebookMin {N L : ℕ} (hL : 0 < L)
    (ρ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (x : Fin N → ℝ)
    (c : Fin L → (Fin N → ℝ)) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩) (fun n => ρ x (c n))

/-- Expected random codebook quantization distortion `μ_L = E_{C ~ μ^L}[E_{X ~ μ}[min_n ρ(X, C_n)]]`
valued in `ℝ≥0∞` (so no unstated integrability hypothesis is needed). -/
noncomputable def expectedRcqDistortion {N L : ℕ} (hL : 0 < L)
    (μ : Measure (Fin N → ℝ)) (ρ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) : ENNReal :=
  ∫⁻ c : Fin L → (Fin N → ℝ),
    ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (codebookMin hL ρ x c) ∂μ
    ∂(Measure.pi fun _ : Fin L => μ)

/-- Euler Beta function `B(x, y) = Γ(x) Γ(y) / Γ(x + y)`. -/
noncomputable def betaFun (x y : ℝ) : ℝ :=
  Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)

/-- Density `p_Y(y) = ∫ p_X(x) p_X(x - y) dx` of `Y = X₁ - X₂` for a symmetric density `p_X`. -/
noncomputable def diffDensity {N : ℕ} (pX : (Fin N → ℝ) → ℝ) (y : Fin N → ℝ) : ℝ :=
  ∫ x : Fin N → ℝ, pX x * pX (x - y)

/-- Zero-mean multivariate Gaussian density `𝒩(0, S)` on `ℝ^N`. -/
noncomputable def mvGaussianDensity {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(N : ℝ) / 2) * (S.det) ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * dotProduct x (S⁻¹.mulVec x))

/-- Zero-mean multivariate Gaussian measure `𝒩(0, S)` on `ℝ^N`. -/
noncomputable def mvGaussianMeasure {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) :
    Measure (Fin N → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (mvGaussianDensity S x))

/-- Coordinate marginal for a `k`-sparse Gaussian vector conditioned on support `S`:
`𝒩(0, σ²)` on `i ∈ S`, point mass `δ₀` on `i ∉ S`. -/
noncomputable def sparseCoordMeasure {N : ℕ} (S : Finset (Fin N)) (σ : ℝ) (i : Fin N) :
    Measure ℝ :=
  if i ∈ S then ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ else Measure.dirac 0

/-- Distribution of a uniformly supported `k`-sparse Gaussian vector in `ℝ^N`
with i.i.d. `𝒩(0, σ²)` non-zero entries. -/
noncomputable def kSparseMeasure (N k : ℕ) (σ : ℝ) : Measure (Fin N → ℝ) :=
  ((Nat.choose N k : ENNReal)⁻¹) •
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      Measure.pi (sparseCoordMeasure S σ)

end Statements
