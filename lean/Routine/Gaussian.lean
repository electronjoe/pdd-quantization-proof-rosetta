import Prelude

open MeasureTheory Filter Topology
open scoped Matrix

namespace Routine

/-- For any symmetric positive-definite `S : Matrix (Fin N) (Fin N) ℝ` and any `c > 0`,
`∫⁻ x, ENNReal.ofReal (exp (-c * ⟨x, S⁻¹ x⟩)) = ENNReal.ofReal ((π / c)^(N/2) * √(det S))`. -/
lemma gaussian_quad_lintegral {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    {c : ℝ} (hc : 0 < c) :
    ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (Real.exp (-c * dotProduct x (S⁻¹.mulVec x))) =
      ENNReal.ofReal ((Real.pi / c) ^ ((N : ℝ) / 2) * Real.sqrt S.det) := by
  have hH : S.IsHermitian := hS.isHermitian
  let lam : Fin N → ℝ := hH.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := hS.eigenvalues_pos
  let U : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hUU : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hUUt : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.comp_def]
      using hs
  have hSinv : S⁻¹ = U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
    have hmul : S * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) = 1 := by
      rw [hspec]
      calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ)
          = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i => (lam i)⁻¹)) * Uᵀ := by
              simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * Uᵀ := by
              rw [hUUt, Matrix.mul_one]
        _ = U * (1 : Matrix (Fin N) (Fin N) ℝ) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have h1 : Matrix.diagonal (fun i => lam i * (lam i)⁻¹) = 1 := by
                rw [← Matrix.diagonal_one]
                congr 1; ext i; exact mul_inv_cancel₀ (hlam_pos i).ne'
              rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hUU]
    exact Matrix.inv_eq_right_inv hmul
  let M : Matrix (Fin N) (Fin N) ℝ := U * Matrix.diagonal (fun i => Real.sqrt (lam i))
  have hMtSinvM : Mᵀ * S⁻¹ * M = 1 := by
    dsimp [M]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hSinv]
    calc (Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ) *
          (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) *
          (U * Matrix.diagonal (fun i => Real.sqrt (lam i)))
        = Matrix.diagonal (fun i => Real.sqrt (lam i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i => (lam i)⁻¹) * (Uᵀ * U) *
          Matrix.diagonal (fun i => Real.sqrt (lam i)) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => Real.sqrt (lam i)) *
          Matrix.diagonal (fun i => (lam i)⁻¹) *
          Matrix.diagonal (fun i => Real.sqrt (lam i)) := by
            rw [hUUt, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 1; ext i
            have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
              Real.mul_self_sqrt (hlam_pos i).le
            calc Real.sqrt (lam i) * (lam i)⁻¹ * Real.sqrt (lam i)
                = (Real.sqrt (lam i) * Real.sqrt (lam i)) * (lam i)⁻¹ := by ring
              _ = lam i * (lam i)⁻¹ := by rw [hsq]
              _ = 1 := mul_inv_cancel₀ (hlam_pos i).ne'
  have hdetU_abs : |U.det| = 1 := by
    have hsq : U.det ^ 2 = 1 := by
      calc U.det ^ 2 = U.det * Uᵀ.det := by rw [Matrix.det_transpose, sq]
        _ = (U * Uᵀ).det := (Matrix.det_mul U Uᵀ).symm
        _ = 1 := by rw [hUU, Matrix.det_one]
    have h1 : |U.det| ^ 2 = 1 := by rw [sq_abs, hsq]
    nlinarith [abs_nonneg U.det]
  have hdetM_abs : |M.det| = Real.sqrt S.det := by
    dsimp [M]
    have hdet : S.det = ∏ i, lam i := by
      simpa [lam] using hH.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_diagonal, abs_mul, hdetU_abs, one_mul,
        abs_of_nonneg (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _),
        ← Real.sqrt_prod _ (fun i _ => (hlam_pos i).le), hdet]
  have hdetM_pos : 0 < |M.det| := by
    rw [hdetM_abs]
    exact Real.sqrt_pos.mpr hS.det_pos
  have hdetM_ne : M.det ≠ 0 := abs_ne_zero.mp hdetM_pos.ne'
  -- Change of variables x = M *ᵥ z via `Measure.map_linearMap_addHaar_eq_smul_addHaar`
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Matrix.toLin' M
  have hf_det : LinearMap.det f = M.det := LinearMap.det_toLin' M
  have hf_det_ne : LinearMap.det f ≠ 0 := by rw [hf_det]; exact hdetM_ne
  have hmap : Measure.map f volume = ENNReal.ofReal |M.det|⁻¹ • volume := by
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin N → ℝ))) hf_det_ne
    simpa [hf_det] using hm
  have hmeas_g : Measurable (fun x : Fin N → ℝ =>
      ENNReal.ofReal (Real.exp (-c * dotProduct x (S⁻¹.mulVec x)))) := by
    have hcont : Continuous (fun x : Fin N → ℝ =>
        Real.exp (-c * dotProduct x (S⁻¹.mulVec x))) := by
      refine Real.continuous_exp.comp (continuous_const.mul ?_)
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact hcont.measurable.ennreal_ofReal
  have hl_map :
      ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (Real.exp (-c * dotProduct (f z) (S⁻¹.mulVec (f z)))) =
      ENNReal.ofReal |M.det|⁻¹ *
        ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (Real.exp (-c * dotProduct x (S⁻¹.mulVec x))) := by
    have h1 := lintegral_map (μ := (volume : Measure (Fin N → ℝ))) hmeas_g
      (f.continuous_of_finiteDimensional.measurable)
    rw [hmap, lintegral_smul_measure] at h1
    exact h1.symm
  have hquad : ∀ z : Fin N → ℝ,
      dotProduct (f z) (S⁻¹.mulVec (f z)) = ∑ i : Fin N, (z i) ^ 2 := by
    intro z
    change (M *ᵥ z) ⬝ᵥ (S⁻¹ *ᵥ (M *ᵥ z)) = _
    calc (M *ᵥ z) ⬝ᵥ (S⁻¹ *ᵥ (M *ᵥ z))
        = (z ᵥ* Mᵀ) ⬝ᵥ (S⁻¹ *ᵥ (M *ᵥ z)) := by rw [Matrix.vecMul_transpose]
      _ = z ⬝ᵥ (Mᵀ *ᵥ (S⁻¹ *ᵥ (M *ᵥ z))) := (Matrix.dotProduct_mulVec z Mᵀ (S⁻¹ *ᵥ (M *ᵥ z))).symm
      _ = z ⬝ᵥ ((Mᵀ * S⁻¹ * M) *ᵥ z) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ∑ i : Fin N, (z i) ^ 2 := by
            rw [hMtSinvM, Matrix.one_mulVec]; simp [dotProduct, sq]
  have hprod_eval :
      ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (Real.exp (-c * dotProduct (f z) (S⁻¹.mulVec (f z)))) =
      ENNReal.ofReal ((Real.pi / c) ^ ((N : ℝ) / 2)) := by
    have heq : (fun z : Fin N → ℝ =>
        ENNReal.ofReal (Real.exp (-c * dotProduct (f z) (S⁻¹.mulVec (f z))))) =
        fun z => ENNReal.ofReal (∏ i : Fin N, Real.exp (-c * (z i) ^ 2)) := by
      ext z
      rw [hquad z, Finset.mul_sum, Real.exp_sum]
    rw [heq]
    have hint1 : Integrable (fun t : ℝ => Real.exp (-c * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq hc
    have hintN : Integrable (fun z : Fin N → ℝ => ∏ i : Fin N, Real.exp (-c * (z i) ^ 2)) volume := by
      have : (volume : Measure (Fin N → ℝ)) = Measure.pi fun _ : Fin N => (volume : Measure ℝ) := rfl
      rw [this]
      exact Integrable.fintype_prod (f := fun (_ : Fin N) (t : ℝ) => Real.exp (-c * t ^ 2))
        (fun _ => hint1)
    rw [← ofReal_integral_eq_lintegral_ofReal hintN
          (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
    rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-c * t ^ 2)),
        integral_gaussian c]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos Real.pi_pos hc).le]
    simp only [Fintype.card_fin]
    congr 1; ring
  -- Multiply both sides of `hl_map` by `ENNReal.ofReal |M.det|`
  have hcancel : ENNReal.ofReal |M.det| * ENNReal.ofReal |M.det|⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hdetM_pos.le, mul_inv_cancel₀ hdetM_pos.ne', ENNReal.ofReal_one]
  calc
    ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (Real.exp (-c * dotProduct x (S⁻¹.mulVec x)))
        = ENNReal.ofReal |M.det| * (ENNReal.ofReal |M.det|⁻¹ *
            ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (Real.exp (-c * dotProduct x (S⁻¹.mulVec x)))) := by
          rw [← mul_assoc, hcancel, one_mul]
    _ = ENNReal.ofReal |M.det| * ENNReal.ofReal ((Real.pi / c) ^ ((N : ℝ) / 2)) := by
          rw [← hl_map, hprod_eval]
    _ = ENNReal.ofReal ((Real.pi / c) ^ ((N : ℝ) / 2) * Real.sqrt S.det) := by
          rw [hdetM_abs, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm]

end Routine
