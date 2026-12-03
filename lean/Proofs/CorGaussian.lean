import Statements
import Routine

open MeasureTheory Filter Topology

namespace Proofs

theorem cor_gaussian (hSym : Statements.prop_sym) (hAlpha : Statements.lemma_alpha) :
    Statements.cor_gaussian := by
  intro N L hL S hN hS
  have hdet_pos : 0 < S.det := hS.det_pos
  set pX : (Fin N → ℝ) → ℝ := Statements.mvGaussianDensity S
  set C0 : ℝ := (2 * Real.pi) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hC0_pos : 0 < C0 := by
    dsimp [C0]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hdet_pos _)
  have hpX_meas : Measurable pX := by
    have hcont : Continuous pX := by
      unfold pX Statements.mvGaussianDensity
      refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ?_))
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact hcont.measurable
  have hpX_nn : ∀ x, 0 ≤ pX x := fun x =>
    mul_nonneg hC0_pos.le (Real.exp_pos _).le
  have hpX_sym : ∀ x, pX (-x) = pX x := fun x => by
    unfold pX Statements.mvGaussianDensity
    simp [Matrix.mulVec_neg]
  have hpX_prob : ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (pX x) = 1 := by
    have heq : (fun x : Fin N → ℝ => ENNReal.ofReal (pX x)) =
        fun x => ENNReal.ofReal C0 *
          ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * dotProduct x (S⁻¹.mulVec x))) := by
      ext x
      unfold pX Statements.mvGaussianDensity
      rw [← ENNReal.ofReal_mul hC0_pos.le]
    rw [heq, lintegral_const_mul _ (by
          have hcont : Continuous (fun x : Fin N → ℝ =>
              Real.exp (-(1 / 2 : ℝ) * dotProduct x (S⁻¹.mulVec x))) := by
            refine Real.continuous_exp.comp (continuous_const.mul ?_)
            simp only [dotProduct, Matrix.mulVec]
            fun_prop
          exact hcont.measurable.ennreal_ofReal),
        Routine.gaussian_quad_lintegral hS (by norm_num : (0 : ℝ) < 1 / 2),
        ← ENNReal.ofReal_mul hC0_pos.le]
    have hval : C0 * ((Real.pi / (1 / 2 : ℝ)) ^ ((N : ℝ) / 2) * Real.sqrt S.det) = 1 := by
      dsimp [C0]
      rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sqrt_eq_rpow]
      have h1 : (2 * Real.pi) ^ (-(N : ℝ) / 2) * (2 * Real.pi) ^ ((N : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity : 0 < 2 * Real.pi),
            show -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      have h2 : S.det ^ (-(1 : ℝ) / 2) * S.det ^ (1 / (2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hdet_pos]
        norm_num
      calc (2 * Real.pi) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            ((2 * Real.pi) ^ ((N : ℝ) / 2) * S.det ^ (1 / (2 : ℝ)))
          = ((2 * Real.pi) ^ (-(N : ℝ) / 2) * (2 * Real.pi) ^ ((N : ℝ) / 2)) *
            (S.det ^ (-(1 : ℝ) / 2) * S.det ^ (1 / (2 : ℝ))) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    rw [hval, ENNReal.ofReal_one]
  -- Compute `∫⁻ x, ENNReal.ofReal (pX x ^ 2)` -> both `hpX_sq` and `diffDensity pX 0`
  have hpX_sq_lint :
      ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (pX x ^ 2) =
        ENNReal.ofReal ((4 * Real.pi) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) := by
    have heq : (fun x : Fin N → ℝ => ENNReal.ofReal (pX x ^ 2)) =
        fun x => ENNReal.ofReal (C0 ^ 2) *
          ENNReal.ofReal (Real.exp (-(1 : ℝ) * dotProduct x (S⁻¹.mulVec x))) := by
      ext x
      rw [← ENNReal.ofReal_mul (sq_nonneg C0)]
      congr 1
      unfold pX Statements.mvGaussianDensity
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [heq, lintegral_const_mul _ (by
          have hcont : Continuous (fun x : Fin N → ℝ =>
              Real.exp (-(1 : ℝ) * dotProduct x (S⁻¹.mulVec x))) := by
            refine Real.continuous_exp.comp (continuous_const.mul ?_)
            simp only [dotProduct, Matrix.mulVec]
            fun_prop
          exact hcont.measurable.ennreal_ofReal),
        Routine.gaussian_quad_lintegral hS (by norm_num : (0 : ℝ) < 1),
        ← ENNReal.ofReal_mul (sq_nonneg C0)]
    congr 1
    dsimp [C0]
    rw [div_one, Real.sqrt_eq_rpow, mul_pow]
    have h1 : ((2 * Real.pi) ^ (-(N : ℝ) / 2)) ^ 2 * Real.pi ^ ((N : ℝ) / 2) =
        (4 * Real.pi) ^ (-(N : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi),
          show -(N : ℝ) / 2 * (2 : ℕ) = -(N : ℝ) by push_cast; ring,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le]
      have h24 : (2 : ℝ) ^ (-(N : ℝ)) = (4 : ℝ) ^ (-(N : ℝ) / 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have hpi : Real.pi ^ (-(N : ℝ)) * Real.pi ^ ((N : ℝ) / 2) = Real.pi ^ (-(N : ℝ) / 2) := by
        rw [← Real.rpow_add Real.pi_pos]
        congr 1; ring
      rw [h24, mul_assoc, hpi]
    have h2 : (S.det ^ (-(1 : ℝ) / 2)) ^ 2 * S.det ^ (1 / (2 : ℝ)) = S.det ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (S.det ^ _), ← Real.rpow_mul hdet_pos.le,
          ← Real.rpow_add hdet_pos]
      congr 1; push_cast; ring
    calc ((2 * Real.pi) ^ (-(N : ℝ) / 2)) ^ 2 * (S.det ^ (-(1 : ℝ) / 2)) ^ 2 *
          (Real.pi ^ ((N : ℝ) / 2) * S.det ^ (1 / (2 : ℝ)))
        = (((2 * Real.pi) ^ (-(N : ℝ) / 2)) ^ 2 * Real.pi ^ ((N : ℝ) / 2)) *
          ((S.det ^ (-(1 : ℝ) / 2)) ^ 2 * S.det ^ (1 / (2 : ℝ))) := by ring
      _ = (4 * Real.pi) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by rw [h1, h2]
  have hpX_sq : Integrable (fun x : Fin N → ℝ => pX x ^ 2) volume := by
    refine ⟨(hpX_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _), hpX_sq_lint]
    exact ENNReal.ofReal_lt_top
  have hpY0 : Statements.diffDensity pX 0 =
      (4 * Real.pi) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    unfold Statements.diffDensity
    have heq : (fun x : Fin N → ℝ => pX x * pX (x - 0)) = fun x => pX x ^ 2 := by
      ext x; simp [sq]
    rw [heq, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (hpX_meas.pow_const 2).aestronglyMeasurable,
        hpX_sq_lint]
    exact ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg hdet_pos.le _))
  -- Apply Proposition 3 (`hSym`) with `f z = ∑ i, (z i)^2`
  let f : (Fin N → ℝ) → ℝ := fun z => ∑ i : Fin N, (z i) ^ 2
  have hf_meas : Measurable f :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2
  have hf_nn : ∀ z, 0 ≤ f z := fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsym_res := hSym N pX f hpX_meas hpX_nn hpX_prob hpX_sym hpX_sq hf_meas hf_nn
  have hbound_pdd := hsym_res.2.2
  -- Verify `mvGaussianMeasure S` is a probability measure and `mseDist` is measurable & non-negative
  have : IsProbabilityMeasure (Statements.mvGaussianMeasure S) := ⟨by
    unfold Statements.mvGaussianMeasure
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hpX_prob⟩
  have hmse_eq : (fun x y : Fin N → ℝ => f (x - y)) = Statements.mseDist := by
    ext x y; rfl
  have hmse_meas : Measurable (Function.uncurry (Statements.mseDist (N := N))) := by
    unfold Statements.mseDist Function.uncurry
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  have hmse_nn : ∀ x y : Fin N → ℝ, 0 ≤ Statements.mseDist x y :=
    fun x y => Finset.sum_nonneg fun i _ => sq_nonneg _
  -- Power-law bound `pdd ≤ β * r^α` with `α = N / 2` and `β = (4π)^(-N/2) det(S)^(-1/2) * π^(N/2) / Γ(N/2 + 1)`
  set α : ℝ := (N : ℝ) / 2
  set β : ℝ :=
    ((4 * Real.pi) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
      (Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hG_pos : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hβ_pos : 0 < β := by
    dsimp [β]
    exact mul_pos
      (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hdet_pos _))
      (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) hG_pos)
  have hpdd_le : ∀ r : ℝ, 0 ≤ r → Statements.pdd (Statements.mvGaussianMeasure S) Statements.mseDist r ≤ β * r ^ α := by
    intro r hr
    have h1 := hbound_pdd r
    rw [hmse_eq, hpY0] at h1
    change ENNReal.ofReal (Statements.pdd (Statements.mvGaussianMeasure S) Statements.mseDist r) ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
        volume {y : Fin N → ℝ | ∑ i : Fin N, (y i) ^ 2 ≤ r} at h1
    rw [Routine.volume_mse_le hN hr,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg hdet_pos.le _))] at h1
    have hβr_nn : 0 ≤ β * r ^ α := mul_nonneg hβ_pos.le (Real.rpow_nonneg hr _)
    have hmul_eq : ((4 * Real.pi) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
        (Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1) * r ^ ((N : ℝ) / 2)) = β * r ^ α := by
      dsimp [α, β]; ring
    rw [hmul_eq] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hβr_nn).mp h1
  -- Apply Lemma 1 (`hAlpha`) and simplify the constant
  have hres := hAlpha N L hL (Statements.mvGaussianMeasure S) Statements.mseDist α β
    hmse_meas hmse_nn hα_pos hβ_pos hpdd_le
  have hconst_eq :
      α⁻¹ * β ^ (-(1 / α)) * Statements.betaFun ((L : ℝ) + 1) α⁻¹ =
      (8 / (N : ℝ)) * (Real.Gamma ((N : ℝ) / 2 + 1)) ^ (2 / (N : ℝ)) *
        (S.det) ^ (1 / (N : ℝ)) * Statements.betaFun ((L : ℝ) + 1) (2 / (N : ℝ)) := by
    have hαinv : α⁻¹ = 2 / (N : ℝ) := by dsimp [α]; field_simp [hN_pos.ne']
    have hβ_simp : β = (4 : ℝ) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        (Real.Gamma ((N : ℝ) / 2 + 1))⁻¹ := by
      dsimp [β]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le]
      have hpi : Real.pi ^ (-(N : ℝ) / 2) * Real.pi ^ ((N : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add Real.pi_pos,
            show -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      calc (4 : ℝ) ^ (-(N : ℝ) / 2) * Real.pi ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            (Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1))
          = (4 : ℝ) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            (Real.Gamma ((N : ℝ) / 2 + 1))⁻¹ *
            (Real.pi ^ (-(N : ℝ) / 2) * Real.pi ^ ((N : ℝ) / 2)) := by ring
        _ = _ := by rw [hpi, mul_one]
    have hβpow : β ^ (-(1 / α)) =
        4 * (Real.Gamma ((N : ℝ) / 2 + 1)) ^ (2 / (N : ℝ)) * S.det ^ (1 / (N : ℝ)) := by
      rw [show -(1 / α) = -(2 / (N : ℝ)) by rw [one_div, hαinv], hβ_simp,
          Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hdet_pos.le _))
            (inv_nonneg.mpr hG_pos.le),
          Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hdet_pos.le _),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
          ← Real.rpow_mul hdet_pos.le,
          Real.inv_rpow hG_pos.le, ← Real.rpow_neg hG_pos.le]
      have e1 : (-(N : ℝ) / 2) * (-(2 / (N : ℝ))) = 1 := by field_simp [hN_pos.ne']
      have e2 : (-(1 : ℝ) / 2) * (-(2 / (N : ℝ))) = 1 / (N : ℝ) := by field_simp [hN_pos.ne']
      have e3 : -(-(2 / (N : ℝ))) = 2 / (N : ℝ) := by ring
      rw [e1, e2, e3, Real.rpow_one]
      ring
    rw [hβpow, hαinv]
    ring
  rw [hconst_eq] at hres
  exact hres

end Proofs
