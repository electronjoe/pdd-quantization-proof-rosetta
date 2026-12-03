import Statements
import Routine

open MeasureTheory Filter Topology

namespace Proofs

theorem prop_sym : Statements.prop_sym := by
  intro N pX f hpX_meas hpX_nn hpX_prob _hpX_sym hpX_sq hf_meas _hf_nn
  set μ : Measure (Fin N → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (pX x))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hpX_prob⟩
  have hpart1 : Statements.diffDensity pX 0 = ∫ x, pX x ∂μ := by
    unfold Statements.diffDensity
    have hwd : ∫ x, pX x ∂μ = ∫ x, (ENNReal.ofReal (pX x)).toReal • pX x :=
      integral_withDensity_eq_integral_toReal_smul hpX_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) pX
    rw [hwd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hpX_nn x), smul_eq_mul]
  have hsq_shift : ∀ y : Fin N → ℝ, Integrable (fun x : Fin N → ℝ => pX (x - y) ^ 2) volume :=
    fun y => hpX_sq.comp_sub_right y
  have hprod_int : ∀ y : Fin N → ℝ, Integrable (fun x : Fin N → ℝ => pX x * pX (x - y)) volume := by
    intro y
    refine Integrable.mono' (hpX_sq.add (hsq_shift y))
      (hpX_meas.mul (hpX_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpX_nn x) (hpX_nn (x - y)))]
    change pX x * pX (x - y) ≤ pX x ^ 2 + pX (x - y) ^ 2
    nlinarith [sq_nonneg (pX x - pX (x - y))]
  have hpart2 : ∀ y : Fin N → ℝ, Statements.diffDensity pX y ≤ Statements.diffDensity pX 0 := by
    intro y
    have hnn : 0 ≤ ∫ x : Fin N → ℝ, (pX x - pX (x - y)) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hexpand : ∫ x : Fin N → ℝ, (pX x - pX (x - y)) ^ 2 =
        (∫ x, pX x ^ 2) - 2 * (∫ x, pX x * pX (x - y)) + ∫ x, pX (x - y) ^ 2 := by
      have heq : (fun x : Fin N → ℝ => (pX x - pX (x - y)) ^ 2) =
          fun x => (pX x ^ 2 - 2 * (pX x * pX (x - y))) + pX (x - y) ^ 2 := by
        ext x; ring
      have hsub_int : Integrable (fun x : Fin N → ℝ => pX x ^ 2 - 2 * (pX x * pX (x - y))) volume :=
        hpX_sq.sub ((hprod_int y).const_mul 2)
      rw [heq,
          integral_add hsub_int (hsq_shift y),
          integral_sub hpX_sq ((hprod_int y).const_mul 2),
          integral_const_mul]
    have hshift_eq : ∫ x : Fin N → ℝ, pX (x - y) ^ 2 = ∫ x : Fin N → ℝ, pX x ^ 2 :=
      integral_sub_right_eq_self (fun x => pX x ^ 2) y
    have hpY0 : Statements.diffDensity pX 0 = ∫ x, pX x ^ 2 := by
      unfold Statements.diffDensity
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [sq]
    rw [hexpand, hshift_eq] at hnn
    unfold Statements.diffDensity at hpY0 ⊢
    linarith
  have hpart3 : ∀ r : ℝ,
      ENNReal.ofReal (Statements.pdd μ (fun x y => f (x - y)) r) ≤
        ENNReal.ofReal (Statements.diffDensity pX 0) * volume {y : Fin N → ℝ | f y ≤ r} := by
    intro r
    unfold Statements.pdd
    have hSr : MeasurableSet {q : (Fin N → ℝ) × (Fin N → ℝ) | f (q.1 - q.2) ≤ r} :=
      measurableSet_le (hf_meas.comp (measurable_fst.sub measurable_snd)) measurable_const
    have hVr : MeasurableSet {y : Fin N → ℝ | f y ≤ r} :=
      measurableSet_le hf_meas measurable_const
    rw [ENNReal.ofReal_toReal (measure_ne_top (μ.prod μ) _), Measure.prod_apply hSr]
    have hinner : ∀ x : Fin N → ℝ,
        μ {z : Fin N → ℝ | f (x - z) ≤ r} =
          ∫⁻ y in {y : Fin N → ℝ | f y ≤ r}, ENNReal.ofReal (pX (x - y)) := by
      intro x
      have hSx : MeasurableSet {z : Fin N → ℝ | f (x - z) ≤ r} :=
        measurableSet_le (hf_meas.comp (measurable_const.sub measurable_id)) measurable_const
      rw [withDensity_apply _ hSx,
          ← lintegral_indicator hSx, ← lintegral_indicator hVr]
      have hmp : MeasurePreserving (fun y : Fin N → ℝ => x - y) volume volume :=
        Measure.measurePreserving_sub_left volume x
      rw [← hmp.lintegral_comp_emb (Homeomorph.subLeft x).measurableEmbedding]
      refine lintegral_congr fun y => ?_
      simp [Set.indicator]
    have hmeas_g : Measurable (fun x : Fin N → ℝ => μ {z : Fin N → ℝ | f (x - z) ≤ r}) :=
      measurable_measure_prodMk_left hSr
    change ∫⁻ x : Fin N → ℝ, μ {z : Fin N → ℝ | f (x - z) ≤ r} ∂μ ≤ _
    rw [lintegral_withDensity_eq_lintegral_mul _ hpX_meas.ennreal_ofReal hmeas_g]
    simp_rw [hinner]
    have hmul_in : ∀ x : Fin N → ℝ,
        ENNReal.ofReal (pX x) * (∫⁻ y in {y : Fin N → ℝ | f y ≤ r}, ENNReal.ofReal (pX (x - y))) =
        ∫⁻ y in {y : Fin N → ℝ | f y ≤ r}, ENNReal.ofReal (pX x * pX (x - y)) := by
      intro x
      have hsub_meas : Measurable (fun y : Fin N → ℝ => ENNReal.ofReal (pX (x - y))) :=
        (hpX_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal
      rw [← lintegral_const_mul _ hsub_meas]
      refine lintegral_congr fun y => ?_
      exact (ENNReal.ofReal_mul (hpX_nn x)).symm
    have hrew :
        (∫⁻ x : Fin N → ℝ,
          ENNReal.ofReal (pX x) *
            ∫⁻ y in {y : Fin N → ℝ | f y ≤ r}, ENNReal.ofReal (pX (x - y))) =
        ∫⁻ x : Fin N → ℝ,
          ∫⁻ y in {y : Fin N → ℝ | f y ≤ r}, ENNReal.ofReal (pX x * pX (x - y)) :=
      lintegral_congr hmul_in
    change ∫⁻ x : Fin N → ℝ,
      ENNReal.ofReal (pX x) *
        ∫⁻ y in {y : Fin N → ℝ | f y ≤ r}, ENNReal.ofReal (pX (x - y)) ≤ _
    rw [hrew]
    have hmeas_xy : Measurable (fun q : (Fin N → ℝ) × (Fin N → ℝ) =>
        ENNReal.ofReal (pX q.1 * pX (q.1 - q.2))) :=
      ((hpX_meas.comp measurable_fst).mul
        (hpX_meas.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal
    rw [lintegral_lintegral_swap hmeas_xy.aemeasurable]
    have hbound : ∀ y : Fin N → ℝ,
        ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (pX x * pX (x - y)) ≤
          ENNReal.ofReal (Statements.diffDensity pX 0) := by
      intro y
      rw [← ofReal_integral_eq_lintegral_ofReal (hprod_int y)
            (Filter.Eventually.of_forall fun x => mul_nonneg (hpX_nn x) (hpX_nn (x - y)))]
      exact ENNReal.ofReal_le_ofReal (hpart2 y)
    calc
      ∫⁻ y in {y : Fin N → ℝ | f y ≤ r},
          ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (pX x * pX (x - y))
          ≤ ∫⁻ _ in {y : Fin N → ℝ | f y ≤ r}, ENNReal.ofReal (Statements.diffDensity pX 0) :=
            setLIntegral_mono' hVr fun y _ => hbound y
      _ = ENNReal.ofReal (Statements.diffDensity pX 0) * volume {y : Fin N → ℝ | f y ≤ r} := by
            rw [setLIntegral_const]
  exact ⟨hpart1, hpart2, hpart3⟩

end Proofs
