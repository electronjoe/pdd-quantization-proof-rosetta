import Statements
import Routine

open MeasureTheory Filter Topology

namespace Proofs

theorem prop_dim_bound : Statements.prop_dim_bound := by
  intro N p hp ν hν μ hμ dP dI hint hP hI
  have htend_rpow : Tendsto (fun r : ℝ => r ^ ν) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun r : ℝ => r ^ ν) 0 :=
        Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)
      have ht : Tendsto (fun r : ℝ => r ^ ν) (𝓝[>] 0) (𝓝 (0 ^ ν)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [Real.zero_rpow hν.ne'] at ht
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Real.rpow_pos_of_pos hr ν
  have hP_comp : Tendsto
      (fun r : ℝ => ν * (Real.log (Statements.pdd μ (fun x y => Statements.lpNorm p (x - y) ^ ν) (r ^ ν)) /
        Real.log (r ^ ν)))
      (𝓝[>] 0) (𝓝 (ν * dP)) :=
    (hP.comp htend_rpow).const_mul ν
  have hle_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ν * (Real.log (Statements.pdd μ (fun x y => Statements.lpNorm p (x - y) ^ ν) (r ^ ν)) /
        Real.log (r ^ ν)) ≤
      (∫ x, Real.log ((μ {y | Statements.lpNorm p (x - y) ≤ r}).toReal) ∂μ) / Real.log r := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hint, hIoo] with r hr_int hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := hr.2
    have hlog_neg : Real.log r < 0 := Real.log_neg hr0 hr1
    set g : (Fin N → ℝ) → ℝ := fun x => (μ {y | Statements.lpNorm p (x - y) ≤ r}).toReal
    have hS_meas : MeasurableSet {q : (Fin N → ℝ) × (Fin N → ℝ) | Statements.lpNorm p (q.1 - q.2) ≤ r} := by
      have hcont : Continuous (fun q : (Fin N → ℝ) × (Fin N → ℝ) => Statements.lpNorm p (q.1 - q.2)) := by
        unfold Statements.lpNorm
        exact continuous_norm.comp
          ((PiLp.continuous_toLp p (fun _ : Fin N => ℝ)).comp (continuous_fst.sub continuous_snd))
      exact isClosed_le hcont continuous_const |>.measurableSet
    have hg_meas : Measurable g :=
      (measurable_measure_prodMk_left hS_meas).ennreal_toReal
    have hg_nn : ∀ x, 0 ≤ g x := fun _ => ENNReal.toReal_nonneg
    have hg_le1 : ∀ x, g x ≤ 1 := fun x =>
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ)))
    have hg_int : Integrable g μ :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]
          exact hg_le1 x)
    have hg_pos : ∀ᵐ x ∂μ, 0 < g x := by
      filter_upwards [Routine.ae_measure_lpBall_pos p μ hr0] with x hx
      exact ENNReal.toReal_pos hx.ne' (measure_ne_top μ _)
    have hjensen : ∫ x, Real.log (g x) ∂μ ≤ Real.log (∫ x, g x ∂μ) :=
      Routine.integral_log_le_log_integral μ hg_int hr_int hg_pos
    have hint_eq : ∫ x, g x ∂μ =
        Statements.pdd μ (fun x y => Statements.lpNorm p (x - y) ^ ν) (r ^ ν) := by
      unfold Statements.pdd
      have hprod : (μ.prod μ) {q : (Fin N → ℝ) × (Fin N → ℝ) | Statements.lpNorm p (q.1 - q.2) ≤ r} =
          ∫⁻ x, μ {y | Statements.lpNorm p (x - y) ≤ r} ∂μ :=
        Measure.prod_apply hS_meas
      have hset : {q : (Fin N → ℝ) × (Fin N → ℝ) | Statements.lpNorm p (q.1 - q.2) ^ ν ≤ r ^ ν} =
          {q : (Fin N → ℝ) × (Fin N → ℝ) | Statements.lpNorm p (q.1 - q.2) ≤ r} := by
        ext q
        have hnn : 0 ≤ Statements.lpNorm p (q.1 - q.2) := norm_nonneg _
        exact Real.rpow_le_rpow_iff hnn hr0.le hν
      rw [hset, hprod]
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nn)
            hg_meas.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun x => ?_
      exact ENNReal.ofReal_toReal (measure_ne_top μ _)
    rw [hint_eq] at hjensen
    have hlog_rpow : Real.log (r ^ ν) = ν * Real.log r := Real.log_rpow hr0 ν
    rw [hlog_rpow]
    have hsimp : ν * (Real.log (Statements.pdd μ (fun x y => Statements.lpNorm p (x - y) ^ ν) (r ^ ν)) /
        (ν * Real.log r)) =
        Real.log (Statements.pdd μ (fun x y => Statements.lpNorm p (x - y) ^ ν) (r ^ ν)) / Real.log r := by
      field_simp [hν.ne', hlog_neg.ne]
    rw [hsimp, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right hjensen (inv_nonpos.mpr hlog_neg.le)
  exact le_of_tendsto_of_tendsto hP_comp hI hle_ev

end Proofs
