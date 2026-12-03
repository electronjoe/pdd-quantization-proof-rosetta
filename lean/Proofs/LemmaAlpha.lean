import Statements
import Routine

open MeasureTheory Filter Topology

namespace Proofs

theorem lemma_alpha (hRcq : Statements.prop_pdd_rcq) : Statements.lemma_alpha := by
  intro N L hL μ hμ ρ α β hρ_meas hρ_nn hα hβ hpdd
  set R := β ^ (-(1 / α))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hβ _
  have hβR : β * R ^ α = 1 := by
    dsimp [R]
    rw [← Real.rpow_mul hβ.le]
    have : -(1 / α) * α = -1 := by field_simp [hα.ne']
    rw [this, Real.rpow_neg_one, mul_inv_cancel₀ hβ.ne']
  have hrcq := hRcq N L hL μ ρ hρ_meas hρ_nn
  have hsub : Set.Ioo (0 : ℝ) R ⊆ Set.Ioi (0 : ℝ) := fun _ hr => hr.1
  have hnn : ∀ r ∈ Set.Ioo (0 : ℝ) R, 0 ≤ 1 - β * r ^ α := by
    intro r hr
    have hle : r ^ α ≤ R ^ α := Real.rpow_le_rpow hr.1.le hr.2.le hα.le
    have : β * r ^ α ≤ β * R ^ α := mul_le_mul_of_nonneg_left hle hβ.le
    linarith [hβR]
  have hint_cont : ContinuousOn (fun r : ℝ => (1 - β * r ^ α) ^ L) (Set.Icc (0 : ℝ) R) := by
    refine ContinuousOn.pow ?_ L
    refine continuousOn_const.sub (continuousOn_const.mul ?_)
    exact Real.continuous_rpow_const hα.le |>.continuousOn
  have hint_Ioo : IntegrableOn (fun r : ℝ => (1 - β * r ^ α) ^ L) (Set.Ioo (0 : ℝ) R) volume :=
    (hint_cont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hmono :
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal ((1 - β * r ^ α) ^ L) ≤
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Statements.pdd μ ρ r) ^ L) := by
    calc
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal ((1 - β * r ^ α) ^ L)
          ≤ ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal ((1 - Statements.pdd μ ρ r) ^ L) := by
            refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
            refine ENNReal.ofReal_le_ofReal ?_
            exact pow_le_pow_left₀ (hnn r hr) (by linarith [hpdd r hr.1.le]) L
      _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Statements.pdd μ ρ r) ^ L) :=
            lintegral_mono_set hsub
  have heval :
      ENNReal.ofReal (α⁻¹ * β ^ (-(1 / α)) * Statements.betaFun ((L : ℝ) + 1) α⁻¹) =
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal ((1 - β * r ^ α) ^ L) := by
    unfold Statements.betaFun
    rw [← Routine.integral_one_sub_mul_rpow_pow L hα hβ]
    exact ofReal_integral_eq_lintegral_ofReal hint_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun r hr => pow_nonneg (hnn r hr) L))
  exact heval.le.trans (hmono.trans hrcq)

end Proofs
