import Statements
import Routine

open MeasureTheory Filter Topology

namespace Proofs

private lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => s.inf' hs (fun i => f i x)) := by
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a t hat ih =>
    by_cases ht : t.Nonempty
    · have hEq : (fun x => (Finset.cons a t hat).inf' hs (fun i => f i x)) =
          fun x => min (f a x) (t.inf' ht (fun i => f i x)) := by
        ext x
        rw [Finset.inf'_cons ht]
      rw [hEq]
      exact (hf a (Finset.mem_cons_self a t)).min
        (ih ht fun i hi => hf i (Finset.mem_cons_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_cons_self a ∅)

theorem prop_pdd_rcq : Statements.prop_pdd_rcq := by
  intro N L hL μ hμ ρ hρ_meas hρ_nn
  set μL : Measure (Fin L → (Fin N → ℝ)) := Measure.pi fun _ : Fin L => μ
  have hcode_meas : Measurable (fun p : (Fin L → (Fin N → ℝ)) × (Fin N → ℝ) =>
      Statements.codebookMin hL ρ p.2 p.1) := by
    unfold Statements.codebookMin
    exact measurable_finset_inf' Finset.univ _
      (fun n (p : (Fin L → (Fin N → ℝ)) × (Fin N → ℝ)) => ρ p.2 (p.1 n))
      (fun n _ => hρ_meas.comp (measurable_snd.prodMk ((measurable_pi_apply n).comp measurable_fst)))
  have hswap1 : Statements.expectedRcqDistortion hL μ ρ =
      ∫⁻ x : Fin N → ℝ, ∫⁻ c : Fin L → (Fin N → ℝ),
        ENNReal.ofReal (Statements.codebookMin hL ρ x c) ∂μL ∂μ := by
    unfold Statements.expectedRcqDistortion
    exact lintegral_lintegral_swap (hcode_meas.ennreal_ofReal.aemeasurable)
  rw [hswap1]
  have hlayer : ∀ x : Fin N → ℝ,
      ∫⁻ c : Fin L → (Fin N → ℝ), ENNReal.ofReal (Statements.codebookMin hL ρ x c) ∂μL =
      ∫⁻ r in Set.Ioi (0 : ℝ), (μ {y : Fin N → ℝ | r < ρ x y}) ^ L := by
    intro x
    have hf_meas : Measurable (fun c : Fin L → (Fin N → ℝ) => Statements.codebookMin hL ρ x c) :=
      hcode_meas.comp (measurable_id.prodMk measurable_const)
    have hf_nn : 0 ≤ᵐ[μL] fun c => Statements.codebookMin hL ρ x c :=
      Filter.Eventually.of_forall fun c => by
        unfold Statements.codebookMin
        exact Finset.le_inf' _ _ fun n _ => hρ_nn x (c n)
    rw [lintegral_eq_lintegral_meas_lt μL hf_nn hf_meas.aemeasurable]
    refine lintegral_congr fun r => ?_
    have hset : {c : Fin L → (Fin N → ℝ) | r < Statements.codebookMin hL ρ x c} =
        Set.univ.pi (fun _ : Fin L => {y : Fin N → ℝ | r < ρ x y}) := by
      ext c
      simp [Statements.codebookMin, Finset.lt_inf'_iff]
    rw [hset, Measure.pi_pi]
    simp
  simp_rw [hlayer]
  have hmeas_rx : Measurable (fun p : (Fin N → ℝ) × ℝ => (μ {y : Fin N → ℝ | p.2 < ρ p.1 y}) ^ L) := by
    have hS : MeasurableSet {q : ((Fin N → ℝ) × ℝ) × (Fin N → ℝ) | q.1.2 < ρ q.1.1 q.2} :=
      measurableSet_lt (measurable_snd.comp measurable_fst)
        (hρ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact (measurable_measure_prodMk_left hS).pow_const L
  rw [lintegral_lintegral_swap hmeas_rx.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun r _ => ?_
  set g : (Fin N → ℝ) → ℝ := fun x => (μ {y : Fin N → ℝ | r < ρ x y}).toReal
  have hSr_meas : MeasurableSet {q : (Fin N → ℝ) × (Fin N → ℝ) | r < ρ q.1 q.2} :=
    measurableSet_lt measurable_const hρ_meas
  have hg_meas : Measurable g :=
    (measurable_measure_prodMk_left hSr_meas).ennreal_toReal
  have hg_nn : ∀ x, 0 ≤ g x := fun _ => ENNReal.toReal_nonneg
  have hg_le1 : ∀ x, g x ≤ 1 := fun x =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ)))
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]; exact hg_le1 x)
  have hgL_int : Integrable (fun x => (g x) ^ L) μ :=
    Integrable.of_bound (hg_meas.pow_const L).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hg_nn x) L)]
        exact pow_le_one₀ (hg_nn x) (hg_le1 x))
  have hmean : ∫ x, g x ∂μ = 1 - Statements.pdd μ ρ r := by
    have hprod : (μ.prod μ) {q : (Fin N → ℝ) × (Fin N → ℝ) | r < ρ q.1 q.2} =
        ∫⁻ x, μ {y : Fin N → ℝ | r < ρ x y} ∂μ :=
      Measure.prod_apply hSr_meas
    have hcompl : {q : (Fin N → ℝ) × (Fin N → ℝ) | r < ρ q.1 q.2} =
        {q : (Fin N → ℝ) × (Fin N → ℝ) | ρ q.1 q.2 ≤ r}ᶜ := by
      ext q; simp [not_le]
    have hle_meas : MeasurableSet {q : (Fin N → ℝ) × (Fin N → ℝ) | ρ q.1 q.2 ≤ r} :=
      measurableSet_le hρ_meas measurable_const
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nn)
          hg_meas.aestronglyMeasurable]
    have hl : ∫⁻ x, ENNReal.ofReal (g x) ∂μ =
        (μ.prod μ) {q : (Fin N → ℝ) × (Fin N → ℝ) | r < ρ q.1 q.2} := by
      rw [hprod]
      refine lintegral_congr fun x => ENNReal.ofReal_toReal (measure_ne_top μ _)
    rw [hl, hcompl, prob_compl_eq_one_sub hle_meas,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
    simp [Statements.pdd]
  have hjensen := Routine.pow_integral_le_integral_pow μ L hg_nn hg_int hgL_int
  rw [hmean] at hjensen
  calc
    ENNReal.ofReal ((1 - Statements.pdd μ ρ r) ^ L)
        ≤ ENNReal.ofReal (∫ x, (g x) ^ L ∂μ) := ENNReal.ofReal_le_ofReal hjensen
    _ = ∫⁻ x, ENNReal.ofReal ((g x) ^ L) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hgL_int
            (Filter.Eventually.of_forall fun x => pow_nonneg (hg_nn x) L)
    _ = ∫⁻ x, (μ {y : Fin N → ℝ | r < ρ x y}) ^ L ∂μ := by
          refine lintegral_congr fun x => ?_
          rw [ENNReal.ofReal_pow (hg_nn x), ENNReal.ofReal_toReal (measure_ne_top μ _)]

end Proofs
