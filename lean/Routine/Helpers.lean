import Prelude

open MeasureTheory Filter Topology

namespace Routine

/-- For any probability measure `μ` on a second-countable space `Fin N → ℝ`,
every `μ`-almost every point has positive measure in every positive-radius `ℓ_p` ball. -/
lemma ae_measure_lpBall_pos {N : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (μ : Measure (Fin N → ℝ)) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂μ, 0 < μ {y | ‖(WithLp.equiv p (Fin N → ℝ)).symm (x - y)‖ ≤ r} := by
  let B := TopologicalSpace.countableBasis (Fin N → ℝ)
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis (Fin N → ℝ)
  have hB_basis := TopologicalSpace.isBasis_countableBasis (Fin N → ℝ)
  let Z : Set (Fin N → ℝ) := ⋃ (U ∈ B) (_ : μ U = 0), U
  have hZ : μ Z = 0 := by
    refine (measure_biUnion_null_iff hB_count).mpr ?_
    intro U _
    by_cases hU : μ U = 0
    · simp [hU]
    · simp [hU]
  have hae : ∀ᵐ x ∂μ, x ∉ Z := by
    rw [ae_iff]
    simpa [Set.compl_def] using hZ
  filter_upwards [hae] with x hx
  have hopen : IsOpen {y : Fin N → ℝ | ‖(WithLp.equiv p (Fin N → ℝ)).symm (x - y)‖ < r} := by
    have hcont : Continuous (fun y : Fin N → ℝ =>
        ‖(WithLp.equiv p (Fin N → ℝ)).symm (x - y)‖) := by
      have h1 : Continuous (fun y : Fin N → ℝ => (WithLp.equiv p (Fin N → ℝ)).symm (x - y)) :=
        (PiLp.continuous_toLp p (fun _ : Fin N => ℝ)).comp (continuous_const.sub continuous_id)
      exact continuous_norm.comp h1
    exact isOpen_lt hcont continuous_const
  have hx_mem : x ∈ {y : Fin N → ℝ | ‖(WithLp.equiv p (Fin N → ℝ)).symm (x - y)‖ < r} := by
    simpa using hr
  obtain ⟨U, hUB, hxU, hUsub⟩ := hB_basis.mem_nhds_iff.mp (hopen.mem_nhds hx_mem)
  have hμU_ne : μ U ≠ 0 := by
    intro h0
    exact hx (Set.mem_biUnion hUB (Set.mem_iUnion.mpr ⟨h0, hxU⟩))
  have hsub : U ⊆ {y : Fin N → ℝ | ‖(WithLp.equiv p (Fin N → ℝ)).symm (x - y)‖ ≤ r} :=
    hUsub.trans (fun y (hy : ‖(WithLp.equiv p (Fin N → ℝ)).symm (x - y)‖ < r) => le_of_lt hy)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hμU_ne) (measure_mono hsub)

/-- Elementary Jensen inequality for `Real.log` via the tangent line `log (t / c) ≤ t / c - 1`. -/
lemma integral_log_le_log_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg_int : Integrable g μ) (hlog_int : Integrable (fun x => Real.log (g x)) μ)
    (hg_pos : ∀ᵐ x ∂μ, 0 < g x) :
    ∫ x, Real.log (g x) ∂μ ≤ Real.log (∫ x, g x ∂μ) := by
  have hc_pos : 0 < ∫ x, g x ∂μ := by
    have hne : ∫ x, g x ∂μ ≠ 0 := by
      intro h0
      have h_ae0 : g =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hg_pos.mono fun x hx => le_of_lt hx) hg_int).mp h0
      have hfalse : ∀ᵐ x ∂μ, False := by
        filter_upwards [hg_pos, h_ae0] with x hx h0x
        simp [h0x] at hx
      rw [ae_iff] at hfalse
      simp at hfalse
    exact lt_of_le_of_ne (integral_nonneg_of_ae (hg_pos.mono fun x hx => le_of_lt hx)) hne.symm
  set c := ∫ x, g x ∂μ
  have hpt : ∀ᵐ x ∂μ, Real.log (g x) ≤ Real.log c + (g x / c - 1) := by
    filter_upwards [hg_pos] with x hx
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx hc_pos)
    rw [Real.log_div hx.ne' hc_pos.ne'] at h1
    linarith
  have hsub_int : Integrable (fun x => g x / c - 1) μ :=
    (hg_int.div_const c).sub (integrable_const (1 : ℝ))
  have hrhs_int : Integrable (fun x => Real.log c + (g x / c - 1)) μ :=
    (integrable_const (Real.log c)).add hsub_int
  have hrhs_eval : ∫ x, (Real.log c + (g x / c - 1)) ∂μ = Real.log c := by
    have h1 : ∫ x, (Real.log c + (g x / c - 1)) ∂μ =
        (∫ _ : α, Real.log c ∂μ) + ∫ x, (g x / c - 1) ∂μ :=
      integral_add (integrable_const (Real.log c)) hsub_int
    have h2 : ∫ x, (g x / c - 1) ∂μ = (∫ x, g x / c ∂μ) - ∫ _ : α, (1 : ℝ) ∂μ :=
      integral_sub (hg_int.div_const c) (integrable_const (1 : ℝ))
    rw [h1, h2, integral_div]
    simp [c, div_self hc_pos.ne']
  calc
    ∫ x, Real.log (g x) ∂μ
        ≤ ∫ x, (Real.log c + (g x / c - 1)) ∂μ := integral_mono_ae hlog_int hrhs_int hpt
    _ = Real.log c := hrhs_eval

/-- Supporting-tangent inequality for `t ↦ t^L` on `[0, ∞)`: `c^L + L c^(L-1) (t - c) ≤ t^L`. -/
lemma pow_tangent_le (L : ℕ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    c ^ L + (L : ℝ) * c ^ (L - 1) * (t - c) ≤ t ^ L := by
  induction L with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hstep : 0 ≤ t ^ (m + 1) - c ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * c ^ m * (t - c) := by
        have := ih
        simp only [Nat.add_sub_cancel] at this
        linarith
      have hdecomp :
          t ^ (m + 2) - c ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * c ^ (m + 1) * (t - c) =
          t * (t ^ (m + 1) - c ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * c ^ m * (t - c)) +
          ((m + 1 : ℕ) : ℝ) * c ^ m * (t - c) ^ 2 := by
        push_cast; ring
      have hnn : 0 ≤ t ^ (m + 2) - c ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * c ^ (m + 1) * (t - c) := by
        rw [hdecomp]
        have h1 : 0 ≤ t * (t ^ (m + 1) - c ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * c ^ m * (t - c)) :=
          mul_nonneg ht hstep
        have h2 : 0 ≤ ((m + 1 : ℕ) : ℝ) * c ^ m * (t - c) ^ 2 := by positivity
        linarith
      simp only [Nat.add_sub_cancel]
      linarith

/-- Elementary Jensen inequality for `t ↦ t^L` on non-negative integrable functions. -/
lemma pow_integral_le_integral_pow {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (L : ℕ) {g : α → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ)
    (hgL_int : Integrable (fun x => (g x) ^ L) μ) :
    (∫ x, g x ∂μ) ^ L ≤ ∫ x, (g x) ^ L ∂μ := by
  set c := ∫ x, g x ∂μ
  have hc : 0 ≤ c := integral_nonneg hg_nn
  have hpt : ∀ x, c ^ L + (L : ℝ) * c ^ (L - 1) * (g x - c) ≤ (g x) ^ L :=
    fun x => pow_tangent_le L hc (hg_nn x)
  have hsub_int : Integrable (fun x => g x - c) μ := hg_int.sub (integrable_const c)
  have hmul_int : Integrable (fun x => (L : ℝ) * c ^ (L - 1) * (g x - c)) μ :=
    hsub_int.const_mul _
  have hlhs_int : Integrable (fun x => c ^ L + (L : ℝ) * c ^ (L - 1) * (g x - c)) μ :=
    (integrable_const (c ^ L)).add hmul_int
  have hlhs_eval : ∫ x, (c ^ L + (L : ℝ) * c ^ (L - 1) * (g x - c)) ∂μ = c ^ L := by
    have h1 : ∫ x, (c ^ L + (L : ℝ) * c ^ (L - 1) * (g x - c)) ∂μ =
        (∫ _ : α, c ^ L ∂μ) + ∫ x, (L : ℝ) * c ^ (L - 1) * (g x - c) ∂μ :=
      integral_add (integrable_const (c ^ L)) hmul_int
    have h2 : ∫ x, (g x - c) ∂μ = (∫ x, g x ∂μ) - ∫ _ : α, c ∂μ :=
      integral_sub hg_int (integrable_const c)
    rw [h1, integral_const_mul, h2]
    simp [c]
  calc
    c ^ L = ∫ x, (c ^ L + (L : ℝ) * c ^ (L - 1) * (g x - c)) ∂μ := hlhs_eval.symm
    _ ≤ ∫ x, (g x) ^ L ∂μ := integral_mono hlhs_int hgL_int hpt

/-- Real Euler Beta integral identity `∫_0^1 (1 - t)^L * t^(u - 1) dt = Γ(L+1) Γ(u) / Γ(L+1+u)`. -/
lemma beta_integral_real (L : ℕ) {u : ℝ} (hu : 0 < u) :
    ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ L * t ^ (u - 1) =
      Real.Gamma ((L : ℝ) + 1) * Real.Gamma u / Real.Gamma ((L : ℝ) + 1 + u) := by
  have h1 : 0 < ((L : ℝ) + 1 : ℂ).re := by simp; positivity
  have h2 : 0 < (u : ℂ).re := by simpa using hu
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral h2 h1
  have hGne : Complex.Gamma ((u : ℂ) + ((L : ℝ) + 1 : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hbeta : Complex.betaIntegral (u : ℂ) ((L : ℝ) + 1 : ℂ) =
      Complex.Gamma (u : ℂ) * Complex.Gamma ((L : ℝ) + 1 : ℂ) /
        Complex.Gamma ((u : ℂ) + ((L : ℝ) + 1 : ℂ)) := by
    exact (eq_div_iff hGne).mpr (by rw [mul_comm]; exact hG.symm)
  have hre_rhs :
      (Complex.Gamma (u : ℂ) * Complex.Gamma ((L : ℝ) + 1 : ℂ) /
        Complex.Gamma ((u : ℂ) + ((L : ℝ) + 1 : ℂ))).re =
      Real.Gamma ((L : ℝ) + 1) * Real.Gamma u / Real.Gamma ((L : ℝ) + 1 + u) := by
    have hcast1 : Complex.Gamma (u : ℂ) = (Real.Gamma u : ℂ) :=
      Complex.Gamma_ofReal u
    have hcast2 : Complex.Gamma ((L : ℝ) + 1 : ℂ) = (Real.Gamma ((L : ℝ) + 1) : ℂ) := by
      have : ((L : ℝ) + 1 : ℂ) = (((L : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.Gamma_ofReal]
    have hcast3 : Complex.Gamma ((u : ℂ) + ((L : ℝ) + 1 : ℂ)) =
        (Real.Gamma ((L : ℝ) + 1 + u) : ℂ) := by
      have : (u : ℂ) + ((L : ℝ) + 1 : ℂ) = (((L : ℝ) + 1 + u : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.Gamma_ofReal]
    rw [hcast1, hcast2, hcast3]
    norm_cast
    ring
  have hre_lhs :
      (Complex.betaIntegral (u : ℂ) ((L : ℝ) + 1 : ℂ)).re =
        ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ L * t ^ (u - 1) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hre := Complex.reCLM.integral_comp_comm
      (φ := fun t : ℝ => (t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ (((L : ℝ) + 1 : ℂ) - 1))
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    have hint : Integrable
        (fun t : ℝ => (t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ (((L : ℝ) + 1 : ℂ) - 1))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hc := Complex.betaIntegral_convergent h2 h1
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hc
      exact hc
    rw [← Complex.reCLM_apply, ← hre hint]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [Complex.reCLM_apply]
    have h1' : (t : ℂ) ^ ((u : ℂ) - 1) = ((t ^ (u - 1) : ℝ) : ℂ) := by
      rw [show ((u : ℂ) - 1) = ((u - 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow ht.1.le]
    have h2' : (1 - (t : ℂ)) ^ (((L : ℝ) + 1 : ℂ) - 1) = (((1 - t) ^ L : ℝ) : ℂ) := by
      have hsub : ((L : ℝ) + 1 : ℂ) - 1 = (L : ℂ) := by push_cast; ring
      rw [hsub, Complex.cpow_natCast]
      push_cast; rfl
    rw [h1', h2']
    norm_cast
    ring
  rw [← hre_lhs, hbeta, hre_rhs]

/-- Change of variables `t = β * r^α` on `(0, β^(-1/α))` yielding the Beta integral. -/
lemma integral_one_sub_mul_rpow_pow (L : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ r in Set.Ioo (0 : ℝ) (β ^ (-(1 / α))), (1 - β * r ^ α) ^ L =
      α⁻¹ * β ^ (-(1 / α)) *
        (Real.Gamma ((L : ℝ) + 1) * Real.Gamma α⁻¹ / Real.Gamma ((L : ℝ) + 1 + α⁻¹)) := by
  set R := β ^ (-(1 / α))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hβ _
  have hβR : β * R ^ α = 1 := by
    dsimp [R]
    rw [← Real.rpow_mul hβ.le]
    have : -(1 / α) * α = -1 := by field_simp [hα.ne']
    rw [this, Real.rpow_neg_one, mul_inv_cancel₀ hβ.ne']
  let φ : ℝ → ℝ := fun t => R * t ^ α⁻¹
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (R * α⁻¹ * t ^ (α⁻¹ - 1)) (Set.Ioo 0 1) t := by
    intro t ht
    have hd : HasDerivAt (fun s : ℝ => s ^ α⁻¹) (α⁻¹ * t ^ (α⁻¹ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
    have hd2 : HasDerivAt φ (R * (α⁻¹ * t ^ (α⁻¹ - 1))) t := hd.const_mul R
    rw [← mul_assoc] at hd2
    exact hd2.hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := by
    intro s hs t ht hst
    have h1 : s ^ α⁻¹ = t ^ α⁻¹ := mul_left_cancel₀ hR_pos.ne' hst
    have h2 : (s ^ α⁻¹) ^ α = (t ^ α⁻¹) ^ α := by rw [h1]
    rw [← Real.rpow_mul hs.1.le, ← Real.rpow_mul ht.1.le, inv_mul_cancel₀ hα.ne',
        Real.rpow_one, Real.rpow_one] at h2
    exact h2
  have hφ_img : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) R := by
    ext r
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨mul_pos hR_pos (Real.rpow_pos_of_pos ht0 _), ?_⟩
      calc R * t ^ α⁻¹ < R * 1 ^ α⁻¹ :=
            mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht0.le ht1 (inv_pos.mpr hα)) hR_pos
        _ = R := by simp
    · rintro ⟨hr0, hrR⟩
      refine ⟨(r / R) ^ α, ⟨Real.rpow_pos_of_pos (div_pos hr0 hR_pos) _, ?_⟩, ?_⟩
      · calc (r / R) ^ α < 1 ^ α :=
              Real.rpow_lt_rpow (div_pos hr0 hR_pos).le ((div_lt_one hR_pos).mpr hrR) hα
          _ = 1 := Real.one_rpow _
      · dsimp [φ]
        rw [← Real.rpow_mul (div_pos hr0 hR_pos).le, mul_inv_cancel₀ hα.ne',
            Real.rpow_one, mul_div_cancel₀ _ hR_pos.ne']
  rw [← hφ_img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj]
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1,
      |R * α⁻¹ * t ^ (α⁻¹ - 1)| • (1 - β * (φ t) ^ α) ^ L =
      ∫ t in Set.Ioo (0 : ℝ) 1, (α⁻¹ * R) * ((1 - t) ^ L * t ^ (α⁻¹ - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hpos : 0 ≤ R * α⁻¹ * t ^ (α⁻¹ - 1) :=
      mul_nonneg (mul_nonneg hR_pos.le (inv_nonneg.mpr hα.le)) (Real.rpow_nonneg ht.1.le _)
    rw [smul_eq_mul, abs_of_nonneg hpos]
    have hφpow : β * (φ t) ^ α = t := by
      dsimp [φ]
      rw [Real.mul_rpow hR_pos.le (Real.rpow_nonneg ht.1.le _),
          ← Real.rpow_mul ht.1.le, inv_mul_cancel₀ hα.ne', Real.rpow_one,
          ← mul_assoc, hβR, one_mul]
    rw [hφpow]
    ring
  rw [hcongr, integral_const_mul, beta_integral_real L (inv_pos.mpr hα)]

/-- Euclidean ball volume in `ℝ^N`: `volume {x | ∑ i, (x i)^2 ≤ r} = (π^(N/2) / Γ(N/2 + 1)) * r^(N/2)`
for `N ≥ 1` and `r ≥ 0`. -/
lemma volume_mse_le {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) :
    volume {x : Fin N → ℝ | ∑ i : Fin N, (x i) ^ 2 ≤ r} =
      ENNReal.ofReal (Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1) * r ^ ((N : ℝ) / 2)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hset : {x : Fin N → ℝ | ∑ i : Fin N, (x i) ^ 2 ≤ r} =
      {x : Fin N → ℝ | (∑ i : Fin N, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Real.sqrt r} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hsum : ∑ i : Fin N, |x i| ^ (2 : ℝ) = ∑ i : Fin N, (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hsum, Real.sqrt_eq_rpow]
    have hnn : 0 ≤ ∑ i : Fin N, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact (Real.rpow_le_rpow_iff hnn hr (by norm_num : (0 : ℝ) < 1 / 2)).symm
  rw [hset, MeasureTheory.volume_sum_rpow_le (Fin N) (by norm_num : (1 : ℝ) ≤ 2) (Real.sqrt r)]
  simp only [Fintype.card_fin]
  have hG : 2 * Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    ring
  rw [hG, ← ENNReal.ofReal_pow (Real.sqrt_nonneg r),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg r) N)]
  congr 1
  have h1 : (Real.sqrt r) ^ N = r ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
    congr 1; ring
  have h2 : (Real.sqrt Real.pi) ^ N = Real.pi ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  rw [h1, h2]
  ring

end Routine
