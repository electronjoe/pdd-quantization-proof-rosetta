import Statements
import Routine
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory Filter Topology

namespace Proofs

/-- **Formal refutation of Corollary 2 (`cor:sparse`)**:
At `N = 2, k = 1, L = 1, σ = 1` (satisfying `N ≥ 2k`, `k ≥ 1`, `L ≥ 1`, `σ > 0`),
the exact expected distortion is `μ₁ = 2`, whereas Corollary 2's claimed lower bound
evaluates to `2π/3 > 2`. -/
theorem cor_sparse_false : ¬ Statements.cor_sparse := by
  intro h
  have hspec := h 2 1 1 (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
  -- Step 1: Evaluate the claimed lower bound at N = 2, k = 1, L = 1, σ = 1 to `2 * π / 3`
  have hlhs :
      (8 * (1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) * (Nat.choose 2 1 : ℝ) *
        (Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1)) ^ (2 / ((1 : ℕ) : ℝ)) *
        Statements.betaFun (((1 : ℕ) : ℝ) + 1) (2 / ((1 : ℕ) : ℝ)) =
      2 * Real.pi / 3 := by
    unfold Statements.betaFun
    have hG32 : Real.Gamma ((1 : ℝ) / 2 + 1) = Real.sqrt Real.pi / 2 := by
      rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
      ring
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      have := Real.Gamma_nat_eq_factorial 1
      norm_num at this ⊢
    have hG4 : Real.Gamma (4 : ℝ) = 6 := by
      have := Real.Gamma_nat_eq_factorial 3
      norm_num [Nat.factorial] at this ⊢
    have hchoose : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
    have hpow2 : (Real.sqrt Real.pi / 2) ^ (2 : ℝ) = Real.pi / 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
          Real.sq_sqrt Real.pi_pos.le]
      norm_num
    simp only [Nat.cast_one, one_pow, mul_one, div_one, hchoose, hG32, hpow2]
    norm_num [hG2, hG4]
    ring
  rw [hlhs] at hspec
  -- Step 2: Evaluate `expectedRcqDistortion` at N = 2, k = 1, L = 1, σ = 1 to `ENNReal.ofReal 2`
  set ν := Statements.kSparseMeasure 2 1 1
  set γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩
  have hγ_prob : IsProbabilityMeasure γ :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩
  have hmem2 : MemLp (fun t : ℝ => t) 2 γ :=
    ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := ⟨1 ^ 2, sq_nonneg 1⟩) 2
  have hgauss_int : Integrable (fun t : ℝ => t) γ :=
    hmem2.integrable one_le_two
  have hgauss_mean : ∫ t : ℝ, t ∂γ = 0 := by
    simpa [γ] using ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := ⟨1 ^ 2, sq_nonneg 1⟩)
  have hgauss_sq_int : Integrable (fun t : ℝ => t ^ 2) γ :=
    (memLp_two_iff_integrable_sq hgauss_int.aestronglyMeasurable).mp hmem2
  have hgauss_sq : ∫ t : ℝ, t ^ 2 ∂γ = 1 := by
    have hv := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := ⟨1 ^ 2, sq_nonneg 1⟩)
    change ProbabilityTheory.variance (fun t : ℝ => t) γ = 1 ^ 2 at hv
    rw [ProbabilityTheory.variance_eq_sub hmem2] at hv
    simp [hgauss_mean] at hv
    exact hv
  have hcoord_prob : ∀ (S : Finset (Fin 2)) (i : Fin 2),
      IsProbabilityMeasure (Statements.sparseCoordMeasure S 1 i) := fun S i => by
    unfold Statements.sparseCoordMeasure
    split_ifs
    · exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩
    · infer_instance
  have hpowerset :
      ((Finset.univ : Finset (Fin 2)).powersetCard 1) = {{0}, {1}} := by
    decide
  let μ0 : Measure (Fin 2 → ℝ) := Measure.pi (Statements.sparseCoordMeasure {0} 1)
  let μ1 : Measure (Fin 2 → ℝ) := Measure.pi (Statements.sparseCoordMeasure {1} 1)
  have hν_eq : ν = (2 : ENNReal)⁻¹ • (μ0 + μ1) := by
    unfold ν Statements.kSparseMeasure
    rw [hpowerset]
    have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    simp [μ0, μ1, Finset.sum_pair hne]
  have hμ0_prob : IsProbabilityMeasure μ0 := by
    have := hcoord_prob {0}
    dsimp [μ0]; infer_instance
  have hμ1_prob : IsProbabilityMeasure μ1 := by
    have := hcoord_prob {1}
    dsimp [μ1]; infer_instance
  have hcoord_sq0 : ∀ a : ℝ,
      ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal ((x 0 - a) ^ 2) ∂μ0 = ENNReal.ofReal (1 + a ^ 2) := by
    intro a
    have := hcoord_prob {0}
    have hmap : Measure.map (fun x : Fin 2 → ℝ => x 0) μ0 = γ := by
      have hm := MeasureTheory.measurePreserving_eval (Statements.sparseCoordMeasure {0} 1) (0 : Fin 2)
      simpa [μ0, γ, Statements.sparseCoordMeasure] using hm.map_eq
    have h1 := lintegral_map (μ := μ0) (f := fun t : ℝ => ENNReal.ofReal ((t - a) ^ 2))
      (by fun_prop) (measurable_pi_apply (0 : Fin 2))
    rw [hmap] at h1
    rw [← h1]
    have hint : Integrable (fun t : ℝ => (t - a) ^ 2) γ := by
      have heq : (fun t : ℝ => (t - a) ^ 2) = fun t => (t ^ 2 - (2 * a) * t) + a ^ 2 := by ext t; ring
      rw [heq]
      exact (hgauss_sq_int.sub (hgauss_int.const_mul (2 * a))).add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    have hsub_int : Integrable (fun t : ℝ => t ^ 2 - (2 * a) * t) γ :=
      hgauss_sq_int.sub (hgauss_int.const_mul (2 * a))
    have heq : (fun t : ℝ => (t - a) ^ 2) = fun t => (t ^ 2 - (2 * a) * t) + a ^ 2 := by ext t; ring
    rw [heq, integral_add hsub_int (integrable_const _),
        integral_sub hgauss_sq_int (hgauss_int.const_mul (2 * a)),
        integral_const_mul, hgauss_sq, hgauss_mean]
    simp
  have hcoord_dirac0 : ∀ a : ℝ,
      ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal ((x 1 - a) ^ 2) ∂μ0 = ENNReal.ofReal (a ^ 2) := by
    intro a
    have := hcoord_prob {0}
    have hmap : Measure.map (fun x : Fin 2 → ℝ => x 1) μ0 = Measure.dirac 0 := by
      have hm := MeasureTheory.measurePreserving_eval (Statements.sparseCoordMeasure {0} 1) (1 : Fin 2)
      simpa [μ0, Statements.sparseCoordMeasure] using hm.map_eq
    have h1 := lintegral_map (μ := μ0) (f := fun t : ℝ => ENNReal.ofReal ((t - a) ^ 2))
      (by fun_prop) (measurable_pi_apply (1 : Fin 2))
    rw [hmap, lintegral_dirac] at h1
    simpa using h1.symm
  have hcoord_sq1 : ∀ a : ℝ,
      ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal ((x 1 - a) ^ 2) ∂μ1 = ENNReal.ofReal (1 + a ^ 2) := by
    intro a
    have := hcoord_prob {1}
    have hmap : Measure.map (fun x : Fin 2 → ℝ => x 1) μ1 = γ := by
      have hm := MeasureTheory.measurePreserving_eval (Statements.sparseCoordMeasure {1} 1) (1 : Fin 2)
      simpa [μ1, γ, Statements.sparseCoordMeasure] using hm.map_eq
    have h1 := lintegral_map (μ := μ1) (f := fun t : ℝ => ENNReal.ofReal ((t - a) ^ 2))
      (by fun_prop) (measurable_pi_apply (1 : Fin 2))
    rw [hmap] at h1
    rw [← h1]
    have hint : Integrable (fun t : ℝ => (t - a) ^ 2) γ := by
      have heq : (fun t : ℝ => (t - a) ^ 2) = fun t => (t ^ 2 - (2 * a) * t) + a ^ 2 := by ext t; ring
      rw [heq]
      exact (hgauss_sq_int.sub (hgauss_int.const_mul (2 * a))).add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    have hsub_int : Integrable (fun t : ℝ => t ^ 2 - (2 * a) * t) γ :=
      hgauss_sq_int.sub (hgauss_int.const_mul (2 * a))
    have heq : (fun t : ℝ => (t - a) ^ 2) = fun t => (t ^ 2 - (2 * a) * t) + a ^ 2 := by ext t; ring
    rw [heq, integral_add hsub_int (integrable_const _),
        integral_sub hgauss_sq_int (hgauss_int.const_mul (2 * a)),
        integral_const_mul, hgauss_sq, hgauss_mean]
    simp
  have hcoord_dirac1 : ∀ a : ℝ,
      ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal ((x 0 - a) ^ 2) ∂μ1 = ENNReal.ofReal (a ^ 2) := by
    intro a
    have := hcoord_prob {1}
    have hmap : Measure.map (fun x : Fin 2 → ℝ => x 0) μ1 = Measure.dirac 0 := by
      have hm := MeasureTheory.measurePreserving_eval (Statements.sparseCoordMeasure {1} 1) (0 : Fin 2)
      simpa [μ1, Statements.sparseCoordMeasure] using hm.map_eq
    have h1 := lintegral_map (μ := μ1) (f := fun t : ℝ => ENNReal.ofReal ((t - a) ^ 2))
      (by fun_prop) (measurable_pi_apply (0 : Fin 2))
    rw [hmap, lintegral_dirac] at h1
    simpa using h1.symm
  have hinner : ∀ y : Fin 2 → ℝ,
      ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal (Statements.mseDist x y) ∂ν =
        ENNReal.ofReal (1 + (y 0) ^ 2 + (y 1) ^ 2) := by
    intro y
    have hmse2 : ∀ x : Fin 2 → ℝ,
        ENNReal.ofReal (Statements.mseDist x y) =
          ENNReal.ofReal ((x 0 - y 0) ^ 2) + ENNReal.ofReal ((x 1 - y 1) ^ 2) := fun x => by
      unfold Statements.mseDist
      rw [Fin.sum_univ_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    simp_rw [hmse2]
    rw [hν_eq, lintegral_smul_measure, lintegral_add_measure,
        lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
        hcoord_sq0 (y 0), hcoord_dirac0 (y 1), hcoord_dirac1 (y 0), hcoord_sq1 (y 1)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hinv2 : (2 : ENNReal)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat, one_div]
    rw [hinv2, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1; ring
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [hν_eq]
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul, measure_univ]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hrhs : Statements.expectedRcqDistortion (by norm_num : 0 < 1) ν Statements.mseDist =
      ENNReal.ofReal 2 := by
    unfold Statements.expectedRcqDistortion
    have hcode1 : ∀ (c : Fin 1 → (Fin 2 → ℝ)) (x : Fin 2 → ℝ),
        Statements.codebookMin (by norm_num : 0 < 1) Statements.mseDist x c =
          Statements.mseDist x (c 0) := fun c x => by
      unfold Statements.codebookMin
      simp
    simp_rw [hcode1, hinner]
    have hmap : Measure.map (fun c : Fin 1 → (Fin 2 → ℝ) => c 0)
        (Measure.pi fun _ : Fin 1 => ν) = ν :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => ν) (0 : Fin 1)).map_eq
    have h1 := lintegral_map (μ := Measure.pi fun _ : Fin 1 => ν)
      (f := fun y : Fin 2 → ℝ => ENNReal.ofReal (1 + (y 0) ^ 2 + (y 1) ^ 2))
      (by fun_prop) (measurable_pi_apply (0 : Fin 1))
    rw [hmap] at h1
    rw [← h1]
    have hsplit : ∀ y : Fin 2 → ℝ,
        ENNReal.ofReal (1 + (y 0) ^ 2 + (y 1) ^ 2) =
          1 + ENNReal.ofReal ((y 0 - 0) ^ 2) + ENNReal.ofReal ((y 1 - 0) ^ 2) := fun y => by
      rw [ENNReal.ofReal_add (by positivity) (sq_nonneg _),
          ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
      simp
    simp_rw [hsplit]
    rw [hν_eq, lintegral_smul_measure, lintegral_add_measure,
        lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
        lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
        lintegral_const, lintegral_const, measure_univ, measure_univ, mul_one,
        hcoord_sq0 0, hcoord_dirac0 0, hcoord_dirac1 0, hcoord_sq1 0]
    norm_num
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [hrhs] at hspec
  have hle : 2 * Real.pi / 3 ≤ 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hspec
  linarith [Real.pi_gt_three]

end Proofs
