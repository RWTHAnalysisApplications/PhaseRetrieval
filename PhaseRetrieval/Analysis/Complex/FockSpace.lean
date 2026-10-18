/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Analysis.Complex.UniquenessSets
import PhaseRetrieval.Analysis.Complex.Polyanalytic
import PhaseRetrieval.MeasureTheory.LpSeminorm

/-!
# Fock spaces

The Fock space `F²_α` consists of the entire functions that are square integrable against the
Gaussian measure `(α / π) exp (-α |z|²) dz` on `ℂ`. Point evaluations are bounded,
`|F z| ≤ ‖F‖ exp (α |z|² / 2)`, so `F²_α` lies in the class of entire functions of Gaussian growth
`α`, and every set of lower density greater than `α / π` is a set of uniqueness for `F²_α`.
The polyanalytic Fock space `𝒫ⁿ_α` consists of the square integrable polyanalytic functions of
order `n`, and `𝒫¹_α = F²_α`.
-/

open MeasureTheory Real
open scoped ENNReal ComplexConjugate

namespace PhaseRetrieval

/-- The Gaussian measure `(α / π) exp (-α |z|²) dz` on `ℂ`. -/
noncomputable def fockMeasure (α : ℝ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (α / π * Real.exp (-α * ‖z‖ ^ 2))

/-- The Fock space `F²_α` of entire functions that are square integrable against the Gaussian
measure `fockMeasure α`. -/
noncomputable def fockSpace (α : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {F | Differentiable ℂ F ∧ MemLp F 2 (fockMeasure α)}
  add_mem' hF hG := ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  zero_mem' := ⟨differentiable_const 0, MemLp.zero⟩
  smul_mem' c _ hF := ⟨hF.1.const_smul c, hF.2.const_smul c⟩

private lemma enorm_sq_le_lintegral_circle {G : ℂ → ℂ} (hG : Differentiable ℂ G) (r : ℝ) :
    ENNReal.ofReal (2 * π) * ‖G 0‖ₑ ^ 2 ≤
      ∫⁻ θ in Set.Ioo (-π) π, ‖G (Complex.polarCoord.symm (r, θ))‖ₑ ^ 2 := by
  have hmv : circleAverage (fun w ↦ G w ^ 2) 0 r = G 0 ^ 2 :=
    (hG.pow 2).diffContOnCl.circleAverage
  have hcm (θ : ℝ) : circleMap 0 r θ = Complex.polarCoord.symm (r, θ) := by
    simp [circleMap, Complex.exp_mul_I]
  rw [circleAverage_eq_integral_add (-π), intervalIntegral.integral_comp_add_right
    (fun θ ↦ G (circleMap 0 r θ) ^ 2), zero_add, show 2 * π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [pi_pos])] at hmv
  calc ENNReal.ofReal (2 * π) * ‖G 0‖ₑ ^ 2
      = ‖∫ θ in Set.Ioc (-π) π, G (circleMap 0 r θ) ^ 2‖ₑ := by
        rw [← enorm_pow, ← hmv, enorm_smul, Real.enorm_eq_ofReal (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]
    _ ≤ ∫⁻ θ in Set.Ioc (-π) π, ‖G (circleMap 0 r θ) ^ 2‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ θ in Set.Ioo (-π) π, ‖G (Complex.polarCoord.symm (r, θ))‖ₑ ^ 2 := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        simp_rw [hcm, enorm_pow]

private lemma lintegral_radial {α : ℝ} (hα : 0 < α) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (α / π * Real.exp (-α * r ^ 2)) =
      ENNReal.ofReal (2 * π)⁻¹ := by
  have hint : Integrable fun r : ℝ ↦ r * (α / π * Real.exp (-α * r ^ 2)) := by
    simpa [mul_left_comm] using (integrable_mul_exp_neg_mul_sq hα).const_mul (α / π)
  have hc := integral_mul_cexp_neg_mul_sq (b := (α : ℂ)) (by simpa using hα)
  have hr : ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-α * r ^ 2) = (2 * α)⁻¹ := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    simpa [Complex.ofReal_exp] using hc
  have hI : ∫ r in Set.Ioi (0 : ℝ), r * (α / π * Real.exp (-α * r ^ 2)) = (2 * π)⁻¹ := by
    simp_rw [mul_left_comm _ (α / π)]
    rw [integral_const_mul, hr]
    field_simp
  simp_rw [← ENNReal.ofReal_mul' (by positivity : (0 : ℝ) ≤ α / π * Real.exp _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn, hI]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_nonneg (le_of_lt hr) (by positivity)

private lemma enorm_sq_zero_le_lintegral {α : ℝ} (hα : 0 < α) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) : ‖G 0‖ₑ ^ 2 ≤ ∫⁻ w, ‖G w‖ₑ ^ 2 ∂fockMeasure α := by
  have hd : Measurable fun w : ℂ ↦ ENNReal.ofReal (α / π * Real.exp (-α * ‖w‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hGm : Measurable fun w ↦ ‖G w‖ₑ ^ 2 := hG.continuous.measurable.enorm.pow_const 2
  have hpolar : Continuous fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hmeas := (ENNReal.measurable_ofReal.comp measurable_fst).smul
    ((hd.mul hGm).comp hpolar.measurable)
  rw [fockMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hGm,
    ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ (by exact hmeas.aemeasurable)]
  calc ‖G 0‖ₑ ^ 2
      = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (α / π * Real.exp (-α * r ^ 2)) *
          (ENNReal.ofReal (2 * π) * ‖G 0‖ₑ ^ 2) := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_radial hα, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
        have hn (θ : ℝ) : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
        simp only [Pi.mul_apply, smul_eq_mul, hn]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
        gcongr
        exact enorm_sq_le_lintegral_circle hG r

private lemma fockWeight_mul_norm_sq (α : ℝ) (z w : ℂ) :
    α / π * Real.exp (-α * ‖w‖ ^ 2) *
        ‖Complex.exp (-(α * conj z * w) - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 =
      α / π * Real.exp (-α * ‖w + z‖ ^ 2) := by
  rw [Complex.norm_exp, sq (Real.exp _), mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.neg_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im]
  ring

/-- The weighted translation `F ↦ F (· + z) exp (-α z̄ · - α |z|² / 2)` preserves the Fock norm. -/
private lemma lintegral_enorm_sq_shift {α : ℝ} (hα : 0 < α) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (z : ℂ) :
    ∫⁻ w, ‖F (w + z) * Complex.exp (-(α * conj z * w) - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))‖ₑ ^ 2
        ∂fockMeasure α = ∫⁻ w, ‖F w‖ₑ ^ 2 ∂fockMeasure α := by
  have hd : Measurable fun w : ℂ ↦ ENNReal.ofReal (α / π * Real.exp (-α * ‖w‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hG : Continuous fun w ↦
      F (w + z) * Complex.exp (-(α * conj z * w) - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) :=
    (hF.continuous.comp (continuous_add_const z)).mul (by fun_prop)
  rw [fockMeasure, lintegral_withDensity_eq_lintegral_mul _ hd
    (hG.measurable.enorm.pow_const 2), lintegral_withDensity_eq_lintegral_mul _ hd
    (hF.continuous.measurable.enorm.pow_const 2)]
  conv_rhs => rw [← lintegral_add_right_eq_self _ z]
  congr 1 with w
  simp only [Pi.mul_apply, enorm_mul, mul_pow]
  rw [← ofReal_norm (Complex.exp _), ← ENNReal.ofReal_pow (norm_nonneg _), mul_left_comm,
    ← ENNReal.ofReal_mul (by positivity), fockWeight_mul_norm_sq, mul_comm]

/-- Point evaluations on the Fock space are bounded: `|F z| ≤ ‖F‖ exp (α |z|² / 2)`. -/
theorem norm_le_of_mem_fockSpace {α : ℝ} (hα : 0 < α) {F : ℂ → ℂ} (hF : F ∈ fockSpace α)
    (z : ℂ) : ‖F z‖ ≤ (eLpNorm F 2 (fockMeasure α)).toReal * Real.exp (α / 2 * ‖z‖ ^ 2) := by
  -- Shift `z` to the origin by a norm-preserving weighted translation.
  set G : ℂ → ℂ := fun w ↦
    F (w + z) * Complex.exp (-(α * conj z * w) - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))
  have hG : Differentiable ℂ G := (hF.1.comp (differentiable_id.add_const z)).mul (by fun_prop)
  have hle : ‖G 0‖ₑ ≤ eLpNorm F 2 (fockMeasure α) := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
    rw [eLpNorm_two_sq_eq_lintegral, ← lintegral_enorm_sq_shift hα hF.1 z]
    exact enorm_sq_zero_le_lintegral hα hG
  have hG0 : ‖G 0‖ = ‖F z‖ * Real.exp (-(α / 2 * ‖z‖ ^ 2)) := by
    simp only [G, zero_add, mul_zero, neg_zero, zero_sub, ← Complex.ofReal_neg, norm_mul,
      Complex.norm_exp_ofReal]
  have hN := ENNReal.toReal_mono hF.2.eLpNorm_ne_top hle
  rw [toReal_enorm, hG0] at hN
  calc ‖F z‖ = ‖F z‖ * Real.exp (-(α / 2 * ‖z‖ ^ 2)) * Real.exp (α / 2 * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := by gcongr

/-- Functions in the Fock space `F²_α` have Gaussian growth `exp (α |z|² / 2)`. -/
theorem fockSpace_subset_entireGaussianGrowth {α : ℝ} (hα : 0 < α) :
    (fockSpace α : Set (ℂ → ℂ)) ⊆ entireGaussianGrowth α :=
  fun _ hF ↦ ⟨hF.1, _, norm_le_of_mem_fockSpace hα hF⟩

/-- Every set of lower density greater than `α / π` is a set of uniqueness for `F²_α`. -/
theorem is_uniqueness_set_fockSpace_of_lt_lowerDensity {Z : Set ℂ} {α : ℝ} (hα : 0 < α)
    (hZ : ENNReal.ofReal (α / π) < lowerDensity Z) :
    is_uniqueness_set (fockSpace α : Set (ℂ → ℂ)) Z :=
  is_uniqueness_set_of_subset (fockSpace_subset_entireGaussianGrowth hα)
    (is_uniqueness_set_entireGaussianGrowth_of_lt_lowerDensity hZ)

/-- The (full) polyanalytic Fock space `𝒫ⁿ_α` of polyanalytic functions of order `n` that are
square integrable against the Gaussian measure `fockMeasure α`. -/
noncomputable def polyanalyticFockSpace (n : ℕ) (α : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {U | is_polyanalytic n U ∧ MemLp U 2 (fockMeasure α)}
  add_mem' hU hV := ⟨is_polyanalytic_add hU.1 hV.1, hU.2.add hV.2⟩
  zero_mem' := ⟨⟨0, fun _ ↦ differentiable_const (0 : ℂ), fun z ↦ by simp⟩, MemLp.zero⟩
  smul_mem' c _ hU := ⟨is_polyanalytic_const_smul c hU.1, hU.2.const_smul c⟩

/-- The polyanalytic Fock space of order `1` is the Fock space. -/
theorem polyanalyticFockSpace_one (α : ℝ) : polyanalyticFockSpace 1 α = fockSpace α :=
  Submodule.ext fun _ ↦ and_congr_left' is_polyanalytic_one_iff

/-- Raising the order or the weight enlarges the polyanalytic Fock space. -/
theorem polyanalyticFockSpace_mono {n m : ℕ} {α β : ℝ} (hnm : n ≤ m) (hα : 0 < α)
    (hαβ : α ≤ β) : polyanalyticFockSpace n α ≤ polyanalyticFockSpace m β := by
  have hβ : 0 < β := hα.trans_le hαβ
  intro U hU
  refine ⟨is_polyanalytic_of_le hnm hU.1,
    hU.2.of_measure_le_smul (ENNReal.ofReal_ne_top (r := β / α)) ?_⟩
  rw [fockMeasure, fockMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc β / π * Real.exp (-β * ‖z‖ ^ 2) ≤ β / π * Real.exp (-α * ‖z‖ ^ 2) := by
        gcongr
    _ = β / α * (α / π * Real.exp (-α * ‖z‖ ^ 2)) := by
        field_simp

end PhaseRetrieval
