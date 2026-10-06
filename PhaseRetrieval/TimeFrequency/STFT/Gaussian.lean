/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.TimeFrequency.STFT.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Gaussian window and the Gabor transform

We define the Gaussian window `φ t = exp (-π ‖t‖²)` and the Gabor transform, the short-time Fourier
transform with window φ. In finite dimensions, we state integrability of the Gaussian and an
explicit formula for its Gabor transform.
-/

open MeasureTheory
open scoped InnerProductSpace FourierTransform ComplexConjugate Real

namespace PhaseRetrieval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gaussian `t ↦ exp (-π ‖t‖²)`. -/
noncomputable def gaussian (t : V) : ℂ :=
  Complex.exp (-π * ‖t‖ ^ 2)

omit [InnerProductSpace ℝ V] in
/-- The Gaussian is real-valued. -/
theorem gaussian_eq_ofReal (t : V) : gaussian t = (Real.exp (-π * ‖t‖ ^ 2) : ℂ) := by
  rw [gaussian, Complex.ofReal_exp]
  push_cast
  rfl

omit [InnerProductSpace ℝ V] in
/-- The Gaussian is invariant under complex conjugation. -/
@[simp] theorem conj_gaussian (t : V) : conj (gaussian t) = gaussian t := by
  rw [gaussian_eq_ofReal, Complex.conj_ofReal]

omit [InnerProductSpace ℝ V] in
/-- The Gaussian is even. -/
@[simp] theorem reflection_gaussian : reflection (gaussian (V := V)) = gaussian :=
  funext fun t ↦ by simp [gaussian]

private lemma gaussian_mul_conj_gaussian_sub (x t : V) :
    gaussian t * conj (gaussian (t - x)) =
      (Real.exp (-π / 2 * ‖x‖ ^ 2) : ℂ) * Complex.exp (-(2 * π) * ‖t - (2⁻¹ : ℝ) • x‖ ^ 2) := by
  have key : -π * ‖t‖ ^ 2 + -π * ‖t - x‖ ^ 2 =
      -π / 2 * ‖x‖ ^ 2 + -(2 * π) * ‖t - (2⁻¹ : ℝ) • x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, real_inner_smul_right,
      Real.norm_of_nonneg (by norm_num)]
    ring
  have hkey := congrArg (fun r : ℝ ↦ (r : ℂ)) key
  push_cast at hkey
  rw [conj_gaussian, gaussian, gaussian, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  rw [hkey]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- The Gaussian lies in every `Lᵖ`. -/
theorem memLp_gaussian (p : ENNReal) : MemLp (gaussian (V := V)) p := by
  have hc : Continuous (gaussian (V := V)) := by unfold gaussian; fun_prop
  have hn : ∀ t : V, ‖gaussian t‖ = Real.exp (-π * ‖t‖ ^ 2) := fun t ↦ by
    rw [gaussian_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hc.aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hpt
  · refine memLp_top_of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [hn, Real.exp_le_one_iff]
    nlinarith [Real.pi_pos, sq_nonneg ‖t‖]
  rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable hp0 hpt]
  have hb : 0 < ((π * p.toReal : ℝ) : ℂ).re := by
    simpa using mul_pos Real.pi_pos (ENNReal.toReal_pos hp0 hpt)
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : V)).norm.congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [hn, ← Real.exp_mul, Complex.norm_exp]
  congr 1
  simp only [zero_mul, add_zero, neg_mul, Complex.neg_re, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- The Gabor transform: the short-time Fourier transform with the Gaussian window. -/
noncomputable abbrev gaborTransform (f : V → ℂ) : V × V → ℂ :=
  stft gaussian f

private lemma fourier_gaussian_two_pi (ω : V) :
    𝓕 (fun v : V ↦ Complex.exp (-(2 * π) * ‖v‖ ^ 2)) ω =
      (((1 / 2 : ℝ) ^ (Module.finrank ℝ V / 2 : ℝ) * Real.exp (-π / 2 * ‖ω‖ ^ 2) : ℝ) : ℂ) := by
  have hb : 0 < (2 * (π : ℂ)).re := by simpa using Real.pi_pos
  rw [fourier_gaussian_innerProductSpace hb, Complex.ofReal_mul, Complex.ofReal_cpow (by norm_num),
    Complex.ofReal_exp]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  · push_cast
    congr 1
    field_simp
  · congr 1
    push_cast
    field_simp

/-- The Gabor transform of the Gaussian in closed form: a phase factor times a real Gaussian
on the time-frequency plane. -/
theorem gaborTransform_gaussian (z : V × V) :
    gaborTransform gaussian z =
      𝐞 (-(⟪z.1, z.2⟫_ℝ / 2)) •
        (((1 / 2 : ℝ) ^ (Module.finrank ℝ V / 2 : ℝ) *
          Real.exp (-π / 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) : ℝ) : ℂ) := by
  have hph : 𝐞 ⟪z.2, -((2⁻¹ : ℝ) • z.1)⟫_ℝ = 𝐞 (-(⟪z.1, z.2⟫_ℝ / 2)) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
    ring_nf
  calc gaborTransform gaussian z
      = (Real.exp (-π / 2 * ‖z.1‖ ^ 2) : ℂ) *
          𝓕 (timeShift ((2⁻¹ : ℝ) • z.1) fun v ↦ Complex.exp (-(2 * π) * ‖v‖ ^ 2)) z.2 := by
        rw [gaborTransform, stft, Real.fourier_eq, ← integral_const_mul]
        refine integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ ?_
        simp only [gaussian_mul_conj_gaussian_sub, timeShift_apply, mul_smul_comm]
    _ = _ := by
        rw [fourier_timeShift, modulation_apply, fourier_gaussian_two_pi, hph, mul_smul_comm,
          ← Complex.ofReal_mul]
        congr 2
        rw [mul_add, Real.exp_add]
        ring

/-- The modulus of the Gabor transform of the Gaussian is a Gaussian on the time-frequency
plane. -/
theorem norm_gaborTransform_gaussian (z : V × V) :
    ‖gaborTransform gaussian z‖ =
      (1 / 2 : ℝ) ^ (Module.finrank ℝ V / 2 : ℝ) * Real.exp (-π / 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := by
  rw [gaborTransform_gaussian, Circle.norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

end PhaseRetrieval
