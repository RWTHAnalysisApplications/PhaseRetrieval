/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.TimeFrequency.STFT.Gaussian

/-!
# The first two Hermite windows

The windows `h₀ t = 2^{1/4} exp (-π t²)` and `h₁ t = 2π t h₀ t` on the real line. The window `h₀`
is the `L²`-normalized Gaussian; `h₁` has `L²`-norm `√π`, so it is `√π` times the
`L²`-normalized first Hermite function. With this normalization, the short-time Fourier
transforms with windows `h₀` and `h₁` correspond to a function in the Fock space `F²_π` and its
translation-invariant derivative.
-/

open MeasureTheory
open scoped Real ENNReal ComplexConjugate FourierTransform

namespace PhaseRetrieval

/-- The zeroth Hermite function `h₀ t = 2^{1/4} exp (-π t²)`, the `L²`-normalized Gaussian. -/
noncomputable def hermite₀ (t : ℝ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * gaussian t

/-- The first Hermite window `h₁ t = 2π t h₀ t`. -/
noncomputable def hermite₁ (t : ℝ) : ℂ :=
  2 * π * t * hermite₀ t

private lemma norm_hermite₀ (t : ℝ) : ‖hermite₀ t‖ = 2 ^ (1 / 4 : ℝ) * Real.exp (-π * t ^ 2) := by
  rw [hermite₀, gaussian_eq_ofReal, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]

private lemma memLp_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (p : ℝ≥0∞) :
    MemLp (fun t : ℝ ↦ Real.exp (-b * t ^ 2)) p := by
  have hc : Continuous fun t : ℝ ↦ Real.exp (-b * t ^ 2) := by fun_prop
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hc.aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hpt
  · refine memLp_top_of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [sq_nonneg t]
  rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable hp0 hpt]
  refine (integrable_exp_neg_mul_sq (mul_pos hb (ENNReal.toReal_pos hp0 hpt))).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
  ring_nf

/-- The zeroth Hermite function lies in every `Lᵖ`. -/
theorem memLp_hermite₀ (p : ℝ≥0∞) : MemLp hermite₀ p :=
  (memLp_gaussian p).const_mul _

/-- The first Hermite window lies in every `Lᵖ`. -/
theorem memLp_hermite₁ (p : ℝ≥0∞) : MemLp hermite₁ p := by
  -- `|t| exp (-π t²) ≤ exp (-π t² / 2)`, since `|t| ≤ 1 + t² ≤ exp (π t² / 2)`.
  refine ((memLp_exp_neg_mul_sq (b := π / 2) (by positivity) p).const_mul
    (2 * π * 2 ^ (1 / 4 : ℝ))).of_le
    (show Continuous hermite₁ by unfold hermite₁ hermite₀ gaussian; fun_prop).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have h₁ : |t| ≤ Real.exp (π / 2 * t ^ 2) := by
    have := Real.add_one_le_exp (π / 2 * t ^ 2)
    nlinarith [sq_abs t, sq_nonneg (|t| - 1 / 2), Real.two_le_pi, sq_nonneg t]
  have h₂ : Real.exp (π / 2 * t ^ 2) * Real.exp (-π * t ^ 2) = Real.exp (-(π / 2) * t ^ 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hermite₁, norm_mul, norm_hermite₀, Real.norm_of_nonneg (by positivity)]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  calc 2 * π * |t| * (2 ^ (1 / 4 : ℝ) * Real.exp (-π * t ^ 2))
      ≤ 2 * π * Real.exp (π / 2 * t ^ 2) * (2 ^ (1 / 4 : ℝ) * Real.exp (-π * t ^ 2)) := by
        gcongr
    _ = 2 * π * 2 ^ (1 / 4 : ℝ) * Real.exp (-(π / 2) * t ^ 2) := by
        rw [← h₂]
        ring

/-- The zeroth Hermite function has `L²`-norm one. -/
theorem eLpNorm_hermite₀ : eLpNorm hermite₀ 2 volume = 1 := by
  have hsq (t : ℝ) : ‖hermite₀ t‖ ^ (2 : ℝ) = √2 * Real.exp (-(2 * π) * t ^ 2) := by
    rw [norm_hermite₀, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      Real.sqrt_eq_rpow, ← Real.exp_mul]
    norm_num
    ring_nf
  have hint : ∫ t : ℝ, ‖hermite₀ t‖ ^ (2 : ℝ) = 1 := by
    simp_rw [hsq]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by norm_num)]
    field_simp
    simp
  rw [(memLp_hermite₀ 2).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, hint, Real.one_rpow, ENNReal.ofReal_one]

/-- The window `λ h₀ + μ h₁ ∈ L²` with coefficient vector `p = (λ, μ) ∈ ℂ²`. -/
noncomputable def hermiteCombination (p : EuclideanSpace ℂ (Fin 2)) : ℝ →₂[volume] ℂ :=
  p 0 • (memLp_hermite₀ 2).toLp hermite₀ + p 1 • (memLp_hermite₁ 2).toLp hermite₁

/-- The short-time Fourier transform with window `λ h₀ + μ h₁` is
`conj(λ) V_{h₀} f + conj(μ) V_{h₁} f`: it is conjugate-linear in the window, so only the
coefficients are conjugated. -/
theorem stft_hermiteCombination (p : EuclideanSpace ℂ (Fin 2)) (f : ℝ →₂[volume] ℂ)
    (w : ℝ × ℝ) :
    𝓥 (hermiteCombination p) f w =
      conj (p 0) * 𝓥 hermite₀ f w + conj (p 1) * 𝓥 hermite₁ f w := by
  have hae : ⇑(hermiteCombination p) =ᵐ[volume] p 0 • hermite₀ + p 1 • hermite₁ := by
    unfold hermiteCombination
    filter_upwards [Lp.coeFn_add (p 0 • (memLp_hermite₀ 2).toLp hermite₀)
      (p 1 • (memLp_hermite₁ 2).toLp hermite₁),
      Lp.coeFn_smul (p 0) ((memLp_hermite₀ 2).toLp hermite₀),
      Lp.coeFn_smul (p 1) ((memLp_hermite₁ 2).toLp hermite₁),
      (memLp_hermite₀ 2).coeFn_toLp, (memLp_hermite₁ 2).coeFn_toLp] with t h₁ h₂ h₃ h₄ h₅
    simp only [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, h₄, h₅]
  rw [stft_congr_ae hae (Filter.EventuallyEq.refl _ _), stft_add_left
    ((memLp_hermite₀ 2).const_smul _) ((memLp_hermite₁ 2).const_smul _) (Lp.memLp f),
    stft_smul_left, stft_smul_left]

/-- The real-valued window `2 cos (2π t + θ) h₁ t`. -/
noncomputable def cosHermite₁ (θ : ℝ) (t : ℝ) : ℂ :=
  2 * Real.cos (2 * π * t + θ) * hermite₁ t

/-- The window `2 cos (2π t + θ) h₁ t` is in every `Lᵖ`. -/
theorem memLp_cosHermite₁ (θ : ℝ) (p : ℝ≥0∞) : MemLp (cosHermite₁ θ) p := by
  have hc : Continuous (cosHermite₁ θ) := by
    unfold cosHermite₁ hermite₁ hermite₀ gaussian
    fun_prop
  refine ((memLp_hermite₁ p).const_mul 2).of_le hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [cosHermite₁, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact (mul_le_iff_le_one_right (by norm_num)).mpr (Real.abs_cos_le_one _)

/-- The window `2 cos (2π t + θ) h₁` is a combination of the two modulations `M₁ h₁` and
`M₋₁ h₁`. -/
theorem cosHermite₁_eq (θ : ℝ) :
    cosHermite₁ θ = Complex.exp (θ * Complex.I) • modulation 1 hermite₁ +
      Complex.exp (-θ * Complex.I) • modulation (-1) hermite₁ := by
  funext t
  simp only [cosHermite₁, Pi.add_apply, Pi.smul_apply, modulation_apply, Circle.smul_def,
    Real.fourierChar_apply, smul_eq_mul, Complex.ofReal_cos, Complex.cos, Real.inner_apply]
  have h₁ : Complex.exp (((2 * π * t + θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (θ * Complex.I) * Complex.exp (((2 * π * (t * 1) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have h₂ : Complex.exp (-((2 * π * t + θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-θ * Complex.I) * Complex.exp (((2 * π * (t * -1) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [h₁, h₂]
  ring

/-- The short-time Fourier transform with window `2 cos (2π t + θ) h₁` is a combination of the
transforms with window `h₁` at the frequencies `ω + 1` and `ω - 1`. -/
theorem stft_cosHermite₁ (θ : ℝ) (p : ℝ →₂[volume] ℂ) (w : ℝ × ℝ) :
    𝓥 (cosHermite₁ θ) p w =
      Complex.exp (-θ * Complex.I) * ((𝐞 w.1 : ℂ) * 𝓥 hermite₁ p (w.1, w.2 + 1)) +
        Complex.exp (θ * Complex.I) * ((𝐞 (-w.1) : ℂ) * 𝓥 hermite₁ p (w.1, w.2 - 1)) := by
  have hm (η : ℝ) (c : ℂ) : MemLp (c • modulation η hermite₁) 2 :=
    (memLp_modulation_iff.mpr (memLp_hermite₁ 2)).const_smul c
  rw [cosHermite₁_eq, stft_add_left (hm _ _) (hm _ _) (Lp.memLp p), stft_smul_left,
    stft_smul_left, stft_modulation_left, stft_modulation_left, ← Complex.exp_conj,
    ← Complex.exp_conj]
  simp [sub_eq_add_neg, Circle.smul_def]

end PhaseRetrieval
