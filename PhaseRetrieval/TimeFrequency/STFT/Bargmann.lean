/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.TimeFrequency.STFT.Hermite
import PhaseRetrieval.TimeFrequency.STFT.L2
import PhaseRetrieval.Analysis.Complex.FockSpace
import PhaseRetrieval.Analysis.Complex.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The Bargmann transform

The Bargmann transform `B f z = 2^{1/4} ∫ f t exp (2π t z - π t² - π z² / 2) dt` of a
square-integrable function on the real line is an entire function. Up to the factor
`exp (π |z|² / 2 - π i x y)`, it is the short-time Fourier transform with window `h₀` at
`(x, -y)`, where `z = x + i y`, and the same factor relates the translation-invariant
derivative `𝓓 π (B f) = (B f)' - π z̄ B f` to the short-time Fourier transform with
window `h₁`. Consequently the Bargmann transform is an isometry from `L²(ℝ)` into the Fock space
`F²_π`, and in particular injective.
-/

open MeasureTheory
open scoped Real ComplexConjugate InnerProductSpace FourierTransform

namespace PhaseRetrieval

/-- The Bargmann transform `B f z = 2^{1/4} ∫ f t exp (2π t z - π t² - π z² / 2) dt`. -/
noncomputable def bargmann (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    ∫ t : ℝ, f t * Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2)

/-- Scoped notation for the Bargmann transform. -/
scoped notation "𝓑" => bargmann

private lemma exponent_eq (t : ℝ) (z : ℂ) :
    2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2 =
      (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im) +
        (((2 * π * -(t * -z.im) : ℝ) : ℂ) * Complex.I + ((-π * (t - z.re) ^ 2 : ℝ) : ℂ)) := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.sq_norm, Complex.normSq_apply]
  push_cast
  linear_combination (-(π : ℂ) / 2 * (z.im : ℂ) ^ 2) * Complex.I_sq

private lemma conj_hermite₀ (t : ℝ) : conj (hermite₀ t) = hermite₀ t := by
  rw [hermite₀, map_mul, Complex.conj_ofReal, conj_gaussian]

private lemma bargmann_integrand_eq (f : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        (f t * Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2)) =
      Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im) *
        (𝐞 (-⟪t, -z.im⟫_ℝ) • (f t * conj (hermite₀ (t - z.re)))) := by
  have hn : ((‖t - z.re‖ : ℝ) : ℂ) ^ 2 = (((t - z.re) ^ 2 : ℝ) : ℂ) := by
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  rw [conj_hermite₀, hermite₀, gaussian, exponent_eq, Complex.exp_add, Complex.exp_add,
    Circle.smul_def, Real.fourierChar_apply, hn]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  push_cast
  ring_nf

private lemma norm_factor_re (z : ℂ) :
    (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im).re = π / 2 * ‖z‖ ^ 2 := by
  rw [Complex.sub_re, Complex.ofReal_re]
  simp

private lemma bargmann_eq_stft_hermite₀_fun (f : ℝ → ℂ) (z : ℂ) :
    𝓑 f z = Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im) *
      𝓥 hermite₀ f (z.re, -z.im) := by
  rw [bargmann, stft, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (bargmann_integrand_eq f z))

private lemma norm_kernel_mul_le (t : ℝ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2)‖ * (1 + ‖2 * π * t - π * z‖) ≤
      (1 + 2 * π + π * R) * Real.exp ((2 * π * R + 1) ^ 2 / (2 * π) + π / 2 * R ^ 2) *
        Real.exp (-(π / 2) * t ^ 2) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hre : (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2).re =
      2 * π * (t * z.re) - π * t ^ 2 - π / 2 * (z.re ^ 2 - z.im ^ 2) := by
    simp [sq]
    ring
  have h₁ : t * z.re ≤ |t| * R := by
    calc t * z.re ≤ |t * z.re| := le_abs_self _
      _ = |t| * |z.re| := abs_mul _ _
      _ ≤ |t| * R := by gcongr; exact (Complex.abs_re_le_norm z).trans hz
  have h₂ : z.im ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz) 2
  have h₃ : ‖2 * π * t - π * z‖ ≤ 2 * π * |t| + π * R := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    gcongr
  have h₄ : 1 + ‖2 * π * t - π * z‖ ≤ (1 + 2 * π + π * R) * Real.exp |t| := by
    have := Real.add_one_le_exp |t|
    have := Real.one_le_exp (abs_nonneg t)
    nlinarith [Real.pi_pos, abs_nonneg t, mul_nonneg Real.pi_pos.le hR]
  have h₅ : (2 * π * R + 1) * |t| - π * t ^ 2 ≤ (2 * π * R + 1) ^ 2 / (2 * π) - π / 2 * t ^ 2 := by
    rw [← sub_nonneg]
    have h := sq_nonneg (π * |t| - (2 * π * R + 1))
    rw [← sq_abs t]
    field_simp
    nlinarith [Real.pi_pos]
  rw [Complex.norm_exp, hre]
  calc Real.exp (2 * π * (t * z.re) - π * t ^ 2 - π / 2 * (z.re ^ 2 - z.im ^ 2)) *
        (1 + ‖2 * π * t - π * z‖)
      ≤ Real.exp (2 * π * (|t| * R) - π * t ^ 2 + π / 2 * R ^ 2) *
          ((1 + 2 * π + π * R) * Real.exp |t|) := by
        gcongr
        nlinarith [sq_nonneg z.re, Real.pi_pos]
    _ = (1 + 2 * π + π * R) *
          Real.exp ((2 * π * R + 1) * |t| - π * t ^ 2 + π / 2 * R ^ 2) := by
        rw [mul_comm, mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ (1 + 2 * π + π * R) *
          Real.exp ((2 * π * R + 1) ^ 2 / (2 * π) - π / 2 * t ^ 2 + π / 2 * R ^ 2) := by
        gcongr
    _ = _ := by
        rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
        ring_nf

private lemma integrable_norm_mul_exp (f : ℝ →₂[volume] ℂ) (M : ℝ) :
    Integrable fun t ↦ ‖f t‖ * (M * Real.exp (-(π / 2) * t ^ 2)) := by
  have hg : MemLp (fun t : ℝ ↦ M * Real.exp (-(π / 2) * t ^ 2)) 2 := by
    have hc : Continuous fun t : ℝ ↦ M * Real.exp (-(π / 2) * t ^ 2) := by fun_prop
    refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      (((integrable_exp_neg_mul_sq Real.pi_pos).const_mul (M ^ 2)).congr
        (Filter.Eventually.of_forall fun t ↦ ?_))
    dsimp only
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq_abs,
      ← Real.exp_nat_mul]
    ring_nf
  exact (Lp.memLp f).norm.integrable_mul hg

private lemma hasDerivAt_bargmann (f : ℝ →₂[volume] ℂ) (z₀ : ℂ) :
    Integrable (fun t ↦ f t * Complex.exp (2 * π * t * z₀ - π * t ^ 2 - π / 2 * z₀ ^ 2)) ∧
      Integrable (fun t ↦ f t * ((2 * π * t - π * z₀) *
        Complex.exp (2 * π * t * z₀ - π * t ^ 2 - π / 2 * z₀ ^ 2))) ∧
      HasDerivAt (𝓑 f) ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ∫ t : ℝ, f t *
        ((2 * π * t - π * z₀) * Complex.exp (2 * π * t * z₀ - π * t ^ 2 - π / 2 * z₀ ^ 2))) z₀ := by
  set R := ‖z₀‖ + 1
  set M := (1 + 2 * π + π * R) * Real.exp ((2 * π * R + 1) ^ 2 / (2 * π) + π / 2 * R ^ 2)
  have hR {z : ℂ} (hz : z ∈ Metric.ball z₀ 1) : ‖z‖ ≤ R := by
    have h := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' z z₀]
  have hbound (z : ℂ) (hz : ‖z‖ ≤ R) (t : ℝ) :
      ‖f t * Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2)‖ ≤
          ‖f t‖ * (M * Real.exp (-(π / 2) * t ^ 2)) ∧
        ‖f t * ((2 * π * t - π * z) * Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2))‖ ≤
          ‖f t‖ * (M * Real.exp (-(π / 2) * t ^ 2)) := by
    have hk : ‖Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2)‖ *
        (1 + ‖2 * π * t - π * z‖) ≤ M * Real.exp (-(π / 2) * t ^ 2) := norm_kernel_mul_le t hz
    have h₀ := norm_nonneg (Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2))
    have h₁ := norm_nonneg (2 * π * t - π * z)
    rw [norm_mul, norm_mul, norm_mul]
    exact ⟨mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _),
      mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)⟩
  have hint := integrable_norm_mul_exp f M
  have hF : Integrable fun t ↦ f t * Complex.exp (2 * π * t * z₀ - π * t ^ 2 - π / 2 * z₀ ^ 2) :=
    hint.mono' ((Lp.aestronglyMeasurable f).mul (by fun_prop : Continuous _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ (hbound z₀ (by simp [R]) t).1)
  have hdiff (t : ℝ) (z : ℂ) : HasDerivAt
      (fun w ↦ f t * Complex.exp (2 * π * t * w - π * t ^ 2 - π / 2 * w ^ 2))
      (f t * ((2 * π * t - π * z) *
        Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2))) z := by
    have hin : HasDerivAt (fun w : ℂ ↦ 2 * π * t * w - π * t ^ 2 - π / 2 * w ^ 2)
        (2 * π * t - π * z) z :=
      ((((hasDerivAt_id' z).const_mul (2 * π * t : ℂ)).sub_const (π * t ^ 2 : ℂ)).sub
        ((hasDerivAt_pow 2 z).const_mul (π / 2 : ℂ))).congr_deriv (by push_cast; ring)
    exact (hin.cexp.const_mul (f t)).congr_deriv (by ring)
  obtain ⟨hF', hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t ↦ f t * Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2))
    (F' := fun z t ↦ f t * ((2 * π * t - π * z) *
      Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2)))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Filter.Eventually.of_forall fun z ↦
      (Lp.aestronglyMeasurable f).mul (by fun_prop : Continuous _).aestronglyMeasurable) hF
    ((Lp.aestronglyMeasurable f).mul (by fun_prop : Continuous _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t z hz ↦ (hbound z (hR hz) t).2) hint
    (Filter.Eventually.of_forall fun t z _ ↦ hdiff t z)
  exact ⟨hF, hF', hd.const_mul _⟩

/-- The Bargmann transform of a square-integrable function is entire. -/
theorem differentiable_bargmann (f : ℝ →₂[volume] ℂ) : Differentiable ℂ (𝓑 f) :=
  fun z ↦ (hasDerivAt_bargmann f z).2.2.differentiableAt

/-- The derivative of the Bargmann transform of a square-integrable function is entire. -/
theorem differentiable_deriv_bargmann (f : ℝ →₂[volume] ℂ) :
    Differentiable ℂ (deriv (𝓑 f)) :=
  fun z ↦ ((differentiable_bargmann f).analyticAt z).deriv.differentiableAt

/-- The Bargmann transform is the short-time Fourier transform with window `h₀` at `(x, -y)`,
up to the factor `exp (π |z|² / 2 - π i x y)`, where `z = x + i y`. -/
theorem bargmann_eq_stft_hermite₀ (f : ℝ →₂[volume] ℂ) (z : ℂ) :
    𝓑 f z = Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im) *
      𝓥 hermite₀ f (z.re, -z.im) :=
  bargmann_eq_stft_hermite₀_fun f z

/-- The translation-invariant derivative `(B f)' - π z̄ B f` of the Bargmann transform is the
short-time Fourier transform with window `h₁` at `(x, -y)`, up to the factor
`exp (π |z|² / 2 - π i x y)`, where `z = x + i y`. -/
theorem fockDeriv_bargmann_eq_stft_hermite₁ (f : ℝ →₂[volume] ℂ) (z : ℂ) :
    𝓓 π (𝓑 f) z =
      Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im) *
        𝓥 hermite₁ f (z.re, -z.im) := by
  obtain ⟨hF, hF', hd⟩ := hasDerivAt_bargmann f z
  rw [fockDeriv, hd.deriv, bargmann, stft, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hF'.const_mul _) ((hF.const_mul _).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  have key := bargmann_integrand_eq f z t
  have h₁ : conj (hermite₁ (t - z.re)) =
      2 * π * ((t - z.re : ℝ) : ℂ) * conj (hermite₀ (t - z.re)) := by
    rw [hermite₁, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, map_ofNat]
  dsimp only
  rw [h₁]
  simp only [Circle.smul_def, smul_eq_mul] at key ⊢
  rw [show ∀ a b c d e : ℂ, a * (b * (c * (d * e))) = d * (a * (b * (c * e))) from
    fun a b c d e ↦ by ring, ← key]
  linear_combination (norm := (push_cast; ring_nf))
    (-(π : ℂ) * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * f t *
      Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2)) * Complex.add_conj z

/-- The modulus of the Bargmann transform is the spectrogram with window `h₀` at `(x, -y)`,
weighted by `exp (π |z|² / 2)`, where `z = x + i y`. -/
theorem norm_bargmann_eq_stft_hermite₀ (f : ℝ →₂[volume] ℂ) (z : ℂ) :
    ‖𝓑 f z‖ = Real.exp (π / 2 * ‖z‖ ^ 2) * ‖𝓥 hermite₀ f (z.re, -z.im)‖ := by
  rw [bargmann_eq_stft_hermite₀, norm_mul, Complex.norm_exp, norm_factor_re]

/-- The modulus of the translation-invariant derivative of the Bargmann transform is the
spectrogram with window `h₁` at `(x, -y)`, weighted by `exp (π |z|² / 2)`, where `z = x + i y`. -/
theorem norm_fockDeriv_bargmann_eq_stft_hermite₁ (f : ℝ →₂[volume] ℂ) (z : ℂ) :
    ‖𝓓 π (𝓑 f) z‖ =
      Real.exp (π / 2 * ‖z‖ ^ 2) * ‖𝓥 hermite₁ f (z.re, -z.im)‖ := by
  rw [fockDeriv_bargmann_eq_stft_hermite₁, norm_mul, Complex.norm_exp, norm_factor_re]

/-- The Bargmann transform grows at most like `‖f‖ exp (π |z|² / 2)`. -/
theorem norm_bargmann_le (f : ℝ →₂[volume] ℂ) (z : ℂ) :
    ‖𝓑 f z‖ ≤ ‖f‖ * Real.exp (π / 2 * ‖z‖ ^ 2) := by
  rw [bargmann_eq_stft_hermite₀, norm_mul, Complex.norm_exp, norm_factor_re, mul_comm]
  gcongr
  calc ‖𝓥 hermite₀ f (z.re, -z.im)‖
      ≤ (eLpNorm f 2 volume).toReal * (eLpNorm hermite₀ 2 volume).toReal :=
        norm_stft_le_eLpNorm_mul_eLpNorm (memLp_hermite₀ 2) (Lp.memLp f) _
    _ = ‖f‖ := by rw [eLpNorm_hermite₀, ENNReal.toReal_one, mul_one, Lp.norm_def]

private lemma lintegral_enorm_bargmann_sq (f : ℝ →₂[volume] ℂ) :
    ∫⁻ z, ‖𝓑 f z‖ₑ ^ 2 ∂fockMeasure π =
      ∫⁻ z : ℂ, ‖𝓥 hermite₀ f (z.re, -z.im)‖ₑ ^ 2 := by
  have hd : Measurable fun z : ℂ ↦ ENNReal.ofReal (π / π * Real.exp (-π * ‖z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [fockMeasure, lintegral_withDensity_eq_lintegral_mul _ hd
    ((differentiable_bargmann f).continuous.measurable.enorm.pow_const 2)]
  congr 1 with z
  rw [Pi.mul_apply, bargmann_eq_stft_hermite₀, enorm_mul, mul_pow, ← mul_assoc,
    ← ofReal_norm (Complex.exp _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), Complex.norm_exp, norm_factor_re, ← Real.exp_nat_mul,
    div_self Real.pi_ne_zero, one_mul, ← Real.exp_add,
    show -π * ‖z‖ ^ 2 + ((2 : ℕ) : ℝ) * (π / 2 * ‖z‖ ^ 2) = 0 by push_cast; ring, Real.exp_zero,
    ENNReal.ofReal_one, one_mul]

/-- The Bargmann transform is an isometry from `L²(ℝ)` into the Fock space `F²_π`. -/
theorem eLpNorm_bargmann (f : ℝ →₂[volume] ℂ) :
    eLpNorm (𝓑 f) 2 (fockMeasure π) = eLpNorm f 2 volume := by
  set h := (memLp_hermite₀ 2).toLp hermite₀
  have hΦ : MeasurePreserving (fun z : ℂ ↦ (z.re, -z.im)) :=
    ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).comp
      Complex.volume_preserving_equiv_real_prod
  have hae : 𝓥 hermite₀ f =ᵐ[volume] 𝓥₂ h f := by
    filter_upwards [coeFn_stftCLM h f] with p hp
    rw [hp, stft_congr_ae (memLp_hermite₀ 2).coeFn_toLp (Filter.EventuallyEq.refl _ _)]
  have hmeas := (Lp.aestronglyMeasurable (𝓥₂ h f)).congr hae.symm
  have h₁ : eLpNorm (𝓑 f) 2 (fockMeasure π) =
      eLpNorm (𝓥 hermite₀ f ∘ fun z : ℂ ↦ (z.re, -z.im)) 2 volume := by
    refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
    simp only [eLpNorm_two_sq_eq_lintegral _ _
      (differentiable_bargmann f).continuous.aestronglyMeasurable,
      eLpNorm_two_sq_eq_lintegral _ _ (hmeas.comp_measurePreserving hΦ),
      lintegral_enorm_bargmann_sq, Function.comp_apply]
  rw [h₁, eLpNorm_comp_measurePreserving hmeas hΦ, eLpNorm_congr_ae hae,
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (𝓥₂ h f)), ← Lp.norm_def, norm_stftCLM,
    Lp.norm_toLp, eLpNorm_hermite₀, ENNReal.toReal_one, mul_one, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

/-- The Bargmann transform of a square-integrable function lies in the Fock space `F²_π`. -/
theorem bargmann_mem_fockSpace (f : ℝ →₂[volume] ℂ) : 𝓑 f ∈ fockSpace π :=
  ⟨differentiable_bargmann f, by rw [memLp_iff, eLpNorm_bargmann]; exact Lp.eLpNorm_lt_top f⟩

/-- The Gaussian weight of `F²_π` turns `|𝓓 π (B f)|²` into the spectrogram with window
`h₁`. -/
private lemma fockWeight_mul_enorm_sq (f : ℝ →₂[volume] ℂ) (z : ℂ) :
    ENNReal.ofReal (π / π * Real.exp (-π * ‖z‖ ^ 2)) * ‖𝓓 π (𝓑 f) z‖ₑ ^ 2 =
      ‖𝓥 hermite₁ f (z.re, -z.im)‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm (𝓥 _ _ _), norm_fockDeriv_bargmann_eq_stft_hermite₁,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), div_self Real.pi_ne_zero, one_mul, mul_pow,
    ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  norm_num
  ring_nf
  simp

private lemma lintegral_stft_hermite₁_lt_top (f : ℝ →₂[volume] ℂ) :
    ∫⁻ z : ℂ, ‖𝓥 hermite₁ f (z.re, -z.im)‖ₑ ^ 2 < ⊤ := by
  set ψ := (memLp_hermite₁ 2).toLp hermite₁
  have hσ : MeasurePreserving (fun z : ℂ ↦ (z.re, -z.im)) :=
    ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).comp
      Complex.volume_preserving_equiv_real_prod
  have hψ : 𝓥 hermite₁ f = 𝓥 ψ f :=
    funext (stft_congr_ae (memLp_hermite₁ 2).coeFn_toLp.symm (Filter.EventuallyEq.refl _ _))
  have h := (memLp_stft ψ f).eLpNorm_lt_top
  rw [← eLpNorm_comp_measurePreserving (memLp_stft ψ f).aestronglyMeasurable hσ] at h
  have h₂ := ENNReal.pow_lt_top (n := 2) h
  rw [eLpNorm_two_sq_eq_lintegral _ _
    ((memLp_stft ψ f).aestronglyMeasurable.comp_measurePreserving hσ)] at h₂
  rw [hψ]
  exact h₂

/-- The translation-invariant derivative of a Bargmann transform lies in `𝒫²_π`. -/
theorem fockDeriv_bargmann_mem_polyanalyticFockSpace (f : ℝ →₂[volume] ℂ) :
    𝓓 π (𝓑 f) ∈ polyanalyticFockSpace 2 π := by
  have hp := is_polyanalytic_fockDeriv π (differentiable_bargmann f)
  refine ⟨hp, (memLp_fockMeasure_iff (continuous_of_is_polyanalytic hp)).mpr ?_⟩
  simp_rw [fockWeight_mul_enorm_sq]
  exact lintegral_stft_hermite₁_lt_top f

/-- The Wronskian of two Bargmann transforms lies in `F²_{2π}`. -/
theorem wronskian_bargmann_mem_fockSpace (f h : ℝ →₂[volume] ℂ) :
    wronskian (𝓑 f) (𝓑 h) ∈ fockSpace (2 * π) := by
  -- The terms with `z̄` cancel, so the Wronskian is built from the translation-invariant
  -- derivatives.
  have hW : wronskian (𝓑 f) (𝓑 h) =
      𝓑 f * 𝓓 π (𝓑 h) - 𝓑 h * 𝓓 π (𝓑 f) := by
    funext z
    simp only [wronskian, fockDeriv, Pi.sub_apply, Pi.mul_apply]
    ring
  have hmem := Submodule.sub_mem _
    (mul_mem_polyanalyticFockSpace Real.pi_pos Real.pi_pos (bargmann_mem_fockSpace f)
      (fockDeriv_bargmann_mem_polyanalyticFockSpace h))
    (mul_mem_polyanalyticFockSpace Real.pi_pos Real.pi_pos (bargmann_mem_fockSpace h)
      (fockDeriv_bargmann_mem_polyanalyticFockSpace f))
  rw [← hW, ← two_mul] at hmem
  exact ⟨((differentiable_bargmann f).mul (differentiable_deriv_bargmann h)).sub
    ((differentiable_deriv_bargmann f).mul (differentiable_bargmann h)), hmem.2⟩

/-- The Bargmann transform is additive on `L²`. -/
theorem bargmann_add (f g : ℝ →₂[volume] ℂ) : 𝓑 ⇑(f + g) = 𝓑 f + 𝓑 g := by
  funext z
  rw [Pi.add_apply, bargmann_eq_stft_hermite₀_fun, bargmann_eq_stft_hermite₀_fun,
    bargmann_eq_stft_hermite₀_fun, ← mul_add,
    stft_congr_ae (Filter.EventuallyEq.refl _ _) (Lp.coeFn_add f g),
    stft_add_right (memLp_hermite₀ 2) (Lp.memLp f) (Lp.memLp g)]

/-- The Bargmann transform is homogeneous on `L²`. -/
theorem bargmann_smul (c : ℂ) (f : ℝ →₂[volume] ℂ) : 𝓑 ⇑(c • f) = c • 𝓑 f := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul, bargmann_eq_stft_hermite₀_fun, bargmann_eq_stft_hermite₀_fun,
    stft_congr_ae (Filter.EventuallyEq.refl _ _) (Lp.coeFn_smul c f), stft_smul_right]
  ring

/-- The Bargmann transform of `conj ∘ f` at `z̄` is the complex conjugate of the Bargmann
transform of `f` at `z`. -/
theorem bargmann_conj (f : ℝ → ℂ) (z : ℂ) :
    𝓑 (fun t ↦ conj (f t)) (conj z) = conj (𝓑 f z) := by
  rw [bargmann, bargmann, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 2 with t
  simp [← Complex.exp_conj, map_ofNat]

/-- Modulating a function by `ξ` shifts its Bargmann transform by `i ξ`, up to an exponential
factor. -/
theorem bargmann_modulation (ξ : ℝ) (f : ℝ → ℂ) (z : ℂ) :
    𝓑 (modulation ξ f) z =
      Complex.exp (π * Complex.I * ξ * z - π * ξ ^ 2 / 2) * 𝓑 f (z + ξ * Complex.I) := by
  rw [bargmann, bargmann, mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  congr 1 with t
  have h : Complex.exp (((2 * π * ⟪t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2) =
      Complex.exp (π * Complex.I * ξ * z - π * ξ ^ 2 / 2) *
        Complex.exp (2 * π * t * (z + ξ * Complex.I) - π * t ^ 2 -
          π / 2 * (z + ξ * Complex.I) ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add, Real.inner_apply]
    congr 1
    push_cast
    linear_combination ((π : ℂ) / 2 * ξ ^ 2) * Complex.I_sq
  simp only [modulation_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  linear_combination f t * h

/-- The translation-invariant derivative `F' - π z̄ F` of the Bargmann transform is shifted by
`i ξ` under modulation by `ξ`, up to the same exponential factor. -/
theorem fockDeriv_bargmann_modulation (ξ : ℝ) (f : ℝ →₂[volume] ℂ) (z : ℂ) :
    𝓓 π (𝓑 (modulation ξ f)) z =
      Complex.exp (π * Complex.I * ξ * z - π * ξ ^ 2 / 2) *
        𝓓 π (𝓑 f) (z + ξ * Complex.I) := by
  unfold fockDeriv
  set E := fun u : ℂ ↦ Complex.exp (π * Complex.I * ξ * u - π * ξ ^ 2 / 2)
  have hE : HasDerivAt E (E z * (π * Complex.I * ξ)) z := by
    simpa using (((hasDerivAt_id z).const_mul (π * Complex.I * ξ)).sub_const
      (π * ξ ^ 2 / 2 : ℂ)).cexp
  have hB := (differentiable_bargmann f (z + ξ * Complex.I)).hasDerivAt.comp_add_const z
    (ξ * Complex.I)
  have hfun : 𝓑 (modulation ξ f) = fun u ↦ E u * 𝓑 f (u + ξ * Complex.I) :=
    funext (bargmann_modulation ξ f)
  have hd : HasDerivAt (fun u ↦ E u * 𝓑 f (u + ξ * Complex.I)) _ z := hE.mul hB
  rw [hfun, hd.deriv]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The Bargmann transform is injective on `L²`. -/
theorem bargmann_injective : Function.Injective fun f : ℝ →₂[volume] ℂ ↦ 𝓑 f := by
  set h := (memLp_hermite₀ 2).toLp hermite₀
  have hh : h ≠ 0 := by
    rw [← norm_ne_zero_iff, Lp.norm_toLp, eLpNorm_hermite₀, ENNReal.toReal_one]
    exact one_ne_zero
  intro f g hfg
  refine stft_injective hh (funext fun p ↦ ?_)
  have hp := congrFun hfg ⟨p.1, -p.2⟩
  simp only [bargmann_eq_stft_hermite₀, neg_neg] at hp
  have hp' := mul_left_cancel₀ (Complex.exp_ne_zero _) hp
  dsimp only
  rw [stft_congr_ae (memLp_hermite₀ 2).coeFn_toLp (Filter.EventuallyEq.refl _ (f : ℝ → ℂ)),
    stft_congr_ae (memLp_hermite₀ 2).coeFn_toLp (Filter.EventuallyEq.refl _ (g : ℝ → ℂ))]
  exact hp'

/-- The Fock derivative of the Bargmann transform of a frequency-shifted signal is, up to the
usual exponential factor, the short-time Fourier transform with window `h₁` shifted in
frequency. -/
theorem fockDeriv_bargmann_timeFrequencyShiftₗᵢ (p : ℝ →₂[volume] ℂ) (η : ℝ) (z : ℂ) :
    𝓓 π (𝓑 (timeFrequencyShiftₗᵢ ((0 : ℝ), η) p)) z =
      Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im) *
        𝓥 hermite₁ p (z.re, -z.im - η) := by
  rw [fockDeriv_bargmann_eq_stft_hermite₁, stft_timeFrequencyShiftₗᵢ_zero]

/-- The product of the Fock derivatives of two Bargmann transforms lies in the polyanalytic Fock
space `𝒫³_{2π}`. -/
theorem fockDeriv_bargmann_mul_mem (p q : ℝ →₂[volume] ℂ) :
    𝓓 π (𝓑 p) * 𝓓 π (𝓑 q) ∈ polyanalyticFockSpace 3 (2 * π) := by
  have hp := fockDeriv_bargmann_mem_polyanalyticFockSpace p
  have hq := fockDeriv_bargmann_mem_polyanalyticFockSpace q
  refine ⟨is_polyanalytic_mul hp.1 hq.1, ?_⟩
  -- The spectrogram of `q` is bounded, so `𝓓 π (B q)` grows like `exp (π |z|² / 2)`.
  have hbound (z : ℂ) : ‖𝓓 π (𝓑 q) z‖ ≤
      ‖q‖ * (eLpNorm hermite₁ 2 volume).toReal * Real.exp (π / 2 * ‖z‖ ^ 2) := by
    rw [norm_fockDeriv_bargmann_eq_stft_hermite₁, mul_comm (Real.exp _)]
    gcongr
    simpa [Lp.norm_def] using
      norm_stft_le_eLpNorm_mul_eLpNorm (memLp_hermite₁ 2) (Lp.memLp q) (z.re, -z.im)
  rw [mul_comm, two_mul]
  exact memLp_mul_fockMeasure Real.pi_pos Real.pi_pos (continuous_of_is_polyanalytic hq.1)
    (continuous_of_is_polyanalytic hp.1) hbound hp.2

/-- The Bargmann transform of a real-valued signal commutes with complex conjugation:
`B f (conj z) = conj (B f z)`. -/
theorem bargmann_conj_of_im_eq_zero {f : ℝ →₂[volume] ℂ} (hf : ∀ᵐ t ∂volume, (f t).im = 0)
    (z : ℂ) : 𝓑 f (conj z) = conj (𝓑 f z) := by
  rw [← bargmann_conj]
  unfold bargmann
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf] with t ht
  rw [Complex.conj_eq_iff_im.mpr ht]

/-- The derivative of the Bargmann transform of a real-valued signal commutes with complex
conjugation. -/
theorem deriv_bargmann_conj_of_im_eq_zero {f : ℝ →₂[volume] ℂ}
    (hf : ∀ᵐ t ∂volume, (f t).im = 0) (z : ℂ) :
    deriv (𝓑 f) (conj z) = conj (deriv (𝓑 f) z) := by
  have hsymm : conj ∘ 𝓑 f ∘ conj = 𝓑 f := by
    funext u
    simp [bargmann_conj_of_im_eq_zero hf]
  have := HasDerivAt.conj_conj (differentiable_bargmann f z).hasDerivAt
  rw [hsymm] at this
  exact this.deriv

end PhaseRetrieval
