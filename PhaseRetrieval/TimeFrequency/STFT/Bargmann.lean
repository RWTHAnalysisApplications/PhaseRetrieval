/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.TimeFrequency.STFT.Hermite
import PhaseRetrieval.TimeFrequency.STFT.OrthogonalityRelations

/-!
# The Bargmann transform

The Bargmann transform `B f z = 2^{1/4} ∫ f t exp (2π t z - π t² - π z² / 2) dt` of a
square-integrable function on the real line is an entire function. Up to the factor
`exp (π |z|² / 2 - π i x y)`, it is the short-time Fourier transform with window `h₀` at
`(x, -y)`, where `z = x + i y`, and the same factor relates the translation-invariant derivative
`(B f)' - π z̄ B f` to the short-time Fourier transform with window `h₁`. Consequently the
Bargmann transform is an isometry into the Fock space of entire functions square integrable
against `exp (-π |z|²)`, and in particular injective.
-/

open MeasureTheory
open scoped Real ComplexConjugate InnerProductSpace FourierTransform

namespace PhaseRetrieval

/-- The Bargmann transform `B f z = 2^{1/4} ∫ f t exp (2π t z - π t² - π z² / 2) dt`. -/
noncomputable def bargmann (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    ∫ t : ℝ, f t * Complex.exp (2 * π * t * z - π * t ^ 2 - π / 2 * z ^ 2)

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

private lemma integral_norm_sq_eq {W : Type*} [MeasurableSpace W] {μ : Measure W}
    (F : W →₂[μ] ℂ) : ∫ x, ‖F x‖ ^ 2 ∂μ = ‖F‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  simp_rw [inner_self_eq_norm_sq]

private lemma bargmann_eq_stft_hermite₀_fun (f : ℝ → ℂ) (z : ℂ) :
    bargmann f z = Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im) *
      stft hermite₀ f (z.re, -z.im) := by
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
      HasDerivAt (bargmann f) ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ∫ t : ℝ, f t *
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
theorem differentiable_bargmann (f : ℝ →₂[volume] ℂ) : Differentiable ℂ (bargmann f) :=
  fun z ↦ (hasDerivAt_bargmann f z).2.2.differentiableAt

/-- The Bargmann transform is the short-time Fourier transform with window `h₀` at `(x, -y)`,
up to the factor `exp (π |z|² / 2 - π i x y)`, where `z = x + i y`. -/
theorem bargmann_eq_stft_hermite₀ (f : ℝ →₂[volume] ℂ) (z : ℂ) :
    bargmann f z = Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im) *
      stft hermite₀ f (z.re, -z.im) :=
  bargmann_eq_stft_hermite₀_fun f z

/-- The translation-invariant derivative `(B f)' - π z̄ B f` of the Bargmann transform is the
short-time Fourier transform with window `h₁` at `(x, -y)`, up to the factor
`exp (π |z|² / 2 - π i x y)`, where `z = x + i y`. -/
theorem deriv_bargmann_sub_mul_bargmann_eq_stft_hermite₁ (f : ℝ →₂[volume] ℂ) (z : ℂ) :
    deriv (bargmann f) z - π * conj z * bargmann f z =
      Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im) *
        stft hermite₁ f (z.re, -z.im) := by
  obtain ⟨hF, hF', hd⟩ := hasDerivAt_bargmann f z
  rw [hd.deriv, bargmann, stft, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub (hF'.const_mul _) ((hF.const_mul _).const_mul _)]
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

/-- The Bargmann transform grows at most like `‖f‖ exp (π |z|² / 2)`. -/
theorem norm_bargmann_le (f : ℝ →₂[volume] ℂ) (z : ℂ) :
    ‖bargmann f z‖ ≤ ‖f‖ * Real.exp (π / 2 * ‖z‖ ^ 2) := by
  rw [bargmann_eq_stft_hermite₀, norm_mul, Complex.norm_exp, norm_factor_re, mul_comm]
  gcongr
  calc ‖stft hermite₀ f (z.re, -z.im)‖
      ≤ (eLpNorm f 2 volume).toReal * (eLpNorm hermite₀ 2 volume).toReal :=
        norm_stft_le_eLpNorm_mul_eLpNorm (memLp_hermite₀ 2) (Lp.memLp f) _
    _ = ‖f‖ := by rw [eLpNorm_hermite₀, ENNReal.toReal_one, mul_one, Lp.norm_def]

/-- The Bargmann transform is an isometry into the Fock space with weight `exp (-π |z|²)`. -/
theorem integral_norm_bargmann_sq (f : ℝ →₂[volume] ℂ) :
    ∫ z : ℂ, ‖bargmann f z‖ ^ 2 * Real.exp (-π * ‖z‖ ^ 2) = ‖f‖ ^ 2 := by
  set h := (memLp_hermite₀ 2).toLp hermite₀
  have hrefl : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, -p.2)) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  calc ∫ z : ℂ, ‖bargmann f z‖ ^ 2 * Real.exp (-π * ‖z‖ ^ 2)
      = ∫ z : ℂ, ‖stft hermite₀ f (z.re, -z.im)‖ ^ 2 := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [bargmann_eq_stft_hermite₀, norm_mul, Complex.norm_exp, norm_factor_re, mul_pow,
          ← Real.exp_nat_mul, mul_right_comm, ← Real.exp_add]
        rw [show ((2 : ℕ) : ℝ) * (π / 2 * ‖z‖ ^ 2) + -π * ‖z‖ ^ 2 = 0 by push_cast; ring,
          Real.exp_zero, one_mul]
    _ = ∫ p : ℝ × ℝ, ‖stft hermite₀ f (p.1, -p.2)‖ ^ 2 :=
        Complex.volume_preserving_equiv_real_prod.integral_comp'
          (g := fun p : ℝ × ℝ ↦ ‖stft hermite₀ f (p.1, -p.2)‖ ^ 2)
    _ = ∫ p : ℝ × ℝ, ‖stft hermite₀ f p‖ ^ 2 :=
        hrefl.integral_comp (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.neg ℝ)).measurableEmbedding (fun p ↦ ‖stft hermite₀ f p‖ ^ 2)
    _ = ‖stftCLM h f‖ ^ 2 := by
        rw [← integral_norm_sq_eq]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_stftCLM h f] with p hp
        rw [hp, stft_congr_ae (memLp_hermite₀ 2).coeFn_toLp (Filter.EventuallyEq.refl _ _)]
    _ = ‖f‖ ^ 2 := by
        rw [norm_stftCLM, Lp.norm_toLp, eLpNorm_hermite₀, ENNReal.toReal_one, mul_one]

/-- The Bargmann transform is additive on `L²`. -/
theorem bargmann_add (f g : ℝ →₂[volume] ℂ) : bargmann (f + g) = bargmann f + bargmann g := by
  funext z
  rw [Pi.add_apply, bargmann_eq_stft_hermite₀_fun, bargmann_eq_stft_hermite₀_fun,
    bargmann_eq_stft_hermite₀_fun, ← mul_add,
    stft_add_right (memLp_hermite₀ 2) (Lp.memLp f) (Lp.memLp g)]

/-- The Bargmann transform is homogeneous on `L²`. -/
theorem bargmann_smul (c : ℂ) (f : ℝ →₂[volume] ℂ) : bargmann (c • f) = c • bargmann f := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul, bargmann_eq_stft_hermite₀_fun, bargmann_eq_stft_hermite₀_fun,
    stft_smul_right]
  ring

/-- The Bargmann transform of `conj ∘ f` at `z̄` is the complex conjugate of the Bargmann
transform of `f` at `z`. -/
theorem bargmann_conj (f : ℝ → ℂ) (z : ℂ) :
    bargmann (fun t ↦ conj (f t)) (conj z) = conj (bargmann f z) := by
  rw [bargmann, bargmann, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 2 with t
  simp [← Complex.exp_conj, map_ofNat]

/-- The Bargmann transform is injective on `L²`. -/
theorem bargmann_injective : Function.Injective fun f : ℝ →₂[volume] ℂ ↦ bargmann f := by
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

end PhaseRetrieval
