/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.STFT.Basic
import PhaseRetrieval.TimeFrequency.STFT.Bargmann
import PhaseRetrieval.Analysis.Complex.Wronskian

/-!
# Three-window phase retrieval with real-valued windows

The three real-valued windows `h₁`, `2 cos (2π t) h₁` and `2 cos (2π t + π / 4) h₁` do phase
retrieval on every sampling set `S ⊆ ℝ²` that is invariant under the frequency shifts `(0, ±1)`,
provided the corresponding set `{x - i ω : (x, ω) ∈ S} ⊆ ℂ` is a set of uniqueness for the
polyanalytic Fock space `𝒫³_{2π}`. In particular, if every lattice of covolume less than `1 / 6` is
a set of uniqueness for `𝒫³_{2π}`, the three windows do phase retrieval on every lattice of
covolume less than `1 / 6` containing `(0, 1)`.
-/

open MeasureTheory
open scoped Real ComplexConjugate InnerProductSpace FourierTransform

namespace PhaseRetrieval

/-- The three real-valued windows `h₁`, `2 cos (2π t) h₁` and `2 cos (2π t + π / 4) h₁`. -/
noncomputable def threeRealWindows : Fin 3 → ℝ →₂[volume] ℂ :=
  ![(memLp_hermite₁ 2).toLp hermite₁, (memLp_cosHermite₁ 0 2).toLp (cosHermite₁ 0),
    (memLp_cosHermite₁ (π / 4) 2).toLp (cosHermite₁ (π / 4))]

private lemma stft_timeFrequencyShiftₗᵢ_zero (g : ℝ → ℂ) (η : ℝ) (p : ℝ →₂[volume] ℂ)
    (w : ℝ × ℝ) : stft g (timeFrequencyShiftₗᵢ ((0 : ℝ), η) p) w = stft g p (w.1, w.2 - η) := by
  rw [stft_congr_ae (Filter.EventuallyEq.refl _ g) (coeFn_timeFrequencyShiftₗᵢ _ p),
    stft_timeFrequencyShift]
  simp only [inner_zero_left, neg_zero, AddChar.map_zero_eq_one, one_smul]
  congr 1
  ext <;> simp

private lemma cosHermite₁_eq (θ : ℝ) :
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

private lemma stft_cosHermite₁ (θ : ℝ) (p : ℝ →₂[volume] ℂ) (w : ℝ × ℝ) :
    stft (cosHermite₁ θ) p w =
      Complex.exp (-θ * Complex.I) * ((𝐞 w.1 : ℂ) * stft hermite₁ p (w.1, w.2 + 1)) +
        Complex.exp (θ * Complex.I) * ((𝐞 (-w.1) : ℂ) * stft hermite₁ p (w.1, w.2 - 1)) := by
  have hm (η : ℝ) (c : ℂ) : MemLp (c • modulation η hermite₁) 2 :=
    (memLp_modulation_iff.mpr (memLp_hermite₁ 2)).const_smul c
  rw [cosHermite₁_eq, stft_add_left (hm _ _) (hm _ _) (Lp.memLp p), stft_smul_left,
    stft_smul_left, stft_modulation_left, stft_modulation_left, ← Complex.exp_conj,
    ← Complex.exp_conj]
  simp [sub_eq_add_neg, Circle.smul_def]

/-- Equal moduli of `a`, `b`, `a + b` and `a + i b` determine `(a, b)` up to a common unimodular
factor, so the determinant `a d - c b` vanishes. -/
private lemma mul_sub_mul_eq_zero {a b c d : ℂ} (h₁ : ‖a‖ = ‖c‖) (h₂ : ‖b‖ = ‖d‖)
    (h₃ : ‖a + b‖ = ‖c + d‖) (h₄ : ‖a + Complex.I * b‖ = ‖c + Complex.I * d‖) :
    a * d - c * b = 0 := by
  have hsq {x y : ℂ} (h : ‖x‖ = ‖y‖) : x * conj x = y * conj y := by
    rw [Complex.mul_conj', Complex.mul_conj', h]
  have e₁ := hsq h₁
  have e₂ := hsq h₂
  have e₃ := hsq h₃
  have e₄ := hsq h₄
  simp only [map_add, map_mul, Complex.conj_I] at e₃ e₄
  have e₅ : a * conj b = c * conj d := by
    linear_combination (norm := ring_nf) (1 / 2 : ℂ) * e₃ + (Complex.I / 2) * e₄ -
      (1 / 2 + Complex.I / 2) * e₁ - (1 / 2 + Complex.I / 2) * e₂
    simp only [Complex.I_sq, pow_three, Complex.I_mul_I]
    ring
  have e₆ : conj a * b = conj c * d := by
    simpa [mul_comm] using congrArg conj e₅
  have hz : (a * d - c * b) * conj (a * d - c * b) = 0 := by
    simp only [map_sub, map_mul]
    linear_combination (d * conj d) * e₁ - (conj c * d) * e₅ - (c * conj d) * e₆ +
      (c * conj c) * e₂
  rwa [Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at hz

private lemma differentiable_deriv_bargmann (p : ℝ →₂[volume] ℂ) :
    Differentiable ℂ (deriv (bargmann p)) :=
  fun z ↦ ((differentiable_bargmann p).analyticAt z).deriv.differentiableAt

private lemma continuous_fockDeriv_bargmann (p : ℝ →₂[volume] ℂ) :
    Continuous (fockDeriv π (bargmann p)) := by
  unfold fockDeriv
  exact (differentiable_deriv_bargmann p).continuous.sub
    ((continuous_const.mul Complex.continuous_conj).mul (differentiable_bargmann p).continuous)

private lemma norm_fockDeriv_bargmann (p : ℝ →₂[volume] ℂ) (z : ℂ) :
    ‖fockDeriv π (bargmann p) z‖ =
      Real.exp (π / 2 * ‖z‖ ^ 2) * ‖stft hermite₁ p (z.re, -z.im)‖ := by
  rw [fockDeriv_bargmann_eq_stft_hermite₁, norm_mul, Complex.norm_exp, Complex.sub_re,
    Complex.ofReal_re]
  simp

/-- The Gaussian weight of `F²_π` turns `|fockDeriv π (B p)|²` into the spectrogram with window
`h₁`. -/
private lemma fockWeight_mul_enorm_sq (p : ℝ →₂[volume] ℂ) (z : ℂ) :
    ENNReal.ofReal (π / π * Real.exp (-π * ‖z‖ ^ 2)) * ‖fockDeriv π (bargmann p) z‖ₑ ^ 2 =
      ‖stft hermite₁ p (z.re, -z.im)‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm (stft _ _ _), norm_fockDeriv_bargmann,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), div_self Real.pi_ne_zero, one_mul, mul_pow,
    ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  norm_num
  ring_nf
  simp

private lemma lintegral_stft_hermite₁_lt_top (p : ℝ →₂[volume] ℂ) :
    ∫⁻ z : ℂ, ‖stft hermite₁ p (z.re, -z.im)‖ₑ ^ 2 < ⊤ := by
  set ψ := (memLp_hermite₁ 2).toLp hermite₁
  have hσ : MeasurePreserving (fun z : ℂ ↦ (z.re, -z.im)) :=
    ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).comp
      Complex.volume_preserving_equiv_real_prod
  have hψ : stft hermite₁ p = stft ψ p :=
    funext (stft_congr_ae (memLp_hermite₁ 2).coeFn_toLp.symm (Filter.EventuallyEq.refl _ _))
  have h := (memLp_stft ψ p).eLpNorm_lt_top
  rw [← eLpNorm_comp_measurePreserving (memLp_stft ψ p).aestronglyMeasurable hσ] at h
  have h₂ := ENNReal.pow_lt_top (n := 2) h
  rw [eLpNorm_two_sq_eq_lintegral] at h₂
  rw [hψ]
  exact h₂

private lemma memLp_fockMeasure {α : ℝ} {U : ℂ → ℂ} (hU : Continuous U)
    (h : ∫⁻ z, ENNReal.ofReal (α / π * Real.exp (-α * ‖z‖ ^ 2)) * ‖U z‖ₑ ^ 2 < ⊤) :
    MemLp U 2 (fockMeasure α) := by
  refine ⟨hU.aestronglyMeasurable, ?_⟩
  have hd : Measurable fun z : ℂ ↦ ENNReal.ofReal (α / π * Real.exp (-α * ‖z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have h₂ : eLpNorm U 2 (fockMeasure α) ^ 2 < ⊤ := by
    rwa [eLpNorm_two_sq_eq_lintegral, fockMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hd (hU.measurable.enorm.pow_const 2)]
  simpa using h₂

private lemma fockDeriv_bargmann_mem (p : ℝ →₂[volume] ℂ) :
    fockDeriv π (bargmann p) ∈ polyanalyticFockSpace 2 π := by
  refine ⟨is_polyanalytic_fockDeriv π (differentiable_bargmann p),
    memLp_fockMeasure (continuous_fockDeriv_bargmann p) ?_⟩
  simp_rw [fockWeight_mul_enorm_sq]
  exact lintegral_stft_hermite₁_lt_top p

private lemma fockDeriv_bargmann_mul_mem (p q : ℝ →₂[volume] ℂ) :
    fockDeriv π (bargmann p) * fockDeriv π (bargmann q) ∈ polyanalyticFockSpace 3 (2 * π) := by
  refine ⟨is_polyanalytic_mul (is_polyanalytic_fockDeriv π (differentiable_bargmann p))
    (is_polyanalytic_fockDeriv π (differentiable_bargmann q)),
    memLp_fockMeasure ((continuous_fockDeriv_bargmann p).mul (continuous_fockDeriv_bargmann q)) ?_⟩
  -- The spectrogram of `q` is bounded, and that of `p` is integrable.
  set B := ‖q‖ * (eLpNorm hermite₁ 2 volume).toReal
  have hB (w : ℝ × ℝ) : ‖stft hermite₁ q w‖ₑ ≤ ENNReal.ofReal B := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [B, Lp.norm_def, mul_comm] using
      norm_stft_le_eLpNorm_mul_eLpNorm (memLp_hermite₁ 2) (Lp.memLp q) w
  calc ∫⁻ z, ENNReal.ofReal (2 * π / π * Real.exp (-(2 * π) * ‖z‖ ^ 2)) *
        ‖(fockDeriv π (bargmann p) * fockDeriv π (bargmann q)) z‖ₑ ^ 2
      = ∫⁻ z : ℂ,
          2 * (‖stft hermite₁ p (z.re, -z.im)‖ₑ ^ 2 * ‖stft hermite₁ q (z.re, -z.im)‖ₑ ^ 2) := by
        congr 1 with z
        rw [← fockWeight_mul_enorm_sq, ← fockWeight_mul_enorm_sq, Pi.mul_apply, enorm_mul, mul_pow]
        have hw : ENNReal.ofReal (2 * π / π * Real.exp (-(2 * π) * ‖z‖ ^ 2)) =
            2 * (ENNReal.ofReal (π / π * Real.exp (-π * ‖z‖ ^ 2)) *
              ENNReal.ofReal (π / π * Real.exp (-π * ‖z‖ ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num), div_self Real.pi_ne_zero, one_mul,
            ← Real.exp_add]
          congr 1
          field_simp
          ring_nf
        rw [hw]
        ring
    _ ≤ ∫⁻ z : ℂ, 2 * ENNReal.ofReal B ^ 2 * ‖stft hermite₁ p (z.re, -z.im)‖ₑ ^ 2 := by
        refine lintegral_mono fun z ↦ ?_
        rw [mul_assoc, mul_comm (‖stft hermite₁ p _‖ₑ ^ 2)]
        gcongr
        exact hB _
    _ < ⊤ := by
        have hc : 2 * ENNReal.ofReal B ^ 2 ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        rw [lintegral_const_mul' _ _ hc]
        exact ENNReal.mul_lt_top hc.lt_top (lintegral_stft_hermite₁_lt_top p)

/-- A modulation `M₋₁ f` is never a multiple of `M₁ f` unless `f = 0`: the quotient
`exp (-4π i t)` is not constant on a set of positive measure. -/
private lemma eq_zero_of_modulation_eq_smul {f : ℝ →₂[volume] ℂ} {c : ℂ}
    (hfc : timeFrequencyShiftₗᵢ ((0 : ℝ), -1) f = c • timeFrequencyShiftₗᵢ ((0 : ℝ), 1) f) :
    f = 0 := by
  set T := {t : ℝ | (𝐞 (-t) : ℂ) = c * 𝐞 t}
  have hc {t : ℝ} (ht : t ∈ T) : c = Complex.exp (((-4 * π * t : ℝ) : ℂ) * Complex.I) := by
    have ht' : (𝐞 (-t) : ℂ) = c * 𝐞 t := ht
    rw [Real.fourierChar_apply, Real.fourierChar_apply] at ht'
    have hunit : Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-4 * π * t : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * π * -t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    apply mul_left_cancel₀ (Complex.exp_ne_zero (((2 * π * t : ℝ) : ℂ) * Complex.I))
    rw [hunit, ht']
    ring
  have hT : T.Countable := by
    rcases T.eq_empty_or_nonempty with hT | ⟨t₀, ht₀⟩
    · simp [hT]
    refine (Set.countable_range fun n : ℤ ↦ t₀ - n / 2).mono fun t ht ↦ ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp ((hc ht).symm.trans (hc ht₀))
    have him := congrArg Complex.im hn
    simp at him
    refine ⟨n, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
    linear_combination him / 4
  have hae : ∀ᵐ t ∂volume, t ∉ T := measure_eq_zero_iff_ae_notMem.mp (hT.measure_zero volume)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [coeFn_timeFrequencyShiftₗᵢ ((0 : ℝ), -1) f,
    coeFn_timeFrequencyShiftₗᵢ ((0 : ℝ), 1) f,
    Lp.coeFn_smul c (timeFrequencyShiftₗᵢ ((0 : ℝ), 1) f), hae] with t h₁ h₂ h₃ ht
  have := congrArg (fun g : ℝ →₂[volume] ℂ ↦ g t) hfc
  rw [h₁, h₃, Pi.smul_apply, h₂] at this
  simp only [timeFrequencyShift_apply, sub_zero, Real.inner_apply, mul_one, mul_neg,
    Circle.smul_def, smul_eq_mul] at this
  have hne : (𝐞 (-t) : ℂ) - c * 𝐞 t ≠ 0 := sub_ne_zero.mpr ht
  have hmul : ((𝐞 (-t) : ℂ) - c * 𝐞 t) * f t = 0 := by linear_combination this
  exact (mul_eq_zero.mp hmul).resolve_left hne

private lemma stft_threeRealWindows (p : ℝ →₂[volume] ℂ) (w : ℝ × ℝ) :
    stft (threeRealWindows 0) p w = stft hermite₁ p w ∧
      stft (threeRealWindows 1) p w = stft (cosHermite₁ 0) p w ∧
        stft (threeRealWindows 2) p w = stft (cosHermite₁ (π / 4)) p w :=
  ⟨stft_congr_ae (memLp_hermite₁ 2).coeFn_toLp (Filter.EventuallyEq.refl _ _) w,
    stft_congr_ae (memLp_cosHermite₁ 0 2).coeFn_toLp (Filter.EventuallyEq.refl _ _) w,
    stft_congr_ae (memLp_cosHermite₁ (π / 4) 2).coeFn_toLp (Filter.EventuallyEq.refl _ _) w⟩

/-- Equal spectrograms with the three windows at `w`, `w + (0, 1)` and `w - (0, 1)` force the
determinant of the frequency-shifted short-time Fourier transforms with window `h₁` to vanish. -/
private lemma stft_mul_stft_sub_eq_zero {S : Set (ℝ × ℝ)}
    (hS : ∀ w ∈ S, (w.1, w.2 + 1) ∈ S ∧ (w.1, w.2 - 1) ∈ S) {f h : ℝ →₂[volume] ℂ}
    (hfh : ∀ i, ∀ w ∈ S, ‖stft (threeRealWindows i) f w‖ = ‖stft (threeRealWindows i) h w‖)
    {w : ℝ × ℝ} (hw : w ∈ S) :
    stft hermite₁ f (w.1, w.2 + 1) * stft hermite₁ h (w.1, w.2 - 1) -
      stft hermite₁ h (w.1, w.2 + 1) * stft hermite₁ f (w.1, w.2 - 1) = 0 := by
  have h₀ (v : ℝ × ℝ) (hv : v ∈ S) : ‖stft hermite₁ f v‖ = ‖stft hermite₁ h v‖ := by
    simpa [(stft_threeRealWindows f v).1, (stft_threeRealWindows h v).1] using hfh 0 v hv
  have h₁ := hfh 1 w hw
  have h₂ := hfh 2 w hw
  rw [(stft_threeRealWindows f w).2.1, (stft_threeRealWindows h w).2.1, stft_cosHermite₁,
    stft_cosHermite₁] at h₁
  rw [(stft_threeRealWindows f w).2.2, (stft_threeRealWindows h w).2.2, stft_cosHermite₁,
    stft_cosHermite₁] at h₂
  have hI : Complex.exp ((π / 4 : ℝ) * Complex.I) =
      Complex.exp (-(π / 4 : ℝ) * Complex.I) * Complex.I := by
    have hsum : Complex.exp (-(π / 4 : ℝ) * Complex.I) * Complex.exp (π / 2 * Complex.I) =
        Complex.exp ((π / 4 : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [← hsum, Complex.exp_pi_div_two_mul_I]
  rw [hI] at h₂
  have key := mul_sub_mul_eq_zero (a := (𝐞 w.1 : ℂ) * stft hermite₁ f (w.1, w.2 + 1))
    (b := (𝐞 (-w.1) : ℂ) * stft hermite₁ f (w.1, w.2 - 1))
    (c := (𝐞 w.1 : ℂ) * stft hermite₁ h (w.1, w.2 + 1))
    (d := (𝐞 (-w.1) : ℂ) * stft hermite₁ h (w.1, w.2 - 1))
    (by simp [h₀ _ (hS w hw).1]) (by simp [h₀ _ (hS w hw).2]) (by simpa using h₁) (by
      simpa [← mul_assoc, ← mul_add, mul_comm Complex.I, mul_assoc] using h₂)
  have he : (𝐞 w.1 : ℂ) * 𝐞 (-w.1) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
      Circle.coe_one]
  linear_combination key - (stft hermite₁ f (w.1, w.2 + 1) * stft hermite₁ h (w.1, w.2 - 1) -
    stft hermite₁ h (w.1, w.2 + 1) * stft hermite₁ f (w.1, w.2 - 1)) * he

private lemma fockDeriv_bargmann_timeFrequencyShiftₗᵢ (p : ℝ →₂[volume] ℂ) (η : ℝ) (z : ℂ) :
    fockDeriv π (bargmann (timeFrequencyShiftₗᵢ ((0 : ℝ), η) p)) z =
      Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im) *
        stft hermite₁ p (z.re, -z.im - η) := by
  rw [fockDeriv_bargmann_eq_stft_hermite₁, stft_timeFrequencyShiftₗᵢ_zero]

/-- If `fockDeriv π F₂ · fockDeriv π G₁ - fockDeriv π G₂ · fockDeriv π F₁` vanishes identically,
then its coefficients `F₂ G₁ - G₂ F₁`, its derivative and `F₂' G₁' - G₂' F₁'` vanish, which forces
the product of the Wronskians of `(F₁, F₂)` and `(G₁, F₁)` to vanish. -/
private lemma wronskian_mul_wronskian_eq_zero {F₁ F₂ G₁ G₂ : ℂ → ℂ} (hF₁ : Differentiable ℂ F₁)
    (hF₂ : Differentiable ℂ F₂) (hG₁ : Differentiable ℂ G₁) (hG₂ : Differentiable ℂ G₂)
    (hE : ∀ z, fockDeriv π F₂ z * fockDeriv π G₁ z - fockDeriv π G₂ z * fockDeriv π F₁ z = 0)
    (z : ℂ) :
    (F₁ z * deriv F₂ z - deriv F₁ z * F₂ z) * (deriv F₁ z * G₁ z - F₁ z * deriv G₁ z) = 0 := by
  have hd {F : ℂ → ℂ} (hF : Differentiable ℂ F) : Differentiable ℂ (deriv F) :=
    fun z ↦ (hF.analyticAt z).deriv.differentiableAt
  have hF₁' := hd hF₁
  have hF₂' := hd hF₂
  have hG₁' := hd hG₁
  have hG₂' := hd hG₂
  set c : Fin 3 → ℂ → ℂ := ![fun z ↦ deriv F₂ z * deriv G₁ z - deriv G₂ z * deriv F₁ z,
    fun z ↦ -π * (deriv F₂ z * G₁ z + F₂ z * deriv G₁ z - deriv G₂ z * F₁ z - G₂ z * deriv F₁ z),
    fun z ↦ π ^ 2 * (F₂ z * G₁ z - G₂ z * F₁ z)] with hc_def
  have hc : c = 0 := by
    refine eq_of_sum_conj_pow_mul_eq (fun k ↦ ?_) (fun _ ↦ differentiable_const 0) fun z ↦ ?_
    · fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, c] <;> fun_prop
    · have := hE z
      simp only [fockDeriv] at this
      simp only [neg_mul, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_three,
        Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Matrix.cons_val_zero, one_mul,
        Nat.one_mod, pow_one, Matrix.cons_val_one, mul_neg, Nat.mod_succ, Matrix.cons_val,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, c]
      linear_combination this
  have h₀ := congrFun (congrFun hc 0) z
  have h₁ := congrFun (congrFun hc 1) z
  have h₂ := congrFun (congrFun hc 2) z
  simp only [neg_mul, Fin.isValue, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Pi.zero_apply, Matrix.cons_val_one, neg_eq_zero, mul_eq_zero,
    Complex.ofReal_eq_zero, Real.pi_ne_zero, false_or, Matrix.cons_val, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, c] at h₀ h₁ h₂
  linear_combination (F₁ z * deriv F₁ z) * h₁ - F₁ z ^ 2 * h₀ - deriv F₁ z ^ 2 * h₂

private lemma bargmann_coe_smul (c : ℂ) (f : ℝ →₂[volume] ℂ) :
    bargmann ⇑(c • f) = c • bargmann f := by
  funext z
  rw [bargmann_eq_stft_hermite₀ (c • f), stft_congr_ae (Filter.EventuallyEq.refl _ _)
    (Lp.coeFn_smul c f), stft_smul_right, Pi.smul_apply, bargmann_eq_stft_hermite₀ f, smul_eq_mul]
  ring

/-- The window `h₁` detects every nonzero signal on `S`. -/
private lemma eq_zero_of_stft_hermite₁_eq_zero {S : Set (ℝ × ℝ)}
    (hΓ : is_uniqueness_set (polyanalyticFockSpace 3 (2 * π) : Set (ℂ → ℂ))
      {z : ℂ | (z.re, -z.im) ∈ S}) {p : ℝ →₂[volume] ℂ}
    (hp : ∀ w ∈ S, stft hermite₁ p w = 0) : p = 0 := by
  have hmem : fockDeriv π (bargmann p) ∈ polyanalyticFockSpace 3 (2 * π) :=
    polyanalyticFockSpace_mono (by norm_num) Real.pi_pos (by linarith [Real.pi_pos])
      (fockDeriv_bargmann_mem p)
  have hzero := hΓ _ hmem fun z hz ↦ by
    rw [Pi.zero_apply, fockDeriv_bargmann_eq_stft_hermite₁, hp _ hz, mul_zero]
  have hc := eq_of_sum_conj_pow_mul_eq (a := ![deriv (bargmann p), fun z ↦ -π * bargmann p z])
    (b := 0) (fun k ↦ by
      fin_cases k
      · exact differentiable_deriv_bargmann p
      · exact Differentiable.const_mul (differentiable_bargmann p) _)
    (fun _ ↦ differentiable_const 0) fun z ↦ by
      have := congrFun hzero z
      simp only [fockDeriv, Pi.zero_apply] at this
      simp only [Fin.sum_univ_two, Pi.zero_apply, mul_zero, add_zero]
      simp
      linear_combination this
  have hB : bargmann p = bargmann ⇑((0 : ℂ) • p) := by
    rw [bargmann_coe_smul, zero_smul]
    funext z
    have := congrFun (congrFun hc 1) z
    simp only [Matrix.cons_val_one, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [bargmann_injective hB, zero_smul]

private lemma stft_coe_zero (g : ℝ → ℂ) (w : ℝ × ℝ) :
    stft g ⇑(0 : ℝ →₂[volume] ℂ) w = 0 := by
  rw [stft_congr_ae (Filter.EventuallyEq.refl _ g) (Lp.coeFn_zero ℂ 2 volume)]
  simp [stft]

/-- On a set `S` as in the main theorem, equal spectrograms with the three windows make the function
`fockDeriv π (B M₋₁ f) · fockDeriv π (B M₁ h) - fockDeriv π (B M₋₁ h) · fockDeriv π (B M₁ f)` in
`𝒫³_{2π}` vanish on the set of uniqueness, hence identically. -/
private lemma fockDeriv_det_eq_zero {S : Set (ℝ × ℝ)}
    (hS : ∀ w ∈ S, (w.1, w.2 + 1) ∈ S ∧ (w.1, w.2 - 1) ∈ S)
    (hΓ : is_uniqueness_set (polyanalyticFockSpace 3 (2 * π) : Set (ℂ → ℂ))
      {z : ℂ | (z.re, -z.im) ∈ S}) {f h : ℝ →₂[volume] ℂ}
    (hfh : ∀ i, ∀ w ∈ S, ‖stft (threeRealWindows i) f w‖ = ‖stft (threeRealWindows i) h w‖) :
    fockDeriv π (bargmann (timeFrequencyShiftₗᵢ ((0 : ℝ), -1) f)) *
        fockDeriv π (bargmann (timeFrequencyShiftₗᵢ ((0 : ℝ), 1) h)) -
      fockDeriv π (bargmann (timeFrequencyShiftₗᵢ ((0 : ℝ), -1) h)) *
        fockDeriv π (bargmann (timeFrequencyShiftₗᵢ ((0 : ℝ), 1) f)) = 0 :=
  hΓ _ (Submodule.sub_mem _ (fockDeriv_bargmann_mul_mem _ _) (fockDeriv_bargmann_mul_mem _ _))
    fun z hz ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply,
        fockDeriv_bargmann_timeFrequencyShiftₗᵢ, sub_neg_eq_add]
      linear_combination (Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) -
        π * Complex.I * z.re * z.im)) ^ 2 * stft_mul_stft_sub_eq_zero hS hfh hz

/-- On a set `S` as in the main theorem, equal spectrograms with the three windows force `h` to be
a multiple of a nonzero `f`. -/
private lemma exists_eq_smul_of_norm_stft_eq {S : Set (ℝ × ℝ)}
    (hS : ∀ w ∈ S, (w.1, w.2 + 1) ∈ S ∧ (w.1, w.2 - 1) ∈ S)
    (hΓ : is_uniqueness_set (polyanalyticFockSpace 3 (2 * π) : Set (ℂ → ℂ))
      {z : ℂ | (z.re, -z.im) ∈ S}) {f h : ℝ →₂[volume] ℂ}
    (hfh : ∀ i, ∀ w ∈ S, ‖stft (threeRealWindows i) f w‖ = ‖stft (threeRealWindows i) h w‖)
    (hf₀ : f ≠ 0) : ∃ c : ℂ, h = c • f := by
  set M : ℝ → (ℝ →₂[volume] ℂ) →ₗᵢ[ℂ] (ℝ →₂[volume] ℂ) := fun η ↦
    timeFrequencyShiftₗᵢ ((0 : ℝ), η)
  have hB (p : ℝ →₂[volume] ℂ) := differentiable_bargmann p
  have hd (p : ℝ →₂[volume] ℂ) := differentiable_deriv_bargmann p
  have hW := wronskian_mul_wronskian_eq_zero (hB (M 1 f)) (hB (M (-1) f)) (hB (M 1 h))
    (hB (M (-1) h)) fun z ↦ by simpa using congrFun (fockDeriv_det_eq_zero hS hΓ hfh) z
  have hF₁₀ : bargmann (M 1 f) ≠ 0 := fun h0 ↦ hf₀ ((M 1).injective (by
    rw [map_zero]
    exact (bargmann_injective (show bargmann (M 1 f) = bargmann ⇑((0 : ℂ) • M 1 f) by
      rw [bargmann_coe_smul, zero_smul, h0])).trans (zero_smul ℂ _)))
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ)
    (fun z _ ↦ (((hB _).mul (hd _)).sub ((hd _).mul (hB _))).analyticAt z)
    (fun z _ ↦ (((hd _).mul (hB _)).sub ((hB _).mul (hd _))).analyticAt z)
    (fun z _ ↦ hW z) isPreconnected_univ with hD | hW'
  · -- `M₋₁ f` would be a multiple of `M₁ f`, which forces `f = 0`.
    obtain ⟨c, hc⟩ := exists_eq_mul_of_wronskian_eq_zero (hB (M 1 f)) (hB (M (-1) f)) hF₁₀
      fun z ↦ hD z (Set.mem_univ z)
    exact absurd (eq_zero_of_modulation_eq_smul (bargmann_injective
      (show bargmann (M (-1) f) = bargmann ⇑(c • M 1 f) by
        rw [bargmann_coe_smul]
        exact funext hc))) hf₀
  -- Otherwise `M₁ h` is a multiple of `M₁ f`.
  obtain ⟨c, hc⟩ := exists_eq_mul_of_wronskian_eq_zero (hB (M 1 f)) (hB (M 1 h)) hF₁₀ fun z ↦ by
    have hz := hW' z (Set.mem_univ z)
    simp only [Pi.sub_apply, Pi.mul_apply] at hz
    linear_combination -hz
  refine ⟨c, (M 1).injective ?_⟩
  rw [map_smul]
  exact bargmann_injective (show bargmann (M 1 h) = bargmann ⇑(c • M 1 f) by
    rw [bargmann_coe_smul]
    exact funext hc)

private lemma norm_eq_one_of_eq_smul {S : Set (ℝ × ℝ)}
    (hΓ : is_uniqueness_set (polyanalyticFockSpace 3 (2 * π) : Set (ℂ → ℂ))
      {z : ℂ | (z.re, -z.im) ∈ S}) {f h : ℝ →₂[volume] ℂ}
    (hψ : ∀ w ∈ S, ‖stft hermite₁ f w‖ = ‖stft hermite₁ h w‖) (hf₀ : f ≠ 0) {c : ℂ}
    (hhc : h = c • f) : ‖c‖ = 1 := by
  by_contra hne
  refine hf₀ (eq_zero_of_stft_hermite₁_eq_zero hΓ fun w hw ↦ ?_)
  have hw' := hψ w hw
  rw [hhc, stft_congr_ae (Filter.EventuallyEq.refl _ _) (Lp.coeFn_smul c f), stft_smul_right,
    norm_mul] at hw'
  have hmul : (1 - ‖c‖) * ‖stft hermite₁ f w‖ = 0 := by linarith
  exact norm_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))

/-- The three real-valued windows do phase retrieval on every sampling set `S ⊆ ℝ²` that is
invariant under the frequency shifts `(0, ±1)` and whose points `x - i ω` form a set of uniqueness
for `𝒫³_{2π}`. -/
theorem does_phase_retrieval_multiGaborSystem_threeRealWindows_of_is_uniqueness_set
    {S : Set (ℝ × ℝ)} (hS : ∀ w ∈ S, (w.1, w.2 + 1) ∈ S ∧ (w.1, w.2 - 1) ∈ S)
    (hΓ : is_uniqueness_set (polyanalyticFockSpace 3 (2 * π) : Set (ℂ → ℂ))
      {z : ℂ | (z.re, -z.im) ∈ S}) :
    does_phase_retrieval (𝕜 := ℂ) (multiGaborSystem threeRealWindows S) := by
  rw [does_phase_retrieval_multiGaborSystem_iff_norm_stft]
  intro f h hfh
  have hψ (w : ℝ × ℝ) (hw : w ∈ S) : ‖stft hermite₁ f w‖ = ‖stft hermite₁ h w‖ := by
    simpa [(stft_threeRealWindows f w).1, (stft_threeRealWindows h w).1] using hfh 0 w hw
  by_cases hf₀ : f = 0
  · -- The window `h₁` detects that `h` vanishes as well.
    have hh₀ : h = 0 := eq_zero_of_stft_hermite₁_eq_zero hΓ fun w hw ↦ by
      have hw' := (hψ w hw).symm
      rwa [hf₀, stft_coe_zero, norm_zero, norm_eq_zero] at hw'
    exact ⟨1, norm_one, by rw [hf₀, hh₀, one_smul]⟩
  obtain ⟨c, hhc⟩ := exists_eq_smul_of_norm_stft_eq hS hΓ hfh hf₀
  have hc₁ := norm_eq_one_of_eq_smul hΓ hψ hf₀ hhc
  refine ⟨c⁻¹, by rw [norm_inv, hc₁, inv_one], ?_⟩
  rw [hhc, smul_smul, inv_mul_cancel₀ (by rintro rfl; simp at hc₁), one_smul]

/-- If every lattice of covolume less than `1 / 6` is a set of uniqueness for `𝒫³_{2π}`, then
the three real-valued windows do phase retrieval on every lattice of covolume less than `1 / 6`
containing `(0, 1)`. -/
theorem does_phase_retrieval_multiGaborSystem_threeRealWindows_zlattice
    (hunique : ∀ (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ],
      ZLattice.covolume Γ < 1 / 6 →
        is_uniqueness_set (polyanalyticFockSpace 3 (2 * π) : Set (ℂ → ℂ)) Γ)
    (Λ : Submodule ℤ (ℝ × ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ((0 : ℝ), (1 : ℝ)) ∈ Λ) (hcovol : ZLattice.covolume Λ < 1 / 6) :
    does_phase_retrieval (𝕜 := ℂ) (multiGaborSystem threeRealWindows Λ) := by
  -- The lattice of points `x - i ω` with `(x, ω) ∈ Λ`.
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))
  set Γ := ZLattice.comap ℝ Λ e.toLinearMap
  have he : MeasurePreserving e :=
    ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).comp
      Complex.volume_preserving_equiv_real_prod
  have hset : (Γ : Set ℂ) = {z : ℂ | (z.re, -z.im) ∈ Λ} := by
    rw [ZLattice.coe_comap]
    rfl
  refine does_phase_retrieval_multiGaborSystem_threeRealWindows_of_is_uniqueness_set
    (fun w hw ↦ ⟨?_, ?_⟩) (hset ▸ hunique Γ (by rwa [ZLattice.covolume_comap Λ volume volume he]))
  · have hmem := Λ.add_mem hw hΛ
    rwa [show w + ((0 : ℝ), (1 : ℝ)) = (w.1, w.2 + 1) by ext <;> simp] at hmem
  · have hmem := Λ.sub_mem hw hΛ
    rwa [show w - ((0 : ℝ), (1 : ℝ)) = (w.1, w.2 - 1) by ext <;> simp] at hmem

end PhaseRetrieval
