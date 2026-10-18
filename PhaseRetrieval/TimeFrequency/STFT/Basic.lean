/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.TimeFrequency.Operators

/-!
# The short-time Fourier transform

The short-time Fourier transform of `f` with window `g` is
`V_g f (x, ω) = ∫ f t * conj (g (t - x)) * 𝐞 (-⟪t, ω⟫) dt`; for fixed `x` this is the Fourier
transform of `f * conj (T_x g)` evaluated at `ω`. It is defined for arbitrary functions, taking
junk values where the integral does not exist, so that it applies uniformly to `L²`, `Lᵖ` and
Schwartz signals. We prove its basic properties: sesquilinearity, invariance under almost everywhere
equality, pointwise bounds and covariance under time-frequency shifts.
-/

open MeasureTheory
open scoped InnerProductSpace FourierTransform ComplexConjugate

namespace PhaseRetrieval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- The short-time Fourier transform of `f` with window `g` at the point `z = (x, ω)`. -/
noncomputable def stft (g f : V → ℂ) (z : V × V) : ℂ :=
  ∫ t, 𝐞 (-⟪t, z.2⟫_ℝ) • (f t * conj (g (t - z.1)))

/-- For fixed time, the short-time Fourier transform is the Fourier transform of
`f * conj (T_x g)`. -/
theorem stft_eq_fourier (g f : V → ℂ) (z : V × V) :
    stft g f z = 𝓕 (fun t ↦ f t * conj (g (t - z.1))) z.2 :=
  (Real.fourier_eq _ _).symm

private lemma conj_fourierChar (a : ℝ) : conj (𝐞 a : ℂ) = 𝐞 (-a) := by
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

/-- The short-time Fourier transform pairs `f` with the time-frequency shifted window. -/
theorem stft_eq_integral_mul_conj_timeFrequencyShift (g f : V → ℂ) (z : V × V) :
    stft g f z = ∫ t, f t * conj (timeFrequencyShift z g t) :=
  integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ by
    simp only [timeFrequencyShift_apply, Circle.smul_def, smul_eq_mul, map_mul, conj_fourierChar]
    ring

/-- The short-time Fourier transform only depends on the almost everywhere classes of the
window and the signal. -/
theorem stft_congr_ae {g₁ g₂ f₁ f₂ : V → ℂ} (hg : g₁ =ᵐ[volume] g₂)
    (hf : f₁ =ᵐ[volume] f₂) (z : V × V) :
    stft g₁ f₁ z = stft g₂ f₂ z := by
  have hg' : (fun t ↦ g₁ (t - z.1)) =ᵐ[volume] fun t ↦ g₂ (t - z.1) :=
    (measurePreserving_sub_right volume z.1).quasiMeasurePreserving.ae_eq_comp hg
  refine integral_congr_ae ?_
  filter_upwards [hf, hg'] with t h₁ h₂
  rw [h₁, h₂]

/-! ### Integrability -/

/-- The product of an `L²` signal with a translated `L²` window is integrable. -/
theorem integrable_mul_conj_timeShift {g f : V → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (x : V) :
    Integrable (fun t ↦ f t * conj (g (t - x))) :=
  hf.integrable_mul (memLp_timeShift_iff.mpr hg).star

/-! ### Sesquilinearity -/

private lemma integrable_stft_integrand {g f : V → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (z : V × V) :
    Integrable (fun t ↦ 𝐞 (-⟪t, z.2⟫_ℝ) • (f t * conj (g (t - z.1)))) := by
  have hF := integrable_mul_conj_timeShift hg hf z.1
  have hc : Continuous fun t : V ↦ 𝐞 (-⟪t, z.2⟫_ℝ) :=
    Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
  exact hF.mono (hc.aestronglyMeasurable.smul hF.1) (Filter.Eventually.of_forall fun t ↦ by simp)

/-- The short-time Fourier transform is additive in the signal. -/
theorem stft_add_right {g f₁ f₂ : V → ℂ} (hg : MemLp g 2) (hf₁ : MemLp f₁ 2)
    (hf₂ : MemLp f₂ 2) (z : V × V) :
    stft g (f₁ + f₂) z = stft g f₁ z + stft g f₂ z := by
  rw [stft, stft, stft, ← integral_add (integrable_stft_integrand hg hf₁ z)
    (integrable_stft_integrand hg hf₂ z)]
  simp only [Pi.add_apply, add_mul, smul_add]

/-- The short-time Fourier transform is additive in the window. -/
theorem stft_add_left {g₁ g₂ f : V → ℂ} (hg₁ : MemLp g₁ 2) (hg₂ : MemLp g₂ 2)
    (hf : MemLp f 2) (z : V × V) :
    stft (g₁ + g₂) f z = stft g₁ f z + stft g₂ f z := by
  rw [stft, stft, stft, ← integral_add (integrable_stft_integrand hg₁ hf z)
    (integrable_stft_integrand hg₂ hf z)]
  simp only [Pi.add_apply, map_add, mul_add, smul_add]

/-- The short-time Fourier transform is homogeneous in the signal. -/
@[simp] theorem stft_smul_right (g f : V → ℂ) (c : ℂ) (z : V × V) :
    stft g (c • f) z = c * stft g f z := by
  rw [stft, stft, ← integral_const_mul]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ ?_
  simp only [Pi.smul_apply, Circle.smul_def, smul_eq_mul]
  ring

/-- The short-time Fourier transform is conjugate-homogeneous in the window. -/
@[simp] theorem stft_smul_left (g f : V → ℂ) (c : ℂ) (z : V × V) :
    stft (c • g) f z = conj c * stft g f z := by
  rw [stft, stft, ← integral_const_mul]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ ?_
  simp only [Pi.smul_apply, Circle.smul_def, smul_eq_mul, map_mul]
  ring

/-! ### Bounds and symmetry -/

/-- The short-time Fourier transform is bounded by the integral of `|f| * |T_x g|`. -/
theorem norm_stft_le_integral (g f : V → ℂ) (z : V × V) :
    ‖stft g f z‖ ≤ ∫ t, ‖f t‖ * ‖g (t - z.1)‖ :=
  (norm_integral_le_integral_norm _).trans_eq <|
    integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ by simp

/-- The short-time Fourier transform of `L²` functions is bounded by the product of the
`L²`-norms. -/
theorem norm_stft_le_eLpNorm_mul_eLpNorm {g f : V → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (z : V × V) :
    ‖stft g f z‖ ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have hg' : MemLp (timeShift z.1 g) 2 := memLp_timeShift_iff.mpr hg
  have key := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (f := f) (g := timeShift z.1 g)
    Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg')
  rw [← eLpNorm_timeShift z.1 g, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    hg'.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  simpa [one_div] using (norm_stft_le_integral g f z).trans key

/-- Exchanging window and signal conjugates the short-time Fourier transform and reflects the
time-frequency point, up to a phase factor. -/
theorem stft_swap (g f : V → ℂ) (z : V × V) :
    stft f g z = 𝐞 (-⟪z.1, z.2⟫_ℝ) • conj (stft g f (-z)) := by
  set K : V → ℂ := fun u ↦
    𝐞 (-⟪z.1, z.2⟫_ℝ) * conj (𝐞 (-⟪u, -z.2⟫_ℝ) * (f u * conj (g (u + z.1))))
  calc stft f g z = ∫ t, K (t - z.1) := integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ by
        have h : (𝐞 (-⟪t, z.2⟫_ℝ) : ℂ) =
            (𝐞 (-⟪z.1, z.2⟫_ℝ) : ℂ) * conj (𝐞 (-⟪t - z.1, -z.2⟫_ℝ) : ℂ) := by
          rw [conj_fourierChar, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_neg_right,
            inner_sub_left]
          ring_nf
        simp only [K, sub_add_cancel, Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_conj, h]
        ring
    _ = ∫ t, K t := integral_sub_right_eq_self K z.1
    _ = 𝐞 (-⟪z.1, z.2⟫_ℝ) • conj (stft g f (-z)) := by
        simp only [K, stft, Circle.smul_def, smul_eq_mul, integral_const_mul, integral_conj,
          Prod.fst_neg, Prod.snd_neg, sub_neg_eq_add]

/-! ### Covariance -/

/-- Translating the signal translates the short-time Fourier transform in time, up to a phase
factor. -/
theorem stft_timeShift (g f : V → ℂ) (y : V) (z : V × V) :
    stft g (timeShift y f) z = 𝐞 (-⟪y, z.2⟫_ℝ) • stft g f (z.1 - y, z.2) := by
  set K : V → ℂ := fun u ↦ 𝐞 (-⟪u + y, z.2⟫_ℝ) • (f u * conj (g (u + y - z.1)))
  calc stft g (timeShift y f) z = ∫ t, K (t - y) := by simp [stft, K]
    _ = ∫ t, K t := integral_sub_right_eq_self K y
    _ = 𝐞 (-⟪y, z.2⟫_ℝ) • stft g f (z.1 - y, z.2) := by
        simp only [K, stft, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ ?_
        dsimp only
        rw [inner_add_left, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, sub_sub_eq_add_sub]
        ring

/-- Modulating the signal translates the short-time Fourier transform in frequency. -/
theorem stft_modulation (g f : V → ℂ) (η : V) (z : V × V) :
    stft g (modulation η f) z = stft g f (z.1, z.2 - η) :=
  integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ by
    simp only [modulation_apply, smul_mul_assoc, smul_smul, ← AddChar.map_add_eq_mul]
    rw [inner_sub_right, neg_sub, sub_eq_neg_add ⟪t, η⟫_ℝ]

/-- Modulating the window translates the short-time Fourier transform in frequency, up to a phase
factor. -/
theorem stft_modulation_left (g f : V → ℂ) (η : V) (z : V × V) :
    stft (modulation η g) f z = 𝐞 ⟪z.1, η⟫_ℝ • stft g f (z.1, z.2 + η) := by
  rw [stft, stft, Circle.smul_def, ← integral_smul]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ ?_
  have h : (𝐞 (-⟪t, z.2⟫_ℝ) : ℂ) * 𝐞 (-⟪t - z.1, η⟫_ℝ) = 𝐞 ⟪z.1, η⟫_ℝ * 𝐞 (-⟪t, z.2 + η⟫_ℝ) := by
    rw [← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      inner_sub_left, inner_add_right]
    ring_nf
  simp only [modulation_apply, Circle.smul_def, smul_eq_mul, map_mul, conj_fourierChar]
  linear_combination (f t * conj (g (t - z.1))) * h

/-- Time-frequency shifting the signal translates the short-time Fourier transform in the
time-frequency plane, up to a phase factor. -/
theorem stft_timeFrequencyShift (g f : V → ℂ) (w z : V × V) :
    stft g (timeFrequencyShift w f) z = 𝐞 (-⟪w.1, z.2 - w.2⟫_ℝ) • stft g f (z - w) := by
  rw [timeFrequencyShift, stft_modulation, stft_timeShift]
  rfl

/-- Time-frequency shifts leave the modulus of the short-time Fourier transform covariant. -/
theorem norm_stft_timeFrequencyShift (g f : V → ℂ) (w z : V × V) :
    ‖stft g (timeFrequencyShift w f) z‖ = ‖stft g f (z - w)‖ := by
  rw [stft_timeFrequencyShift, Circle.norm_smul]

/-! ### Reflection and chirps -/

private lemma fourierChar_smul_stft_reflection_eq_integral (g : V → ℂ) (z : V × V) :
    𝐞 (⟪z.1, z.2⟫_ℝ / 2) • stft g (reflection g) z =
      ∫ u, 𝐞 (-⟪u, z.2⟫_ℝ) • (g (-u - (2⁻¹ : ℝ) • z.1) * conj (g (u - (2⁻¹ : ℝ) • z.1))) := by
  set a : V := (2⁻¹ : ℝ) • z.1
  have hx : z.1 = a + a := by rw [← add_smul]; norm_num
  rw [stft, Circle.smul_def, ← integral_smul, ← integral_add_right_eq_self
    (fun t ↦ (𝐞 (⟪z.1, z.2⟫_ℝ / 2) : ℂ) • 𝐞 (-⟪t, z.2⟫_ℝ) • (reflection g t * conj (g (t - z.1))))
    a]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun u ↦ ?_
  have hp : (𝐞 (⟪z.1, z.2⟫_ℝ / 2) : ℂ) * 𝐞 (-⟪u + a, z.2⟫_ℝ) = 𝐞 (-⟪u, z.2⟫_ℝ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, hx, inner_add_left, inner_add_left]
    ring_nf
  have hs : u + a - z.1 = u - a := by rw [hx]; abel
  simp only [reflection_apply, Circle.smul_def, smul_eq_mul, neg_add, ← sub_eq_add_neg, hs, ← hp]
  ring

/-- Multiplying the short-time Fourier transform of the reflected window, taken with respect to
the window itself, by `𝐞 (⟪x, ω⟫ / 2)` gives a real number. -/
theorem conj_fourierChar_smul_stft_reflection (g : V → ℂ) (z : V × V) :
    conj (𝐞 (⟪z.1, z.2⟫_ℝ / 2) • stft g (reflection g) z) =
      𝐞 (⟪z.1, z.2⟫_ℝ / 2) • stft g (reflection g) z := by
  rw [fourierChar_smul_stft_reflection_eq_integral, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun u ↦ ?_
  simp only [Circle.smul_def, smul_eq_mul, map_mul, conj_fourierChar, Complex.conj_conj, neg_neg,
    inner_neg_left]
  ring

/-- Multiplying window and signal by the same chirp shears the short-time Fourier transform in
frequency, up to a phase factor. -/
theorem stft_chirp (c : ℝ) (g f : V → ℂ) (z : V × V) :
    stft (chirp c g) (chirp c f) z =
      𝐞 (-(c * ‖z.1‖ ^ 2 / 2)) • stft g f (z.1, z.2 - c • z.1) := by
  simp only [stft, chirp_apply, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ ?_
  have h : (𝐞 (-⟪t, z.2⟫_ℝ) : ℂ) * 𝐞 (c * ‖t‖ ^ 2 / 2) * 𝐞 (-(c * ‖t - z.1‖ ^ 2 / 2)) =
      𝐞 (-(c * ‖z.1‖ ^ 2 / 2)) * 𝐞 (-⟪t, z.2 - c • z.1⟫_ℝ) := by
    simp only [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    rw [norm_sub_sq_real, inner_sub_right, real_inner_smul_right]
    ring
  simp only [map_mul, conj_fourierChar]
  linear_combination (f t * conj (g (t - z.1))) * h

end PhaseRetrieval
