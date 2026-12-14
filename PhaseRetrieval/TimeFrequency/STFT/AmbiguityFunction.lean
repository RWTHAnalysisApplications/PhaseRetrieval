/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.TimeFrequency.STFT.OrthogonalityRelations

/-!
# The ambiguity function

The cross-ambiguity function of `f` and `g` is
`A (f, g) (x, ω) = ∫ f (t + x / 2) * conj (g (t - x / 2)) * exp (-2πi ⟪t, ω⟫) dt`, and the
ambiguity function of `f` is `A f = A (f, f)`. Up to the phase factor `exp (πi ⟪x, ω⟫)`, the
cross-ambiguity function is the short-time Fourier transform of `f` with window `g`. The
ambiguity function relation expresses the Fourier transform of the spectrogram `|V_g f|²` through
the ambiguity functions of the signal and of the window:
`∫ |V_g f (y, η)|² * exp (-2πi (⟪y, ω⟫ - ⟪η, x⟫)) dy dη = A f (x, ω) * conj (A g (x, ω))`.
The ambiguity function determines a square-integrable function up to a global phase.
-/

open MeasureTheory
open scoped InnerProductSpace FourierTransform ComplexConjugate

namespace PhaseRetrieval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- The cross-ambiguity function
`A (f, g) (x, ω) = ∫ f (t + x / 2) * conj (g (t - x / 2)) * exp (-2πi ⟪t, ω⟫) dt` of `f` and `g`
at the point `z = (x, ω)`. -/
noncomputable def crossAmbiguityFunction (f g : V → ℂ) (z : V × V) : ℂ :=
  ∫ t, 𝐞 (-⟪t, z.2⟫_ℝ) • (f (t + (2⁻¹ : ℝ) • z.1) * conj (g (t - (2⁻¹ : ℝ) • z.1)))

/-- The ambiguity function `A f = A (f, f)` of `f`. -/
noncomputable abbrev ambiguityFunction (f : V → ℂ) : V × V → ℂ :=
  crossAmbiguityFunction f f

/-- The cross-ambiguity function is the short-time Fourier transform of `f` with window `g`, up
to a phase factor: `A (f, g) (x, ω) = exp (πi ⟪x, ω⟫) * V_g f (x, ω)`. -/
theorem crossAmbiguityFunction_eq_smul_stft (f g : V → ℂ) (z : V × V) :
    crossAmbiguityFunction f g z = 𝐞 (⟪z.1, z.2⟫_ℝ / 2) • 𝓥 g f z := by
  set K : V → ℂ := fun u ↦ 𝐞 (-⟪u, z.2⟫_ℝ) • (f u * conj (g (u - z.1)))
  calc crossAmbiguityFunction f g z
      = ∫ t, 𝐞 (⟪z.1, z.2⟫_ℝ / 2) • K (t + (2⁻¹ : ℝ) • z.1) := by
        refine integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ ?_
        have hph : 𝐞 (⟪z.1, z.2⟫_ℝ / 2) * 𝐞 (-⟪t + (2⁻¹ : ℝ) • z.1, z.2⟫_ℝ) =
            𝐞 (-⟪t, z.2⟫_ℝ) := by
          rw [← AddChar.map_add_eq_mul, inner_add_left, real_inner_smul_left]
          congr 1
          ring
        simp only [K]
        rw [smul_smul, hph, show t + (2⁻¹ : ℝ) • z.1 - z.1 = t - (2⁻¹ : ℝ) • z.1 by module]
    _ = 𝐞 (⟪z.1, z.2⟫_ℝ / 2) • 𝓥 g f z := by
        simp only [Circle.smul_def, smul_eq_mul]
        rw [integral_const_mul, integral_add_right_eq_self K]
        rfl

/-- Reflecting the point conjugates the cross-ambiguity function and exchanges its arguments:
`A (f, g) (-z) = conj (A (g, f) z)`. In particular `A f (-z) = conj (A f z)`. -/
theorem crossAmbiguityFunction_neg (f g : V → ℂ) (z : V × V) :
    crossAmbiguityFunction f g (-z) = conj (crossAmbiguityFunction g f z) := by
  rw [crossAmbiguityFunction, crossAmbiguityFunction, ← integral_conj]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ ?_
  simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_right, neg_neg, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_conj,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  ring

/-- At the origin, the cross-ambiguity function of square-integrable functions is their inner
product: `A (f, g) (0, 0) = ∫ f t * conj (g t) dt`. -/
theorem crossAmbiguityFunction_zero (f g : V →₂[volume] ℂ) :
    crossAmbiguityFunction f g 0 = ⟪g, f⟫_ℂ := by
  rw [crossAmbiguityFunction, L2.inner_def]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ ?_
  simp [RCLike.inner_apply]

/-- At the origin, the ambiguity function of a square-integrable function is its squared norm:
`A f (0, 0) = ‖f‖²`. -/
theorem ambiguityFunction_zero (f : V →₂[volume] ℂ) :
    ambiguityFunction f 0 = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
  rw [ambiguityFunction, crossAmbiguityFunction_zero, inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma stft_timeFrequencyShift_timeFrequencyShift (g f : V → ℂ) (w z : V × V) :
    𝓥 (timeFrequencyShift w g) (timeFrequencyShift w f) z =
      𝐞 (⟪z.1, w.2⟫_ℝ - ⟪w.1, z.2⟫_ℝ) • 𝓥 g f z := by
  set K : V → ℂ := fun u ↦ 𝐞 (-⟪u, z.2⟫_ℝ) • (f u * conj (g (u - z.1)))
  calc 𝓥 (timeFrequencyShift w g) (timeFrequencyShift w f) z
      = ∫ t, 𝐞 (⟪z.1, w.2⟫_ℝ - ⟪w.1, z.2⟫_ℝ) • K (t - w.1) := by
        refine integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ ?_
        have hph : ((𝐞 (-⟪t, z.2⟫_ℝ) : Circle) : ℂ) * 𝐞 ⟪t, w.2⟫_ℝ * 𝐞 (-⟪t - z.1, w.2⟫_ℝ) =
            𝐞 (⟪z.1, w.2⟫_ℝ - ⟪w.1, z.2⟫_ℝ) * 𝐞 (-⟪t - w.1, z.2⟫_ℝ) := by
          rw [← Circle.coe_mul, ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
            ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, inner_sub_left, inner_sub_left]
          congr 2
          ring
        simp only [K, timeFrequencyShift_apply, Circle.smul_def, smul_eq_mul, map_mul,
          ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, sub_right_comm t w.1 z.1]
        linear_combination (f (t - w.1) * conj (g (t - z.1 - w.1))) * hph
    _ = 𝐞 (⟪z.1, w.2⟫_ℝ - ⟪w.1, z.2⟫_ℝ) • 𝓥 g f z := by
        simp only [Circle.smul_def, smul_eq_mul]
        rw [integral_const_mul, integral_sub_right_eq_self K]
        rfl

private lemma stft_timeFrequencyShiftₗᵢ_timeFrequencyShiftₗᵢ (g f : V →₂[volume] ℂ)
    (w z : V × V) :
    𝓥 (timeFrequencyShiftₗᵢ w g) (timeFrequencyShiftₗᵢ w f) z =
      𝐞 (⟪z.1, w.2⟫_ℝ - ⟪w.1, z.2⟫_ℝ) • 𝓥 g f z := by
  rw [stft_congr_ae (coeFn_timeFrequencyShiftₗᵢ w g) (coeFn_timeFrequencyShiftₗᵢ w f),
    stft_timeFrequencyShift_timeFrequencyShift]

private lemma smul_mul_conj_smul (u : Circle) (a b : ℂ) : u • a * conj (u • b) = a * conj b := by
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
    ← Circle.coe_inv_eq_conj, mul_mul_mul_comm, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
    one_mul]

/-- The Fourier transform of a product of two short-time Fourier transforms at `(ω, -x)` is a
product of cross-ambiguity functions:
`∫ V_{g₁} f₁ (y, η) * conj (V_{g₂} f₂ (y, η)) * exp (-2πi (⟪y, ω⟫ - ⟪η, x⟫)) dy dη =
A (f₁, f₂) (x, ω) * conj (A (g₁, g₂) (x, ω))`. -/
theorem integral_fourierChar_smul_stft_mul_conj_stft (g₁ g₂ f₁ f₂ : V →₂[volume] ℂ) (x ω : V) :
    ∫ z : V × V, 𝐞 (-(⟪z.1, ω⟫_ℝ - ⟪z.2, x⟫_ℝ)) • (𝓥 g₁ f₁ z * conj (𝓥 g₂ f₂ z)) =
      crossAmbiguityFunction f₁ f₂ (x, ω) * conj (crossAmbiguityFunction g₁ g₂ (x, ω)) := by
  -- Apply the orthogonality relations to `f₁`, `g₁` and to `f₂`, `g₂` shifted by `(x, ω)`.
  have h := inner_stftCLM (timeFrequencyShiftₗᵢ (x, ω) g₂) g₁ (timeFrequencyShiftₗᵢ (x, ω) f₂) f₁
  rw [← stft_eq_inner, ← stft_eq_inner, L2.inner_def] at h
  rw [crossAmbiguityFunction_eq_smul_stft, crossAmbiguityFunction_eq_smul_stft,
    smul_mul_conj_smul, ← h]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_stftCLM (timeFrequencyShiftₗᵢ (x, ω) g₂) (timeFrequencyShiftₗᵢ (x, ω) f₂),
    coeFn_stftCLM g₁ f₁] with z h₂ h₁
  rw [h₁, h₂, stft_timeFrequencyShiftₗᵢ_timeFrequencyShiftₗᵢ, RCLike.inner_apply,
    Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, real_inner_comm z.2 x]
  ring

/-- The ambiguity function relation: the Fourier transform of the spectrogram `|V_g f|²` at
`(ω, -x)` is the product of the ambiguity function of the signal and the conjugate ambiguity
function of the window,
`∫ |V_g f (y, η)|² * exp (-2πi (⟪y, ω⟫ - ⟪η, x⟫)) dy dη = A f (x, ω) * conj (A g (x, ω))`. -/
theorem integral_fourierChar_smul_norm_stft_sq (g f : V →₂[volume] ℂ) (x ω : V) :
    ∫ z : V × V, 𝐞 (-(⟪z.1, ω⟫_ℝ - ⟪z.2, x⟫_ℝ)) • ((‖𝓥 g f z‖ ^ 2 : ℝ) : ℂ) =
      ambiguityFunction f (x, ω) * conj (ambiguityFunction g (x, ω)) := by
  refine Eq.trans ?_ (integral_fourierChar_smul_stft_mul_conj_stft g g f f x ω)
  refine integral_congr_ae <| Filter.Eventually.of_forall fun z ↦ ?_
  simp only [RCLike.mul_conj]
  norm_cast

private lemma exists_smul_of_norm_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hn : ‖x‖ = ‖y‖) (hi : ‖⟪x, y⟫_ℂ‖ = ‖x‖ * ‖y‖) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ x = α • y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, norm_one, by rw [one_smul, norm_eq_zero.mp (hn.symm.trans norm_zero)]⟩
  have hy : y ≠ 0 := fun h ↦ hx (norm_eq_zero.mp (by rw [hn, h, norm_zero]))
  obtain ⟨r, hr, rfl⟩ := (norm_inner_eq_norm_iff hx hy).mp hi
  have hr₁ : ‖r‖ = 1 := by
    rw [norm_smul] at hn
    exact (mul_eq_right₀ (norm_ne_zero_iff.mpr hx)).mp hn.symm
  exact ⟨r⁻¹, by rw [norm_inv, hr₁, inv_one], by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]⟩

private lemma norm_eq_and_norm_inner_eq_of_stftCLM_eq {f h : V →₂[volume] ℂ}
    (hV : 𝓥₂ f f = 𝓥₂ h h) : ‖f‖ = ‖h‖ ∧ ‖⟪f, h⟫_ℂ‖ = ‖f‖ * ‖h‖ := by
  have e₁ := congrArg norm (inner_stftCLM f f f f)
  have e₂ := congrArg norm (inner_stftCLM f h f h)
  have e₃ := congrArg norm (inner_stftCLM h h h h)
  rw [hV] at e₁ e₂
  simp only [norm_mul, RCLike.norm_conj, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm] at e₁ e₂ e₃
  have hn : ‖f‖ = ‖h‖ :=
    (pow_left_inj₀ (norm_nonneg f) (norm_nonneg h) (by norm_num : (4 : ℕ) ≠ 0)).mp (by linarith)
  refine ⟨hn, (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_⟩
  rw [hn]
  linarith

/-- The ambiguity function determines a square-integrable function up to a global phase:
`A f = A h` if and only if `f = α • h` for some scalar `α` with `‖α‖ = 1`. -/
theorem ambiguityFunction_eq_iff_exists_smul (f h : V →₂[volume] ℂ) :
    ambiguityFunction f = ambiguityFunction h ↔ ∃ α : ℂ, ‖α‖ = 1 ∧ f = α • h := by
  constructor
  · intro hA
    -- Equal ambiguity functions give `V_f f = V_h h`, hence equality in Cauchy-Schwarz.
    have hV : 𝓥₂ f f = 𝓥₂ h h := by
      refine Lp.ext ?_
      filter_upwards [coeFn_stftCLM f f, coeFn_stftCLM h h] with z h₁ h₂
      have hz := congrFun hA z
      rw [ambiguityFunction, ambiguityFunction, crossAmbiguityFunction_eq_smul_stft,
        crossAmbiguityFunction_eq_smul_stft] at hz
      rw [h₁, h₂, smul_left_cancel _ hz]
    obtain ⟨hn, hi⟩ := norm_eq_and_norm_inner_eq_of_stftCLM_eq hV
    exact exists_smul_of_norm_inner_eq hn hi
  · rintro ⟨α, hα, rfl⟩
    funext z
    rw [ambiguityFunction, ambiguityFunction, crossAmbiguityFunction_eq_smul_stft,
      crossAmbiguityFunction_eq_smul_stft, stft_eq_inner, stft_eq_inner, map_smul,
      inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul, hα]
    simp

end PhaseRetrieval
