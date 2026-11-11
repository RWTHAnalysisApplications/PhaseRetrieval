/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Time-frequency shifts

Translations `T_x f = f (· - x)`, modulations `M_ω f = 𝐞 ⟪·, ω⟫ • f` and time-frequency shifts
`π(x, ω) = M_ω T_x` of complex-valued functions on a finite-dimensional real inner product space.
We record their composition and commutation rules, their invariance of `Lᵖ`-norms and integrals,
and how they are intertwined by the Fourier transform `𝓕`.
-/

open MeasureTheory
open scoped InnerProductSpace FourierTransform

namespace PhaseRetrieval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Translation of a function by `x`. -/
def timeShift (x : V) (f : V → ℂ) : V → ℂ :=
  fun t ↦ f (t - x)

/-- Modulation of a function by the frequency `ω`. -/
noncomputable def modulation (ω : V) (f : V → ℂ) : V → ℂ :=
  fun t ↦ 𝐞 ⟪t, ω⟫_ℝ • f t

/-- The time-frequency shift `π(z) = M_ω T_x` by the point `z = (x, ω)`. -/
noncomputable def timeFrequencyShift (z : V × V) (f : V → ℂ) : V → ℂ :=
  modulation z.2 (timeShift z.1 f)

/-- Reflection of a function at the origin. -/
def reflection (f : V → ℂ) : V → ℂ :=
  fun t ↦ f (-t)

/-- Multiplication by the chirp `𝐞 (c ‖t‖² / 2) = exp (πi c ‖t‖²)`. -/
noncomputable def chirp (c : ℝ) (f : V → ℂ) : V → ℂ :=
  fun t ↦ 𝐞 (c * ‖t‖ ^ 2 / 2) • f t

/-! ### Algebraic rules -/

omit [InnerProductSpace ℝ V] in
/-- Helper theorem for unpacking time-shifts. -/
@[simp] theorem timeShift_apply (x : V) (f : V → ℂ) (t : V) :
    timeShift x f t = f (t - x) :=
  rfl

/-- Helper theorem for unpacking modulations. -/
@[simp] theorem modulation_apply (ω : V) (f : V → ℂ) (t : V) :
    modulation ω f t = 𝐞 ⟪t, ω⟫_ℝ • f t :=
  rfl

/-- Evaluation of a time-frequency shift. -/
@[simp] theorem timeFrequencyShift_apply (z : V × V) (f : V → ℂ) (t : V) :
    timeFrequencyShift z f t = 𝐞 ⟪t, z.2⟫_ℝ • f (t - z.1) :=
  rfl

omit [InnerProductSpace ℝ V] in
/-- Translation by zero is the identity. -/
@[simp] theorem timeShift_zero (f : V → ℂ) : timeShift 0 f = f :=
  funext fun t ↦ by simp

/-- Modulation by zero is the identity. -/
@[simp] theorem modulation_zero (f : V → ℂ) : modulation 0 f = f :=
  funext fun t ↦ by simp

/-- The time-frequency shift by zero is the identity. -/
@[simp] theorem timeFrequencyShift_zero (f : V → ℂ) : timeFrequencyShift 0 f = f :=
  funext fun t ↦ by simp

omit [InnerProductSpace ℝ V] in
/-- Translations compose additively. -/
theorem timeShift_timeShift (x y : V) (f : V → ℂ) :
    timeShift x (timeShift y f) = timeShift (x + y) f :=
  funext fun t ↦ by simp [sub_sub]

/-- Modulations compose additively. -/
theorem modulation_modulation (ω η : V) (f : V → ℂ) :
    modulation ω (modulation η f) = modulation (ω + η) f :=
  funext fun t ↦ by simp [inner_add_right, AddChar.map_add_eq_mul, mul_smul]

/-- Translations and modulations commute up to the phase factor `𝐞 (-⟪x, ω⟫)`. -/
theorem timeShift_modulation (x ω : V) (f : V → ℂ) :
    timeShift x (modulation ω f) = (𝐞 (-⟪x, ω⟫_ℝ) : ℂ) • modulation ω (timeShift x f) :=
  funext fun t ↦ by
    simp only [timeShift_apply, modulation_apply, Pi.smul_apply, Circle.smul_def, smul_eq_mul,
      inner_sub_left]
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, real_inner_comm]
    push_cast
    ring

/-- Time-frequency shifts compose additively up to a phase factor. -/
theorem timeFrequencyShift_timeFrequencyShift (z w : V × V) (f : V → ℂ) :
    timeFrequencyShift z (timeFrequencyShift w f) =
      (𝐞 (-⟪z.1, w.2⟫_ℝ) : ℂ) • timeFrequencyShift (z + w) f :=
  funext fun t ↦ by
    simp only [timeFrequencyShift, timeShift, modulation, Pi.smul_apply, Circle.smul_def,
      smul_eq_mul, Prod.fst_add, Prod.snd_add, inner_sub_left, inner_add_right, sub_sub]
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, real_inner_comm]
    push_cast
    ring

/-- Modulation does not change the pointwise modulus. -/
theorem norm_modulation_apply (ω : V) (f : V → ℂ) (t : V) :
    ‖modulation ω f t‖ = ‖f t‖ := by
  simp

/-- The pointwise modulus of a time-frequency shift is that of the translate. -/
theorem norm_timeFrequencyShift_apply (z : V × V) (f : V → ℂ) (t : V) :
    ‖timeFrequencyShift z f t‖ = ‖f (t - z.1)‖ := by
  simp

/-! ### Reflection and chirps -/

omit [InnerProductSpace ℝ V] in
/-- Helper theorem for unpacking reflections. -/
@[simp] theorem reflection_apply (f : V → ℂ) (t : V) :
    reflection f t = f (-t) :=
  rfl

omit [InnerProductSpace ℝ V] in
/-- Reflection is an involution. -/
@[simp] theorem reflection_reflection (f : V → ℂ) : reflection (reflection f) = f :=
  funext fun t ↦ by simp

omit [InnerProductSpace ℝ V] in
/-- Helper theorem for unpacking chirp multiplications. -/
@[simp] theorem chirp_apply (c : ℝ) (f : V → ℂ) (t : V) :
    chirp c f t = 𝐞 (c * ‖t‖ ^ 2 / 2) • f t :=
  rfl

omit [InnerProductSpace ℝ V] in
/-- Multiplication by the trivial chirp is the identity. -/
@[simp] theorem chirp_zero (f : V → ℂ) : chirp 0 f = f :=
  funext fun t ↦ by simp

omit [InnerProductSpace ℝ V] in
/-- Chirps compose additively. -/
theorem chirp_chirp (c d : ℝ) (f : V → ℂ) :
    chirp c (chirp d f) = chirp (c + d) f :=
  funext fun t ↦ by
    simp only [chirp_apply, smul_smul, ← AddChar.map_add_eq_mul]
    ring_nf

omit [InnerProductSpace ℝ V] in
/-- Multiplication by the chirp `c` undoes multiplication by the chirp `-c`. -/
@[simp] theorem chirp_chirp_neg (c : ℝ) (f : V → ℂ) : chirp c (chirp (-c) f) = f := by
  rw [chirp_chirp, add_neg_cancel, chirp_zero]

omit [InnerProductSpace ℝ V] in
/-- Multiplication by the chirp `-c` undoes multiplication by the chirp `c`. -/
@[simp] theorem chirp_neg_chirp (c : ℝ) (f : V → ℂ) : chirp (-c) (chirp c f) = f := by
  rw [chirp_chirp, neg_add_cancel, chirp_zero]

omit [InnerProductSpace ℝ V] in
/-- Chirp multiplication does not change the pointwise modulus. -/
theorem norm_chirp_apply (c : ℝ) (f : V → ℂ) (t : V) :
    ‖chirp c f t‖ = ‖f t‖ :=
  by simp

/-! ### Integrability and `Lᵖ`-norms -/

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Translation preserves `Lᵖ`-norms. -/
@[simp] theorem eLpNorm_timeShift (x : V) (f : V → ℂ) (p : ENNReal) :
    eLpNorm (timeShift x f) p volume = eLpNorm f p volume := by
  change eLpNorm (f ∘ fun t ↦ t - x) p volume = _
  rw [← (measurableEmbedding_subRight x).eLpNorm_map_measure, map_sub_right_eq_self]

/-- A translate lies in `Lᵖ` if and only if the function does. -/
@[simp] theorem memLp_timeShift_iff {x : V} {f : V → ℂ} {p : ENNReal} :
    MemLp (timeShift x f) p ↔ MemLp f p := by
  change MemLp (f ∘ fun t ↦ t - x) p volume ↔ _
  rw [← (measurableEmbedding_subRight x).memLp_map_measure_iff, map_sub_right_eq_self]

private lemma memLp_modulation (ω : V) {f : V → ℂ} {p : ENNReal} (hf : MemLp f p) :
    MemLp (modulation ω f) p :=
  have hc : Continuous fun t : V ↦ 𝐞 ⟪t, ω⟫_ℝ :=
    Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
  hf.of_le (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ (norm_modulation_apply ω f t).le)

/-- A modulated function lies in `Lᵖ` if and only if the function does. -/
@[simp] theorem memLp_modulation_iff {ω : V} {f : V → ℂ} {p : ENNReal} :
    MemLp (modulation ω f) p ↔ MemLp f p :=
  ⟨fun h ↦ by simpa [modulation_modulation] using memLp_modulation (-ω) h, memLp_modulation ω⟩

/-- Modulation preserves `Lᵖ`-norms. -/
@[simp] theorem eLpNorm_modulation (ω : V) (f : V → ℂ) (p : ENNReal) :
    eLpNorm (modulation ω f) p volume = eLpNorm f p volume := by
  by_cases hf : MemLp f p
  · exact eLpNorm_congr_norm_ae (memLp_modulation ω hf).aestronglyMeasurable
      hf.aestronglyMeasurable (Filter.Eventually.of_forall (norm_modulation_apply ω f))
  · have hmf : ¬ MemLp (modulation ω f) p := fun h ↦ hf (memLp_modulation_iff.mp h)
    exact (not_lt_top_iff.mp hmf).trans (not_lt_top_iff.mp hf).symm

/-- Time-frequency shifts preserve `Lᵖ`-norms. -/
@[simp] theorem eLpNorm_timeFrequencyShift (z : V × V) (f : V → ℂ) (p : ENNReal) :
    eLpNorm (timeFrequencyShift z f) p volume = eLpNorm f p volume := by
  rw [timeFrequencyShift, eLpNorm_modulation, eLpNorm_timeShift]

/-- A time-frequency shift lies in `Lᵖ` if and only if the function does. -/
@[simp] theorem memLp_timeFrequencyShift_iff {z : V × V} {f : V → ℂ} {p : ENNReal} :
    MemLp (timeFrequencyShift z f) p ↔ MemLp f p := by
  rw [timeFrequencyShift, memLp_modulation_iff, memLp_timeShift_iff]

/-- Reflection preserves `Lᵖ`-norms. -/
@[simp] theorem eLpNorm_reflection (f : V → ℂ) (p : ENNReal) :
    eLpNorm (reflection f) p volume = eLpNorm f p volume := by
  change eLpNorm (f ∘ MeasurableEquiv.neg V) p volume = _
  rw [← (MeasurableEquiv.neg V).measurableEmbedding.eLpNorm_map_measure]
  exact congrArg (fun μ ↦ eLpNorm f p μ) (Measure.map_neg_eq_self (volume : Measure V))

/-- A reflected function lies in `Lᵖ` if and only if the function does. -/
@[simp] theorem memLp_reflection_iff {f : V → ℂ} {p : ENNReal} :
    MemLp (reflection f) p ↔ MemLp f p := by
  change MemLp (f ∘ MeasurableEquiv.neg V) p volume ↔ _
  rw [← (MeasurableEquiv.neg V).measurableEmbedding.memLp_map_measure_iff]
  exact iff_of_eq (congrArg (fun μ ↦ MemLp f p μ) (Measure.map_neg_eq_self (volume : Measure V)))

private lemma memLp_chirp (c : ℝ) {f : V → ℂ} {p : ENNReal} (hf : MemLp f p) :
    MemLp (chirp c f) p :=
  have hc : Continuous fun t : V ↦ 𝐞 (c * ‖t‖ ^ 2 / 2) :=
    Real.continuous_fourierChar.comp ((continuous_const.mul (continuous_norm.pow 2)).div_const 2)
  hf.of_le (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ (norm_chirp_apply c f t).le)

/-- A chirp-multiplied function lies in `Lᵖ` if and only if the function does. -/
@[simp] theorem memLp_chirp_iff {c : ℝ} {f : V → ℂ} {p : ENNReal} :
    MemLp (chirp c f) p ↔ MemLp f p :=
  ⟨fun h ↦ by simpa using memLp_chirp (-c) h, memLp_chirp c⟩

/-- Chirp multiplication preserves `Lᵖ`-norms. -/
@[simp] theorem eLpNorm_chirp (c : ℝ) (f : V → ℂ) (p : ENNReal) :
    eLpNorm (chirp c f) p volume = eLpNorm f p volume := by
  by_cases hf : MemLp f p
  · exact eLpNorm_congr_norm_ae (memLp_chirp c hf).aestronglyMeasurable
      hf.aestronglyMeasurable (Filter.Eventually.of_forall (norm_chirp_apply c f))
  · have hmf : ¬ MemLp (chirp c f) p := fun h ↦ hf (memLp_chirp_iff.mp h)
    exact (not_lt_top_iff.mp hmf).trans (not_lt_top_iff.mp hf).symm

/-- The integral is invariant under translation. -/
@[simp] theorem integral_timeShift (x : V) (f : V → ℂ) :
    ∫ t, timeShift x f t = ∫ t, f t :=
  integral_sub_right_eq_self f x

/-! ### Fourier transform -/

/-- The Fourier transform turns translation into modulation. -/
theorem fourier_timeShift (x : V) (f : V → ℂ) :
    𝓕 (timeShift x f) = modulation (-x) (𝓕 f) :=
  funext fun w ↦ by
    simp only [Real.fourier_eq, modulation_apply, timeShift_apply]
    calc ∫ v, 𝐞 (-⟪v, w⟫_ℝ) • f (v - x)
        = ∫ v, 𝐞 (-⟪v - x + x, w⟫_ℝ) • f (v - x) := by simp
      _ = ∫ v, 𝐞 (-⟪v + x, w⟫_ℝ) • f v :=
        integral_sub_right_eq_self (fun v ↦ 𝐞 (-⟪v + x, w⟫_ℝ) • f v) x
      _ = 𝐞 ⟪w, -x⟫_ℝ • ∫ v, 𝐞 (-⟪v, w⟫_ℝ) • f v := by
        simp only [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae <| Filter.Eventually.of_forall fun v ↦ ?_
        dsimp only
        rw [inner_add_left, neg_add, AddChar.map_add_eq_mul, inner_neg_right, real_inner_comm x w]
        push_cast
        ring

/-- The Fourier transform turns modulation into translation. -/
theorem fourier_modulation (ω : V) (f : V → ℂ) :
    𝓕 (modulation ω f) = timeShift ω (𝓕 f) :=
  funext fun w ↦ by
    simp only [Real.fourier_eq, modulation_apply, timeShift_apply, smul_smul,
      ← AddChar.map_add_eq_mul]
    refine integral_congr_ae <| Filter.Eventually.of_forall fun v ↦ ?_
    dsimp only
    rw [inner_sub_right, neg_sub, sub_eq_neg_add]

/-- The Fourier transform maps `π(x, ω)` to `π(ω, -x)` up to a phase factor. -/
theorem fourier_timeFrequencyShift (z : V × V) (f : V → ℂ) :
    𝓕 (timeFrequencyShift z f) =
      (𝐞 ⟪z.1, z.2⟫_ℝ : ℂ) • timeFrequencyShift (z.2, -z.1) (𝓕 f) := by
  rw [timeFrequencyShift, fourier_modulation, fourier_timeShift, timeShift_modulation,
    inner_neg_right, neg_neg, real_inner_comm]
  rfl

end PhaseRetrieval
