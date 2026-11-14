/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.Core.Stability
import PhaseRetrieval.Retrieval.InnerProductMeasurements.MagnitudeAnalysis

/-!
# Stability of phase retrieval

Lipschitz bounds relating magnitude measurements to phase distance, and the `σ`-strong
complement property. An upper frame bound yields an upper Lipschitz bound.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-- A family has a positive lower Lipschitz bound if phase distance is bounded by a fixed
positive multiple of the distance between magnitude-analysis vectors. -/
def has_lower_lipschitz_bound_for_magnitude_measurements (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) : Prop :=
  ∃ C : ℝ, has_lipschitz_stable_phase_retrieval (𝕜 := 𝕜)
    (magnitudeAnalysisOperator Φ hΦ) C

/-- A lower Lipschitz bound is a uniform recovery estimate with some positive constant. -/
theorem has_lower_lipschitz_bound_for_magnitude_measurements_iff (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) :
    has_lower_lipschitz_bound_for_magnitude_measurements Φ hΦ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f g : H,
        min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * magnitudeMeasurementDistance Φ hΦ f g := by
  simp only [has_lower_lipschitz_bound_for_magnitude_measurements,
    has_lipschitz_stable_phase_retrieval, magnitudeMeasurementDistance]

/-- Hölder-stable magnitude measurements on a signal class, with fixed constant and exponent. -/
def has_holder_stable_magnitude_measurements_on (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (C γ : ℝ) (s : Set H) : Prop :=
  has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) (magnitudeAnalysisOperator Φ hΦ) C γ s

/-- Hölder-stable magnitude measurements are a recovery estimate on the specified signal class. -/
theorem has_holder_stable_magnitude_measurements_on_iff (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (C γ : ℝ) (s : Set H) :
    has_holder_stable_magnitude_measurements_on Φ hΦ C γ s ↔
      0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f ∈ s, ∀ g ∈ s,
        min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
          C * magnitudeMeasurementDistance Φ hΦ f g ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ) := by
  rfl

/-- A family has a positive upper Lipschitz bound if the distance between magnitude-analysis
vectors is bounded by a fixed positive multiple of phase distance. -/
def has_upper_lipschitz_bound_for_magnitude_measurements (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f g : H,
    magnitudeMeasurementDistance Φ hΦ f g ≤
      C * min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖

/-- A family has bi-Lipschitz-stable magnitude measurements if its magnitude analysis
operator has both positive lower and upper Lipschitz bounds. -/
def has_bi_lipschitz_stability_for_magnitude_measurements (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) : Prop :=
  has_lower_lipschitz_bound_for_magnitude_measurements Φ hΦ ∧
    has_upper_lipschitz_bound_for_magnitude_measurements Φ hΦ

private lemma norm_analysisOperator_le_sqrt_mul_norm
    (Φ : I → H) {B : ℝ} (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) (f : H) :
    ‖analysisOperator Φ hΦ.summable f‖ ≤ Real.sqrt B * ‖f‖ := by
  have hB : 0 ≤ B := hΦ.pos.le
  have hnorm_sq : ‖analysisOperator Φ hΦ.summable f‖ ^ 2 =
      ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 := by
    simpa [analysisOperator] using
      lp.norm_rpow_eq_tsum (by norm_num) (analysisOperator Φ hΦ.summable f)
  have hsq : ‖analysisOperator Φ hΦ.summable f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
    rw [hnorm_sq]
    exact hΦ.le f
  have htarget_sq : (Real.sqrt B * ‖f‖) ^ 2 = B * ‖f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hB]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg f))).mp
  rwa [htarget_sq]

/-- The magnitude analysis operator of a frame has upper Lipschitz bound given by the
square root of its upper frame bound. -/
lemma magnitudeAnalysisOperator_upper_lipschitz_bound
    (Φ : I → H) {B : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) (f g : H) :
    magnitudeMeasurementDistance Φ hΦ.summable f g ≤
      Real.sqrt B * min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ := by
  have hsqrt : 0 < Real.sqrt B := Real.sqrt_pos.2 hΦ.pos
  rw [← div_le_iff₀' hsqrt]
  unfold phaseDistance
  apply le_csInf
  · exact ⟨‖f - g‖, 1, norm_one, by simp⟩
  · rintro d ⟨α, hα, rfl⟩
    apply (div_le_iff₀' hsqrt).2
    calc
      ‖magnitudeAnalysisOperator Φ hΦ.summable f -
          magnitudeAnalysisOperator Φ hΦ.summable g‖ ≤
          ‖analysisOperator Φ hΦ.summable (f - α • g)‖ := by
            apply lp.norm_mono (by norm_num)
            intro n
            change ‖‖⟪f, Φ n⟫_𝕜‖ - ‖⟪g, Φ n⟫_𝕜‖‖ ≤
              ‖⟪f - α • g, Φ n⟫_𝕜‖
            simpa [Real.norm_eq_abs, inner_sub_left, inner_smul_left, norm_mul, hα] using
              (abs_norm_sub_norm_le ⟪f, Φ n⟫_𝕜 ⟪α • g, Φ n⟫_𝕜)
      _ ≤ Real.sqrt B * ‖f - α • g‖ :=
        norm_analysisOperator_le_sqrt_mul_norm Φ hΦ (f - α • g)

/-- A frame has an upper Lipschitz bound for its magnitude measurements. -/
theorem has_upper_lipschitz_bound_for_magnitude_measurements_of_is_upper_frame_bound
    (Φ : I → H) {B : ℝ} (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) :
    has_upper_lipschitz_bound_for_magnitude_measurements
      Φ hΦ.summable := by
  refine ⟨Real.sqrt B, Real.sqrt_pos.2 (hΦ.pos), ?_⟩
  exact magnitudeAnalysisOperator_upper_lipschitz_bound Φ hΦ

/-- A family has the `σ`-strong complement property if, for every subset of indices, the
restriction to that subset or its complement is a frame with lower frame bound at least `σ`. -/
def has_sigma_strong_complement_property (σ : ℝ) (Φ : I → H) : Prop :=
  ∀ (S : Set I),
    (is_frame (𝕜 := 𝕜) (fun n : S ↦ Φ n) ∧
      is_lower_frame_bound (𝕜 := 𝕜) σ (fun n : S ↦ Φ n)) ∨
    (is_frame (𝕜 := 𝕜) (fun n : (Sᶜ : Set I) ↦ Φ n) ∧
      is_lower_frame_bound (𝕜 := 𝕜) σ (fun n : (Sᶜ : Set I) ↦ Φ n))

end PhaseRetrieval.InnerProductMeasurements
