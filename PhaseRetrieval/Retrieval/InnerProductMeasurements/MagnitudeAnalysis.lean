/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.FrameTheory.Basic
import PhaseRetrieval.Retrieval.InnerProductMeasurements.Basic

/-!
# Magnitude analysis of families of vectors

The magnitude analysis operator of a family with square summable coefficients takes values in
`ℓ²`. Its induced measurement distance is symmetric and satisfies the triangle inequality.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-- The magnitude analysis operator of a family with square summable coefficients, taking values in
`ℓ²`. -/
def magnitudeAnalysisOperator (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) : H → lp (fun _ : I ↦ ℝ) 2 :=
  fun f ↦ lp.toNorm (analysisOperator Φ hΦ f)

/-- A family with square summable coefficients does phase retrieval exactly when its magnitude
analysis operator determines signals up to phase. -/
theorem does_phase_retrieval_iff_is_phase_retrievable_magnitudeAnalysisOperator
    (Φ : I → H) (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) :
    does_phase_retrieval (𝕜 := 𝕜) Φ ↔
      is_phase_retrievable (𝕜 := 𝕜) (magnitudeAnalysisOperator Φ hΦ) := by
  simp only [does_phase_retrieval, is_phase_retrievable, is_retrievable, Subtype.ext_iff]
  rfl

/-- The distance between the magnitude measurements of two vectors. -/
noncomputable def magnitudeMeasurementDistance (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f g : H) : ℝ :=
  ‖magnitudeAnalysisOperator Φ hΦ f - magnitudeAnalysisOperator Φ hΦ g‖

/-- The distance between the magnitude measurements of a vector and itself is zero. -/
@[simp] theorem magnitudeMeasurementDistance_self (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f : H) :
    magnitudeMeasurementDistance Φ hΦ f f = 0 := by
  simp [magnitudeMeasurementDistance]

/-- Distance between magnitude measurements is symmetric. -/
theorem magnitudeMeasurementDistance_comm (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f g : H) :
    magnitudeMeasurementDistance Φ hΦ f g = magnitudeMeasurementDistance Φ hΦ g f := by
  simp [magnitudeMeasurementDistance, norm_sub_rev]

/-- Distance between magnitude measurements satisfies the triangle inequality. -/
theorem magnitudeMeasurementDistance_triangle (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f g k : H) :
    magnitudeMeasurementDistance Φ hΦ f k ≤
      magnitudeMeasurementDistance Φ hΦ f g + magnitudeMeasurementDistance Φ hΦ g k := by
  simpa [magnitudeMeasurementDistance, dist_eq_norm] using
    dist_triangle (magnitudeAnalysisOperator Φ hΦ f)
      (magnitudeAnalysisOperator Φ hΦ g) (magnitudeAnalysisOperator Φ hΦ k)

/-- The squared distance between two magnitude-analysis vectors is the sum of the
squared differences of their magnitude measurements. -/
theorem magnitudeMeasurementDistance_sq_eq_tsum
    (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f g : H) :
    magnitudeMeasurementDistance Φ hΦ f g ^ 2 =
      ∑' n : I, (‖⟪f, Φ n⟫_𝕜‖ - ‖⟪g, Φ n⟫_𝕜‖) ^ 2 := by
  let x := magnitudeAnalysisOperator Φ hΦ f - magnitudeAnalysisOperator Φ hΦ g
  have hp : 0 < ENNReal.toReal 2 := by norm_num
  calc
    ‖magnitudeAnalysisOperator Φ hΦ f - magnitudeAnalysisOperator Φ hΦ g‖ ^ 2 =
        ∑' n : I, ‖x n‖ ^ 2 := by
          simpa [x] using lp.norm_rpow_eq_tsum hp x
    _ = _ := tsum_congr fun n ↦ by
      change ‖‖⟪f, Φ n⟫_𝕜‖ - ‖⟪g, Φ n⟫_𝕜‖‖ ^ 2 = _
      simp [Real.norm_eq_abs, sq_abs]

end PhaseRetrieval.InnerProductMeasurements
