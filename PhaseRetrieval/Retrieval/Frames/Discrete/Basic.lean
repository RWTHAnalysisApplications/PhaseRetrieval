/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Core.Basic
import PhaseRetrieval.FrameTheory.Discrete.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Phase retrieval with discrete frames

Magnitude measurements of a family of vectors in an inner product space and the distance between
them, phase retrieval by a family, and the phase distance between vectors.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-- The magnitude analysis operator of a family with square summable coefficients, taking values in
`ℓ²`. -/
def magnitudeAnalysisOperator (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) : H → lp (fun _ : I ↦ ℝ) 2 :=
  fun f ↦ ⟨fun n ↦ ‖⟪f, Φ n⟫_𝕜‖, by
    apply memℓp_gen
    simpa using hΦ f⟩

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

/-- A family does phase retrieval if equality of its magnitude-measurement functions determines
vectors up to phase. -/
def does_phase_retrieval (Φ : I → H) : Prop :=
  is_phase_retrievable (𝕜 := 𝕜) (fun f n ↦ ‖⟪f, Φ n⟫_𝕜‖)

/-- Pointwise characterization of phase retrieval by equality of all magnitude measurements. -/
theorem does_phase_retrieval_iff_pointwise (Φ : I → H) :
    does_phase_retrieval (𝕜 := 𝕜) Φ ↔
      ∀ f g : H,
        (∀ n : I, ‖⟪f, Φ n⟫_𝕜‖ = ‖⟪g, Φ n⟫_𝕜‖) →
          phase_equivalent (𝕜 := 𝕜) f g := by
  constructor
  · intro h f g hfg
    exact h (funext hfg)
  · intro h f g hfg
    exact h f g (fun n ↦ congrFun hfg n)

/-- The phase distance between two vectors is the infimum of the distances from one to
any phase equivalent vector. -/
noncomputable def phaseDistance (f g : H) : ℝ :=
  sInf {d : ℝ | ∃ α : 𝕜, ‖α‖ = 1 ∧ d = ‖f - α • g‖}

/-- The phase distance between two vectors is non-negative. -/
theorem phaseDistance_nonneg (f g : H) :
    0 ≤ phaseDistance (𝕜 := 𝕜) f g := by
  unfold phaseDistance
  apply Real.sInf_nonneg
  rintro d ⟨α, hα, rfl⟩
  exact norm_nonneg _

/-- Phase distance is bounded by the distance to any unimodular scalar multiple. -/
theorem phaseDistance_le_norm_sub_smul (f g : H) {α : 𝕜} (hα : ‖α‖ = 1) :
    phaseDistance (𝕜 := 𝕜) f g ≤ ‖f - α • g‖ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d ⟨α, hα, rfl⟩
    exact norm_nonneg _
  · exact ⟨α, hα, rfl⟩

/-- The phase distance from a vector to zero is its norm. -/
@[simp] theorem phaseDistance_zero_right (f : H) :
    phaseDistance (𝕜 := 𝕜) f 0 = ‖f‖ := by
  apply le_antisymm
  · simpa using phaseDistance_le_norm_sub_smul (𝕜 := 𝕜) f 0 (α := 1) norm_one
  · unfold phaseDistance
    apply le_csInf
    · exact ⟨‖f‖, 1, norm_one, by simp⟩
    · rintro d ⟨α, hα, rfl⟩
      simp

/-- Perturbing either vector changes phase distance by at most the corresponding norm
distances. -/
theorem phaseDistance_le_norm_sub_add_phaseDistance_add_norm_sub
    (f f' g g' : H) :
    phaseDistance (𝕜 := 𝕜) f g ≤
      ‖f - f'‖ + phaseDistance (𝕜 := 𝕜) f' g' + ‖g - g'‖ := by
  have haux : phaseDistance (𝕜 := 𝕜) f g - (‖f - f'‖ + ‖g - g'‖) ≤
      phaseDistance (𝕜 := 𝕜) f' g' := by
    change phaseDistance (𝕜 := 𝕜) f g - (‖f - f'‖ + ‖g - g'‖) ≤
      sInf {d : ℝ | ∃ α : 𝕜, ‖α‖ = 1 ∧ d = ‖f' - α • g'‖}
    apply le_csInf
    · exact ⟨‖f' - g'‖, 1, norm_one, by simp⟩
    · rintro d ⟨α, hα, rfl⟩
      have hphase := phaseDistance_le_norm_sub_smul (𝕜 := 𝕜) f g hα
      have hid : f - α • g = (f - f') + ((f' - α • g') + α • (g' - g)) := by
        module
      have hnorm : ‖f - α • g‖ ≤ ‖f - f'‖ + ‖f' - α • g'‖ + ‖g - g'‖ := by
        calc
          ‖f - α • g‖ = ‖(f - f') + ((f' - α • g') + α • (g' - g))‖ :=
            congrArg norm hid
          _ ≤ ‖f - f'‖ + ‖(f' - α • g') + α • (g' - g)‖ := norm_add_le _ _
          _ ≤ ‖f - f'‖ + (‖f' - α • g'‖ + ‖α • (g' - g)‖) := by
            gcongr
            exact norm_add_le _ _
          _ = ‖f - f'‖ + ‖f' - α • g'‖ + ‖g - g'‖ := by
            rw [norm_smul, hα, one_mul, norm_sub_rev g' g, add_assoc]
      linarith
  linarith

end PhaseRetrieval
