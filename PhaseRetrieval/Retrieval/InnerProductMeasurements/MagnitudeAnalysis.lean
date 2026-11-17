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
`ℓ²`. The squared `ℓ²`-distance between two magnitude measurements is the sum of the squared
differences of the individual magnitudes. An upper frame bound `B` makes the operator
`√B`-Lipschitz, and for a Parseval frame it preserves norms.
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
def magnitudeAnalysisOperator {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) : H → lp (fun _ : I ↦ ℝ) 2 :=
  fun f ↦ lp.toNorm (𝓣 hΦ f)

/-- Scoped notation for the magnitude analysis operator. -/
scoped notation "𝓐" => magnitudeAnalysisOperator

/-- The entries of the magnitude analysis operator are the magnitudes of the inner products with
the family. -/
@[simp] theorem magnitudeAnalysisOperator_apply {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f : H) (n : I) :
    𝓐 hΦ f n = ‖⟪f, Φ n⟫_𝕜‖ :=
  norm_inner_symm (Φ n) f

/-- The magnitude analysis operator has the same `ℓ²`-norm as the analysis operator. -/
@[simp] theorem norm_magnitudeAnalysisOperator {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f : H) :
    ‖𝓐 hΦ f‖ = ‖𝓣 hΦ f‖ :=
  lp.norm_toNorm

/-- The magnitude analysis operator of a Parseval frame preserves norms. -/
theorem norm_magnitudeAnalysisOperator_of_is_parseval_frame {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (hP : is_parseval_frame (𝕜 := 𝕜) Φ)
    (f : H) :
    ‖𝓐 hΦ f‖ = ‖f‖ := by
  have hsq : ‖𝓐 hΦ f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_magnitudeAnalysisOperator, norm_analysisOperator_sq_eq_tsum]
    exact le_antisymm (by simpa using hP.upper_frame_bound.le f)
      (by simpa using hP.lower_frame_bound.le f)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg f)).1 hsq

/-- The magnitude analysis operator maps zero to zero. -/
@[simp] theorem magnitudeAnalysisOperator_zero {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) :
    𝓐 hΦ 0 = 0 := by
  ext n
  simp

/-- The magnitude analysis operator is absolutely homogeneous. -/
theorem magnitudeAnalysisOperator_smul {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (c : 𝕜) (f : H) :
    𝓐 hΦ (c • f) = ‖c‖ • 𝓐 hΦ f := by
  ext n
  simp [inner_smul_left]

/-- Phase equivalent vectors have the same magnitude measurements. -/
theorem magnitudeAnalysisOperator_eq_of_phase_equivalent {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) {f g : H}
    (h : phase_equivalent (𝕜 := 𝕜) f g) :
    𝓐 hΦ f = 𝓐 hΦ g := by
  obtain ⟨α, hα, rfl⟩ := h
  rw [magnitudeAnalysisOperator_smul, hα, one_smul]

/-- The distance between magnitude measurements is bounded by the `ℓ²`-norm of the analysis
coefficients of the difference. -/
theorem norm_magnitudeAnalysisOperator_sub_le {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f g : H) :
    ‖𝓐 hΦ f - 𝓐 hΦ g‖ ≤ ‖𝓣 hΦ (f - g)‖ := by
  apply lp.norm_mono (by norm_num)
  intro n
  simpa [inner_sub_right, norm_inner_symm] using
    abs_norm_sub_norm_le ⟪Φ n, f⟫_𝕜 ⟪Φ n, g⟫_𝕜

/-- An upper frame bound `B` makes the magnitude analysis operator `√B`-Lipschitz. -/
theorem lipschitzWith_magnitudeAnalysisOperator {Φ : I → H} {B : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) :
    LipschitzWith (Real.toNNReal (Real.sqrt B)) (𝓐 hΦ.summable) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg B)]
  exact (norm_magnitudeAnalysisOperator_sub_le hΦ.summable f g).trans
    (hΦ.norm_analysisOperator_le (f - g))

/-- The magnitude analysis operator of a family with an upper frame bound is continuous. -/
theorem continuous_magnitudeAnalysisOperator {Φ : I → H} {B : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) :
    Continuous (𝓐 hΦ.summable) :=
  (lipschitzWith_magnitudeAnalysisOperator hΦ).continuous

/-- A family with square summable coefficients does phase retrieval exactly when its magnitude
analysis operator determines signals up to phase. -/
theorem does_phase_retrieval_iff_is_phase_retrievable_magnitudeAnalysisOperator
    {Φ : I → H} (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) :
    does_phase_retrieval (𝕜 := 𝕜) Φ ↔
      is_phase_retrievable (𝕜 := 𝕜) (𝓐 hΦ) := by
  rw [does_phase_retrieval_iff_pointwise]
  constructor
  · intro h f g hfg
    apply h f g
    intro n
    simpa only [magnitudeAnalysisOperator_apply] using
      congrArg (fun v : lp (fun _ : I ↦ ℝ) 2 ↦ v n) hfg
  · intro h f g hfg
    apply h
    ext n
    simpa only [magnitudeAnalysisOperator_apply] using hfg n

/-- A family with square summable coefficients does phase retrieval on `𝒞` exactly when its
magnitude analysis operator determines the signals in `𝒞` up to phase. -/
theorem does_phase_retrieval_on_iff_is_phase_retrievable_on_magnitudeAnalysisOperator
    {Φ : I → H} (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (𝒞 : Set H) :
    does_phase_retrieval_on (𝕜 := 𝕜) Φ 𝒞 ↔
      is_phase_retrievable_on (𝕜 := 𝕜) (𝓐 hΦ) 𝒞 := by
  rw [does_phase_retrieval_on_iff_pointwise]
  constructor
  · intro h f hf g hg hfg
    apply h f hf g hg
    intro n
    simpa only [magnitudeAnalysisOperator_apply] using
      congrArg (fun v : lp (fun _ : I ↦ ℝ) 2 ↦ v n) hfg
  · intro h f hf g hg hfg
    apply h hf hg
    ext n
    simpa only [magnitudeAnalysisOperator_apply] using hfg n

/-- The squared distance between two magnitude-analysis vectors is the sum of the
squared differences of their magnitude measurements. -/
theorem norm_magnitudeAnalysisOperator_sub_sq_eq_tsum
    {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f g : H) :
    ‖𝓐 hΦ f - 𝓐 hΦ g‖ ^ 2 =
      ∑' n : I, (‖⟪f, Φ n⟫_𝕜‖ - ‖⟪g, Φ n⟫_𝕜‖) ^ 2 := by
  let x := 𝓐 hΦ f - 𝓐 hΦ g
  have hp : 0 < ENNReal.toReal 2 := by norm_num
  calc
    ‖𝓐 hΦ f - 𝓐 hΦ g‖ ^ 2 = ∑' n : I, ‖x n‖ ^ 2 := by
      simpa [x] using lp.norm_rpow_eq_tsum hp x
    _ = _ := tsum_congr fun n ↦ by simp [x, Real.norm_eq_abs, sq_abs]

end PhaseRetrieval.InnerProductMeasurements
