/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.Core.OrthogonalReduction
import PhaseRetrieval.Retrieval.InnerProductMeasurements.Stability.Basic

/-!
# Orthogonal reduction for magnitude measurements

For a family `Φ` in a real or complex Hilbert space, replacing `(f, g)` by
`(f - r • (f + g), g - r • (f + g))` with `0 ≤ r ≤ 1 / 2` does not increase the discrepancy
`‖𝓐 f - 𝓐 g‖` between magnitude measurements. Hence Lipschitz stable phase retrieval (SPR) on a
subspace can be tested on orthogonal pairs, where the phase distance is `√(‖f‖ ^ 2 + ‖g‖ ^ 2)`.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-! ## Mixing -/

private lemma abs_sub_le_of_sq_sub_eq {u v a b t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hsum : t * (a + b) ≤ u + v)
    (hsq : u ^ 2 - v ^ 2 = t * (a ^ 2 - b ^ 2)) :
    |u - v| ≤ |a - b| := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · rw [show u - v = 0 by linarith, abs_zero]
    exact abs_nonneg _
  · refine le_of_mul_le_mul_right ?_ h
    calc |u - v| * (u + v) = |(u - v) * (u + v)| := by rw [abs_mul, abs_of_pos h]
      _ = |a - b| * (t * (a + b)) := by
        rw [show (u - v) * (u + v) = (a - b) * (t * (a + b)) by linear_combination hsq,
          abs_mul, abs_of_nonneg (mul_nonneg ht (add_nonneg ha hb))]
      _ ≤ |a - b| * (u + v) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

private lemma mul_norm_le_of_mixing (a b : 𝕜) {r : ℝ} (hr : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    (1 - 2 * r) * ‖a‖ ≤
      (1 - r) * ‖a - (r : 𝕜) * (a + b)‖ + r * ‖b - (r : 𝕜) * (a + b)‖ := by
  have heq : ((1 - 2 * r : ℝ) : 𝕜) * a = ((1 - r : ℝ) : 𝕜) * (a - (r : 𝕜) * (a + b)) +
      (r : 𝕜) * (b - (r : 𝕜) * (a + b)) := by
    push_cast
    ring
  simpa only [← heq, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hr,
    abs_of_nonneg (show 0 ≤ 1 - r by linarith), abs_of_nonneg (show 0 ≤ 1 - 2 * r by linarith)]
    using norm_add_le (((1 - r : ℝ) : 𝕜) * (a - (r : 𝕜) * (a + b)))
      ((r : 𝕜) * (b - (r : 𝕜) * (a + b)))

private lemma abs_norm_sub_norm_le_of_mixing (a b : 𝕜) {r : ℝ} (hr : 0 ≤ r)
    (hr_half : r ≤ 1 / 2) :
    |‖a - (r : 𝕜) * (a + b)‖ - ‖b - (r : 𝕜) * (a + b)‖| ≤ |‖a‖ - ‖b‖| := by
  refine abs_sub_le_of_sq_sub_eq (t := 1 - 2 * r) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (by linarith) ?_ ?_
  · have ha := mul_norm_le_of_mixing a b hr hr_half
    have hb := mul_norm_le_of_mixing b a hr hr_half
    rw [add_comm b a] at hb
    linarith
  · simp only [RCLike.norm_sq_eq_def, map_sub, map_add, RCLike.re_ofReal_mul,
      RCLike.im_ofReal_mul]
    ring

/-- Replacing `(f, g)` by `(f - r • (f + g), g - r • (f + g))` with `0 ≤ r ≤ 1 / 2` does not
increase the discrepancy between magnitude measurements. -/
theorem norm_magnitudeAnalysisOperator_sub_le_of_mixing {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f g : H) {r : ℝ}
    (hr : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    ‖𝓐 hΦ (f - (r : 𝕜) • (f + g)) - 𝓐 hΦ (g - (r : 𝕜) • (f + g))‖ ≤ ‖𝓐 hΦ f - 𝓐 hΦ g‖ := by
  refine lp.norm_mono (by norm_num) fun n ↦ ?_
  simpa [inner_sub_left, inner_add_left, inner_smul_left, mul_add] using
    abs_norm_sub_norm_le_of_mixing ⟪f, Φ n⟫_𝕜 ⟪g, Φ n⟫_𝕜 hr hr_half

/-! ## Orthogonal reduction -/

/-- `C`-Lipschitz-SPR on a subspace `F` can be tested on orthogonal pairs `f, g ∈ F`, whose phase
distance is `√(‖f‖ ^ 2 + ‖g‖ ^ 2)`. -/
theorem does_lipschitz_SPR_on_with_iff_orthogonal {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (F : Submodule 𝕜 H) (C : ℝ) :
    does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C (F : Set H) ↔
      0 < C ∧ ∀ f ∈ F, ∀ g ∈ F, ⟪f, g⟫_𝕜 = 0 →
        Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) ≤ C * ‖𝓐 hΦ f - 𝓐 hΦ g‖ := by
  rw [does_lipschitz_SPR_on_with_iff hΦ, ← has_lipschitz_SPR_on,
    PhaseRetrieval.has_lipschitz_SPR_on_iff_orthogonal F (𝓐 hΦ)
      (fun ω hω f _ ↦ magnitudeAnalysisOperator_eq_of_phase_equivalent hΦ ⟨ω, hω, rfl⟩)
      (fun f _ g _ r hr hr_half ↦
        norm_magnitudeAnalysisOperator_sub_le_of_mixing hΦ f g hr hr_half)]
  refine and_congr_right fun _ ↦ forall₂_congr fun f _ ↦ forall₂_congr fun g _ ↦
    forall_congr' fun hfg ↦ ?_
  rw [phaseDistance_eq_sqrt_of_inner_eq_zero hfg]

/-- `C`-Lipschitz-SPR can be tested on orthogonal pairs `f, g`, whose phase distance is
`√(‖f‖ ^ 2 + ‖g‖ ^ 2)`. -/
theorem does_lipschitz_SPR_with_iff_orthogonal {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (C : ℝ) :
    does_lipschitz_SPR_with (𝕜 := 𝕜) Φ C ↔
      0 < C ∧ ∀ f g : H, ⟪f, g⟫_𝕜 = 0 →
        Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) ≤ C * ‖𝓐 hΦ f - 𝓐 hΦ g‖ := by
  rw [← does_lipschitz_SPR_on_with_univ_iff, ← Submodule.top_coe (R := 𝕜),
    does_lipschitz_SPR_on_with_iff_orthogonal hΦ]
  simp only [Submodule.mem_top, forall_true_left]

end PhaseRetrieval.InnerProductMeasurements
