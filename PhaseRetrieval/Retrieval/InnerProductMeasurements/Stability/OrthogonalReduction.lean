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

/-- Replacing `(f, g)` by `(f - r • (f + g), g - r • (f + g))` with `0 ≤ r ≤ 1 / 2` does not
increase the discrepancy between magnitude measurements. -/
theorem norm_magnitudeAnalysisOperator_sub_le_of_mixing {Φ : I → H}
    (hΦ : HasSquareSummableCoefficients 𝕜 Φ) (f g : H) {r : ℝ}
    (hr : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    ‖𝓐 hΦ (f - (r : 𝕜) • (f + g)) - 𝓐 hΦ (g - (r : 𝕜) • (f + g))‖ ≤ ‖𝓐 hΦ f - 𝓐 hΦ g‖ := by
  refine lp.norm_mono (by norm_num) fun n ↦ ?_
  simpa [inner_sub_left, inner_add_left, inner_smul_left, mul_add] using
    abs_norm_sub_norm_le_of_mixing ⟪f, Φ n⟫_𝕜 ⟪g, Φ n⟫_𝕜 hr hr_half

/-! ## Orthogonal reduction -/

/-- `C`-Lipschitz-SPR on a subspace `F` can be tested on orthogonal pairs `f, g ∈ F`, whose phase
distance is `√(‖f‖ ^ 2 + ‖g‖ ^ 2)`. -/
theorem doesLipschitzSPROnWith_iff_orthogonal {Φ : I → H}
    (hΦ : HasSquareSummableCoefficients 𝕜 Φ) (F : Submodule 𝕜 H) (C : ℝ) :
    DoesLipschitzSPROnWith 𝕜 Φ C (F : Set H) ↔
      0 < C ∧ ∀ f ∈ F, ∀ g ∈ F, ⟪f, g⟫_𝕜 = 0 →
        Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) ≤ C * ‖𝓐 hΦ f - 𝓐 hΦ g‖ := by
  rw [doesLipschitzSPROnWith_iff hΦ, ← HasLipschitzSPROn,
    PhaseRetrieval.hasLipschitzSPROn_iff_orthogonal F (𝓐 hΦ)
      (fun ω hω f _ ↦ magnitudeAnalysisOperator_eq_of_phaseEquivalent hΦ ⟨ω, hω, rfl⟩)
      (fun f _ g _ r hr hr_half ↦
        norm_magnitudeAnalysisOperator_sub_le_of_mixing hΦ f g hr hr_half)]
  refine and_congr_right fun _ ↦ forall₂_congr fun f _ ↦ forall₂_congr fun g _ ↦
    forall_congr' fun hfg ↦ ?_
  rw [phaseDistance_eq_sqrt_of_inner_eq_zero hfg]

/-- `C`-Lipschitz-SPR can be tested on orthogonal pairs `f, g`, whose phase distance is
`√(‖f‖ ^ 2 + ‖g‖ ^ 2)`. -/
theorem doesLipschitzSPRWith_iff_orthogonal {Φ : I → H}
    (hΦ : HasSquareSummableCoefficients 𝕜 Φ) (C : ℝ) :
    DoesLipschitzSPRWith 𝕜 Φ C ↔
      0 < C ∧ ∀ f g : H, ⟪f, g⟫_𝕜 = 0 →
        Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) ≤ C * ‖𝓐 hΦ f - 𝓐 hΦ g‖ := by
  rw [← doesLipschitzSPROnWith_univ_iff, ← Submodule.top_coe (R := 𝕜),
    doesLipschitzSPROnWith_iff_orthogonal hΦ]
  simp only [Submodule.mem_top, forall_true_left]

end PhaseRetrieval.InnerProductMeasurements
