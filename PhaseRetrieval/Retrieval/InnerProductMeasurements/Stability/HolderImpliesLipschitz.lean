/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.Core.HolderImpliesLipschitz
import PhaseRetrieval.Retrieval.InnerProductMeasurements.Stability.OrthogonalReduction

/-!
# Hölder stability implies Lipschitz stability for magnitude measurements

For a family `Φ` in a real or complex Hilbert space, Hölder stable phase retrieval (SPR) on a
subspace at any exponent `0 < γ ≤ 1` implies Lipschitz-SPR on that subspace with constant
`C ^ (1 / γ) * √2 ^ ((1 - γ) / γ)`. Hence the two notions are equivalent up to the recovery
constant.
-/

namespace PhaseRetrieval.InnerProductMeasurements

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-- `(C, γ)`-Hölder-SPR on a subspace `F` implies Lipschitz-SPR on `F` with constant
`C ^ (1 / γ) * √2 ^ ((1 - γ) / γ)`. -/
theorem doesLipschitzSPROnWith_of_doesHolderSPROnWith {Φ : I → H}
    (F : Submodule 𝕜 H) {C γ : ℝ} (h : DoesHolderSPROnWith 𝕜 Φ C γ (F : Set H)) :
    DoesLipschitzSPROnWith 𝕜 Φ
      (C ^ (1 / γ) * Real.sqrt 2 ^ ((1 - γ) / γ)) (F : Set H) := by
  obtain ⟨hΦ, h⟩ := h
  exact ⟨hΦ, hasLipschitzSPROn_of_hasHolderSPROn_innerProduct F (𝓐 hΦ)
    (fun ω hω f _ ↦ magnitudeAnalysisOperator_eq_of_phaseEquivalent hΦ ⟨ω, hω, rfl⟩)
    (fun f _ g _ r hr hr_half ↦
      norm_magnitudeAnalysisOperator_sub_le_of_mixing hΦ f g hr hr_half) h⟩

/-- `(C, γ)`-Hölder-SPR implies Lipschitz-SPR with constant
`C ^ (1 / γ) * √2 ^ ((1 - γ) / γ)`. -/
theorem doesLipschitzSPRWith_of_doesHolderSPRWith {Φ : I → H} {C γ : ℝ}
    (h : DoesHolderSPRWith 𝕜 Φ C γ) :
    DoesLipschitzSPRWith 𝕜 Φ (C ^ (1 / γ) * Real.sqrt 2 ^ ((1 - γ) / γ)) := by
  rw [← doesHolderSPROnWith_univ_iff, ← Submodule.top_coe (R := 𝕜)] at h
  rw [← doesLipschitzSPROnWith_univ_iff, ← Submodule.top_coe (R := 𝕜)]
  exact doesLipschitzSPROnWith_of_doesHolderSPROnWith ⊤ h

/-- On a subspace, Hölder-SPR is equivalent to Lipschitz-SPR, allowing different recovery
constants. -/
theorem doesHolderSPROn_iff_doesLipschitzSPROn (Φ : I → H) (F : Submodule 𝕜 H) :
    DoesHolderSPROn 𝕜 Φ (F : Set H) ↔ DoesLipschitzSPROn 𝕜 Φ (F : Set H) := by
  constructor
  · exact fun ⟨C, γ, h⟩ ↦ ⟨_, doesLipschitzSPROnWith_of_doesHolderSPROnWith F h⟩
  · exact fun ⟨C, h⟩ ↦ ⟨C, 1, doesHolderSPROnWith_one_iff.mpr h⟩

/-- Hölder-SPR is equivalent to Lipschitz-SPR, allowing different recovery constants. -/
theorem doesHolderSPR_iff_doesLipschitzSPR (Φ : I → H) :
    DoesHolderSPR 𝕜 Φ ↔ DoesLipschitzSPR 𝕜 Φ := by
  constructor
  · exact fun ⟨C, γ, h⟩ ↦ ⟨_, doesLipschitzSPRWith_of_doesHolderSPRWith h⟩
  · exact fun ⟨C, h⟩ ↦ ⟨C, 1, doesHolderSPRWith_one_iff.mpr h⟩

end PhaseRetrieval.InnerProductMeasurements
