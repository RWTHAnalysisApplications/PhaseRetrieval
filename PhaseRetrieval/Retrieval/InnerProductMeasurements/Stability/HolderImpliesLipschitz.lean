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
theorem does_lipschitz_SPR_on_with_of_does_holder_SPR_on_with {Φ : I → H}
    (F : Submodule 𝕜 H) {C γ : ℝ} (h : does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ (F : Set H)) :
    does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ
      (C ^ (1 / γ) * Real.sqrt 2 ^ ((1 - γ) / γ)) (F : Set H) := by
  obtain ⟨hΦ, h⟩ := h
  exact ⟨hΦ, has_lipschitz_SPR_on_of_has_holder_SPR_on_innerProduct F (𝓐 hΦ)
    (fun ω hω f _ ↦ magnitudeAnalysisOperator_eq_of_phase_equivalent hΦ ⟨ω, hω, rfl⟩)
    (fun f _ g _ r hr hr_half ↦
      norm_magnitudeAnalysisOperator_sub_le_of_mixing hΦ f g hr hr_half) h⟩

/-- `(C, γ)`-Hölder-SPR implies Lipschitz-SPR with constant
`C ^ (1 / γ) * √2 ^ ((1 - γ) / γ)`. -/
theorem does_lipschitz_SPR_with_of_does_holder_SPR_with {Φ : I → H} {C γ : ℝ}
    (h : does_holder_SPR_with (𝕜 := 𝕜) Φ C γ) :
    does_lipschitz_SPR_with (𝕜 := 𝕜) Φ (C ^ (1 / γ) * Real.sqrt 2 ^ ((1 - γ) / γ)) := by
  rw [← does_holder_SPR_on_with_univ_iff, ← Submodule.top_coe (R := 𝕜)] at h
  rw [← does_lipschitz_SPR_on_with_univ_iff, ← Submodule.top_coe (R := 𝕜)]
  exact does_lipschitz_SPR_on_with_of_does_holder_SPR_on_with ⊤ h

/-- On a subspace, Hölder-SPR is equivalent to Lipschitz-SPR, allowing different recovery
constants. -/
theorem does_holder_SPR_on_iff_does_lipschitz_SPR_on (Φ : I → H) (F : Submodule 𝕜 H) :
    does_holder_SPR_on (𝕜 := 𝕜) Φ (F : Set H) ↔ does_lipschitz_SPR_on (𝕜 := 𝕜) Φ (F : Set H) := by
  constructor
  · exact fun ⟨C, γ, h⟩ ↦ ⟨_, does_lipschitz_SPR_on_with_of_does_holder_SPR_on_with F h⟩
  · exact fun ⟨C, h⟩ ↦ ⟨C, 1, does_holder_SPR_on_with_one_iff.mpr h⟩

/-- Hölder-SPR is equivalent to Lipschitz-SPR, allowing different recovery constants. -/
theorem does_holder_SPR_iff_does_lipschitz_SPR (Φ : I → H) :
    does_holder_SPR (𝕜 := 𝕜) Φ ↔ does_lipschitz_SPR (𝕜 := 𝕜) Φ := by
  constructor
  · exact fun ⟨C, γ, h⟩ ↦ ⟨_, does_lipschitz_SPR_with_of_does_holder_SPR_with h⟩
  · exact fun ⟨C, h⟩ ↦ ⟨C, 1, does_holder_SPR_with_one_iff.mpr h⟩

end PhaseRetrieval.InnerProductMeasurements
