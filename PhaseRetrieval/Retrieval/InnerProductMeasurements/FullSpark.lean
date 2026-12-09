/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.InnerProductMeasurements.ComplementProperty.Real

/-!
# Full spark and phase retrieval

Over the real scalar field, a full-spark family with at least `2 d - 1` vectors in a space of
dimension `d` does phase retrieval. Consequently, when the index set has at least `2 d - 1`
elements, the families that are frames doing phase retrieval contain an open dense set of
families.
-/

namespace PhaseRetrieval.InnerProductMeasurements

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-- A full-spark family with at least twice the dimension minus one vectors does
phase retrieval over the real scalar field. -/
theorem does_PR_of_is_full_spark
    [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Fintype I] {Φ : I → H}
    (h_full_spark : is_full_spark (𝕜 := ℝ) Φ)
    (h_card : 2 * Module.finrank ℝ H - 1 ≤ Fintype.card I) :
    does_PR (𝕜 := ℝ) Φ := by
  let := FiniteDimensional.complete ℝ H
  exact does_PR_of_has_complement_property
    (has_complement_property_of_is_full_spark h_full_spark h_card)

/-- In a finite-dimensional real space, if the index set has at least twice the dimension minus
one elements, there is an open dense set of families all of which are frames doing phase
retrieval. -/
theorem exists_isOpen_dense_is_frame_and_does_PR
    [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Fintype I]
    (h_card : 2 * Module.finrank ℝ H - 1 ≤ Fintype.card I) :
    ∃ U : Set (I → H), IsOpen U ∧ Dense U ∧
      ∀ Φ ∈ U, is_frame (𝕜 := ℝ) Φ ∧ does_PR (𝕜 := ℝ) Φ := by
  have h_card' : Module.finrank ℝ H ≤ Fintype.card I := by omega
  exact ⟨_, isOpen_setOf_is_full_spark_and_is_frame (𝕜 := ℝ) h_card',
    dense_setOf_is_full_spark_and_is_frame h_card',
    fun Φ hΦ ↦ ⟨hΦ.2, does_PR_of_is_full_spark hΦ.1 h_card⟩⟩

end PhaseRetrieval.InnerProductMeasurements
