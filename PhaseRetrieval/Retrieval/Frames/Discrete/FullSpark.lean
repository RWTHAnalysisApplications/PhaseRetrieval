/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.Frames.Discrete.ComplementProperty.Real
import PhaseRetrieval.LinearAlgebra.Topology

/-!
# Full spark and phase retrieval

Full-spark families with sufficiently many vectors are frames in finite-dimensional
inner product spaces and do phase retrieval over the real scalar field. Moreover, full-spark
frames form an open dense set of families.
-/

namespace PhaseRetrieval

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-- A full-spark family with at least as many vectors as the dimension is a frame. -/
theorem is_frame_of_is_full_spark
    [FiniteDimensional 𝕜 H] [Fintype I] {Φ : I → H}
    (h_full_spark : is_full_spark (𝕜 := 𝕜) Φ)
    (h_card : Module.finrank 𝕜 H ≤ Fintype.card I) :
    is_frame (𝕜 := 𝕜) Φ := by
  apply is_frame_iff_span_eq_top.mpr
  simpa only [Finset.coe_univ, Set.image_univ] using
    h_full_spark.span_image_eq_top Finset.univ h_card

/-- A full-spark family with at least twice the dimension minus one vectors does
phase retrieval over the real scalar field. -/
theorem does_phase_retrieval_of_is_full_spark
    [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Fintype I] {Φ : I → H}
    (h_full_spark : is_full_spark (𝕜 := ℝ) Φ)
    (h_card : 2 * Module.finrank ℝ H - 1 ≤ Fintype.card I) :
    does_phase_retrieval (𝕜 := ℝ) Φ := by
  let := FiniteDimensional.complete ℝ H
  exact does_phase_retrieval_of_has_complement_property
    (has_complement_property_of_is_full_spark h_full_spark h_card)

private lemma setOf_is_full_spark_and_is_frame_eq [FiniteDimensional 𝕜 H] [Fintype I]
    (h_card : Module.finrank 𝕜 H ≤ Fintype.card I) :
    {Φ : I → H | is_full_spark (𝕜 := 𝕜) Φ ∧ is_frame (𝕜 := 𝕜) Φ} =
      ⋂₀ ((fun S : Finset I ↦ {Φ : I → H | LinearIndependent 𝕜 (fun n : S ↦ Φ n)}) ''
        {S | S.card ≤ Module.finrank 𝕜 H}) := by
  ext Φ
  simp only [Set.sInter_image, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, is_frame_of_is_full_spark h h_card⟩⟩

/-- Full-spark frames with at least as many vectors as the dimension form an open set. -/
theorem isOpen_setOf_is_full_spark_and_is_frame
    [FiniteDimensional 𝕜 H] [Fintype I]
    (h_card : Module.finrank 𝕜 H ≤ Fintype.card I) :
    IsOpen {Φ : I → H | is_full_spark (𝕜 := 𝕜) Φ ∧ is_frame (𝕜 := 𝕜) Φ} := by
  rw [setOf_is_full_spark_and_is_frame_eq h_card]
  refine ((Set.toFinite _).image _).isOpen_sInter ?_
  rintro _ ⟨S, -, rfl⟩
  exact isOpen_setOf_linearIndependent_restrict S

/-- Full-spark frames with at least as many vectors as the dimension form a dense set. -/
theorem dense_setOf_is_full_spark_and_is_frame
    [FiniteDimensional 𝕜 H] [Fintype I]
    (h_card : Module.finrank 𝕜 H ≤ Fintype.card I) :
    Dense {Φ : I → H | is_full_spark (𝕜 := 𝕜) Φ ∧ is_frame (𝕜 := 𝕜) Φ} := by
  rw [setOf_is_full_spark_and_is_frame_eq h_card]
  refine ((Set.toFinite _).image _).dense_sInter ?_ ?_
  · rintro _ ⟨S, -, rfl⟩
    exact isOpen_setOf_linearIndependent_restrict S
  · rintro _ ⟨S, hS, rfl⟩
    exact dense_setOf_linearIndependent_restrict S hS

/-- In a finite-dimensional real space, families with at least twice the dimension minus one
vectors contain an open dense set of frames doing phase retrieval. -/
theorem exists_isOpen_dense_is_frame_and_does_phase_retrieval
    [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Fintype I]
    (h_card : 2 * Module.finrank ℝ H - 1 ≤ Fintype.card I) :
    ∃ U : Set (I → H), IsOpen U ∧ Dense U ∧
      ∀ Φ ∈ U, is_frame (𝕜 := ℝ) Φ ∧ does_phase_retrieval (𝕜 := ℝ) Φ := by
  have h_card' : Module.finrank ℝ H ≤ Fintype.card I := by omega
  exact ⟨_, isOpen_setOf_is_full_spark_and_is_frame (𝕜 := ℝ) h_card',
    dense_setOf_is_full_spark_and_is_frame h_card',
    fun Φ hΦ ↦ ⟨hΦ.2, does_phase_retrieval_of_is_full_spark hΦ.1 h_card⟩⟩

end PhaseRetrieval
