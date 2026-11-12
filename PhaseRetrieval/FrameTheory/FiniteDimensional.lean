/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.FrameTheory.Basic
import PhaseRetrieval.LinearAlgebra.Topology

/-!
# Frames in finite-dimensional spaces

In a finite-dimensional inner product space, a finite family is a frame if and only if it spans
the space. This file also defines full-spark families and shows that they span the space on
every set of indices containing at least as many elements as the dimension. Full-spark frames
form an open dense set when the family has at least as many vectors as the dimension.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable [FiniteDimensional 𝕜 H]
variable {I : Type*}

private lemma is_frame_of_injective_coefficient_map [Fintype I]
    {Φ : I → H} (T : H →ₗ[𝕜] EuclideanSpace 𝕜 I) (hT : T.ker = ⊥)
    (h_norm : ∀ f, ‖T f‖ ^ 2 = ∑' i, ‖⟪f, Φ i⟫_𝕜‖ ^ 2) :
    is_frame (𝕜 := 𝕜) Φ := by
  obtain ⟨K, _, hK⟩ := T.exists_antilipschitzWith hT
  obtain ⟨a, ha, h_lower⟩ := antilipschitzWith_iff_exists_mul_le_norm.mp ⟨K, hK⟩
  obtain ⟨b, hb, h_upper⟩ :=
    SemilinearMapClass.bound_of_continuous T T.continuous_of_finiteDimensional
  refine ⟨a ^ 2, a ^ 2 + b ^ 2, le_add_of_nonneg_right (sq_nonneg b),
    ⟨sq_pos_of_pos ha, ?_⟩, ?_⟩
  · intro f
    simpa only [mul_pow, h_norm f] using
      (sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg f)) (norm_nonneg (T f))).mpr (h_lower f)
  · refine ⟨add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg b),
      fun f ↦ Summable.of_finite, ?_⟩
    intro f
    have h_sq := (sq_le_sq₀ (norm_nonneg (T f))
      (mul_nonneg hb.le (norm_nonneg f))).mpr (h_upper f)
    nlinarith [h_norm f, mul_nonneg (sq_nonneg a) (sq_nonneg ‖f‖)]

private lemma is_frame_of_span_eq_top [Finite I] {Φ : I → H}
    (h_span : Submodule.span 𝕜 (Set.range Φ) = ⊤) : is_frame (𝕜 := 𝕜) Φ := by
  let := Fintype.ofFinite I
  let T : H →ₗ[𝕜] EuclideanSpace 𝕜 I :=
    (WithLp.linearEquiv 2 𝕜 (I → 𝕜)).symm.toLinearMap.comp
      (LinearMap.pi fun i ↦ innerₛₗ 𝕜 (Φ i))
  refine is_frame_of_injective_coefficient_map T ?_ ?_
  · apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    have h_le : Submodule.span 𝕜 (Set.range Φ) ≤ (innerₛₗ 𝕜 f).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact inner_eq_zero_symm.mp
        (congrArg (fun v : EuclideanSpace 𝕜 I ↦ v.ofLp i) (show T f = 0 from hf))
    exact inner_self_eq_zero.mp (h_le (h_span.symm ▸ Submodule.mem_top))
  · intro f
    simpa [T, tsum_fintype, norm_inner_symm] using EuclideanSpace.norm_sq_eq (T f)

/-- A finite family in a finite-dimensional space is a frame if and only if it spans
the space. -/
theorem is_frame_iff_span_eq_top
    [Finite I] {Φ : I → H} :
    is_frame (𝕜 := 𝕜) Φ ↔
      Submodule.span 𝕜 (Set.range Φ) = ⊤ := by
  refine ⟨?_, is_frame_of_span_eq_top⟩
  intro hΦ
  let := FiniteDimensional.complete 𝕜 H
  simpa only [Submodule.topologicalClosure_eq_self] using
    hΦ.topologicalClosure_span_eq_top

/-- A family in a finite-dimensional space is full spark if every subfamily containing at
most the dimension of the space is linearly independent. -/
-- Use ≤ instead of = to allow for the case where the family has fewer vectors than the
-- dimension of the space. We could also restrict the families to those which have at
-- least as many vectors as the dimension and then exchange ≤ for =.
def is_full_spark (Φ : I → H) : Prop :=
  ∀ S : Finset I, S.card ≤ Module.finrank 𝕜 H →
    LinearIndependent 𝕜 (fun n : S ↦ Φ n)

/-- A full-spark family spans the space on every subset with at least as many indices as the
dimension. -/
theorem is_full_spark.span_image_eq_top {Φ : I → H}
    (hΦ : is_full_spark (𝕜 := 𝕜) Φ) (s : Finset I) (h_card : Module.finrank 𝕜 H ≤ s.card) :
    Submodule.span 𝕜 (Φ '' s) = ⊤ := by
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq h_card
  have h_span := (hΦ t ht.le).span_eq_top_of_card_eq_finrank' ((Fintype.card_coe t).trans ht)
  refine top_unique (h_span ▸ Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨i, hts i.property, rfl⟩

/-- A full-spark family with at least as many vectors as the dimension is a frame. -/
theorem is_frame_of_is_full_spark
    [Fintype I] {Φ : I → H}
    (h_full_spark : is_full_spark (𝕜 := 𝕜) Φ)
    (h_card : Module.finrank 𝕜 H ≤ Fintype.card I) :
    is_frame (𝕜 := 𝕜) Φ := by
  apply is_frame_iff_span_eq_top.mpr
  simpa only [Finset.coe_univ, Set.image_univ] using
    h_full_spark.span_image_eq_top Finset.univ h_card

private lemma setOf_is_full_spark_and_is_frame_eq [Fintype I]
    (h_card : Module.finrank 𝕜 H ≤ Fintype.card I) :
    {Φ : I → H | is_full_spark (𝕜 := 𝕜) Φ ∧ is_frame (𝕜 := 𝕜) Φ} =
      ⋂₀ ((fun S : Finset I ↦ {Φ : I → H | LinearIndependent 𝕜 (fun n : S ↦ Φ n)}) ''
        {S | S.card ≤ Module.finrank 𝕜 H}) := by
  ext Φ
  simp only [Set.sInter_image, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, is_frame_of_is_full_spark h h_card⟩⟩

/-- Full-spark frames with at least as many vectors as the dimension form an open set. -/
theorem isOpen_setOf_is_full_spark_and_is_frame
    [Fintype I]
    (h_card : Module.finrank 𝕜 H ≤ Fintype.card I) :
    IsOpen {Φ : I → H | is_full_spark (𝕜 := 𝕜) Φ ∧ is_frame (𝕜 := 𝕜) Φ} := by
  rw [setOf_is_full_spark_and_is_frame_eq h_card]
  refine ((Set.toFinite _).image _).isOpen_sInter ?_
  rintro _ ⟨S, -, rfl⟩
  exact isOpen_setOf_linearIndependent_restrict S

/-- Full-spark frames with at least as many vectors as the dimension form a dense set. -/
theorem dense_setOf_is_full_spark_and_is_frame
    [Fintype I]
    (h_card : Module.finrank 𝕜 H ≤ Fintype.card I) :
    Dense {Φ : I → H | is_full_spark (𝕜 := 𝕜) Φ ∧ is_frame (𝕜 := 𝕜) Φ} := by
  rw [setOf_is_full_spark_and_is_frame_eq h_card]
  refine ((Set.toFinite _).image _).dense_sInter ?_ ?_
  · rintro _ ⟨S, -, rfl⟩
    exact isOpen_setOf_linearIndependent_restrict S
  · rintro _ ⟨S, hS, rfl⟩
    exact dense_setOf_linearIndependent_restrict S hS

end PhaseRetrieval
