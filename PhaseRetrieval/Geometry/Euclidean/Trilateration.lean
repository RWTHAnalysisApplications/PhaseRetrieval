/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.PerpBisector

/-!
# Trilateration in the plane

Trilateration determines a point from its distances to known reference points. In a
two-dimensional real inner product space, such as `ℝ²` or `ℂ`, three reference points suffice
precisely when they are not collinear: two points with the same distances to three non-collinear
points coincide, while three collinear points cannot distinguish a point from its reflection across
the line through them.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In a two-dimensional real inner product space, two points with the same distances to three
non-collinear points coincide. -/
theorem eq_of_dist_eq_of_not_collinear (hd : Module.finrank ℝ V = 2) {a : Fin 3 → V}
    (ha : ¬Collinear ℝ (Set.range a)) {z w : V} (h : ∀ j, dist z (a j) = dist w (a j)) :
    z = w := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hd
  have : Fact (Module.finrank ℝ V = 1 + 1) := ⟨hd⟩
  by_contra hzw
  refine ha (collinear_iff_finrank_le_one.mpr ?_)
  have hsub : Set.range a ⊆ AffineSubspace.perpBisector z w := by
    rintro _ ⟨j, rfl⟩
    exact AffineSubspace.mem_perpBisector_iff_dist_eq'.mpr (h j)
  have hle : vectorSpan ℝ (Set.range a) ≤ (AffineSubspace.perpBisector z w).direction := by
    rw [← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr hsub)
  calc Module.finrank ℝ (vectorSpan ℝ (Set.range a))
      ≤ Module.finrank ℝ (AffineSubspace.perpBisector z w).direction :=
        Submodule.finrank_mono hle
    _ = 1 := by
        rw [AffineSubspace.direction_perpBisector]
        exact Submodule.finrank_orthogonal_span_singleton (vsub_ne_zero.mpr (Ne.symm hzw))

private lemma exists_ne_zero_inner_eq_zero (hd : Module.finrank ℝ V = 2) (v : V) :
    ∃ u : V, u ≠ 0 ∧ ⟪v, u⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hd
  have : Fact (Module.finrank ℝ V = 1 + 1) := ⟨hd⟩
  rcases eq_or_ne v 0 with rfl | hv
  · have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hd
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    exact ⟨u, hu, inner_zero_left _⟩
  · have hK : (ℝ ∙ v)ᗮ ≠ ⊥ := by
      intro h
      have := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 1) hv
      rw [h, finrank_bot] at this
      exact zero_ne_one this
    obtain ⟨u, hu, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    exact ⟨u, hu₀, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu⟩

/-- In a two-dimensional real inner product space, a point is determined by its distances to
three points if and only if the points are not collinear. -/
theorem forall_eq_of_dist_eq_iff_not_collinear (hd : Module.finrank ℝ V = 2) {a : Fin 3 → V} :
    (∀ z w : V, (∀ j, dist z (a j) = dist w (a j)) → z = w) ↔ ¬Collinear ℝ (Set.range a) := by
  refine ⟨fun h hcol ↦ ?_, fun ha z w ↦ eq_of_dist_eq_of_not_collinear hd ha⟩
  -- Reflect a point off the line through the three points across this line.
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  obtain ⟨u, hu₀, hu⟩ := exists_ne_zero_inner_eq_zero hd v
  have huu : u + p₀ = -u + p₀ := h (u + p₀) (-u + p₀) fun j ↦ ?_
  · rw [add_left_inj, eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at huu
    exact hu₀ (huu.resolve_left two_ne_zero)
  obtain ⟨r, hr⟩ := hv (a j) ⟨j, rfl⟩
  rw [hr, vadd_eq_add, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
    norm_sub_sq_real, norm_neg, inner_neg_left, real_inner_smul_right, real_inner_comm, hu]
  ring

end PhaseRetrieval
