/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.Basic
import BanLat.Basic

/-!
# Phase retrieval (PR) in real vector lattices

This file defines subsets of real vector lattices that do PR from the ambient
lattice absolute value, with basic consequences for real linear subspaces.

These definitions require neither a norm nor completeness.
-/

namespace PhaseRetrieval.VectorLattices.Real

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [VectorLattice E]

/-- A subset `s ⊆ E` does PR when equal lattice absolute values determine its vectors
up to a real scalar of norm one.

This specializes Core's `PhaseRetrieval.is_phase_retrievable_on` to the measurement map
`f ↦ |f|` and scalar field `ℝ`. -/
def does_phase_retrieval (s : Set E) : Prop :=
  is_phase_retrievable_on (𝕜 := ℝ) (fun f : E ↦ |f|) s

/-- A subset `s ⊆ E` of a real vector lattice does PR iff
equal lattice absolute values determine vectors up to a real scalar of norm one. -/
theorem does_phase_retrieval_iff (s : Set E) :
    does_phase_retrieval s ↔
      ∀ f ∈ s, ∀ g ∈ s, |f| = |g| → f = g ∨ f = -g := by
  change (∀ f ∈ s, ∀ g ∈ s, |f| = |g| → phase_equivalent (𝕜 := ℝ) f g) ↔ _
  simp only [phase_equivalent_real_iff]

/-- If `s ⊆ t ⊆ E` and `t` does PR, then `s` does PR as well. -/
theorem does_phase_retrieval_of_subset {s t : Set E} (hst : s ⊆ t)
    (ht : does_phase_retrieval t) : does_phase_retrieval s :=
  is_retrievable_on_of_subset hst ht

/-- The zero subspace of a real vector lattice `E` does PR. -/
@[simp] theorem does_phase_retrieval_bot :
    does_phase_retrieval ((⊥ : Submodule ℝ E) : Set E) :=
  is_phase_retrievable_on_bot (𝕜 := ℝ) (fun f : E ↦ |f|)

/-- The real linear subspace spanned by a vector `u ∈ E` does PR. -/
theorem does_phase_retrieval_span_singleton (u : E) :
    does_phase_retrieval (Submodule.span ℝ {u} : Set E) :=
  is_phase_retrievable_on_span_singleton (𝕜 := ℝ) (fun f : E ↦ |f|)
    (fun a f ↦ by simpa only [Real.norm_eq_abs] using abs_smul' f a)
    (fun f ↦ (abs_eq_zero_iff_zero f).mp) u

/-- A real linear subspace `F ⊆ E` with dimension at most one does PR. -/
theorem does_phase_retrieval_of_rank_le_one (F : Submodule ℝ E)
    (hF : Module.rank ℝ F ≤ 1) : does_phase_retrieval (F : Set E) :=
  is_phase_retrievable_on_of_rank_le_one (𝕜 := ℝ) (fun f : E ↦ |f|)
    (fun a f ↦ by simpa only [Real.norm_eq_abs] using abs_smul' f a)
    (fun f ↦ (abs_eq_zero_iff_zero f).mp) F hF

end PhaseRetrieval.VectorLattices.Real
