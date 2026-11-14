/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.Basic
import BanLat.ComplexBanachLattice.Basic

/-!
# Phase retrieval (PR) in complex vector lattices

This file defines subsets of complex vector lattices that do PR from the ambient
lattice modulus `|·|_ℂ`, with basic consequences for complex linear subspaces.

These definitions require neither a norm nor completeness.
-/

namespace PhaseRetrieval.VectorLattices.Complex

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
variable [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]
variable [ComplexVectorLattice Z]

/-- A subset `s ⊆ Z` does PR when equal lattice moduli determine its vectors
up to a complex scalar of norm one.

This specializes Core's `PhaseRetrieval.is_phase_retrievable_on` to the measurement map
`f ↦ |f|_ℂ` and scalar field `ℂ`. -/
def does_phase_retrieval (s : Set Z) : Prop :=
  is_phase_retrievable_on (𝕜 := ℂ) (fun f : Z ↦ |f|_ℂ) s

/-- A subset `s ⊆ Z` of a complex vector lattice does PR iff
equal lattice moduli determine vectors up to a complex scalar of norm one. -/
theorem does_phase_retrieval_iff (s : Set Z) :
    does_phase_retrieval s ↔
      ∀ f ∈ s, ∀ g ∈ s, |f|_ℂ = |g|_ℂ →
        ∃ α : ℂ, ‖α‖ = 1 ∧ f = α • g := by
  rfl

/-- The zero subspace of a complex vector lattice `Z` does PR. -/
@[simp] theorem does_phase_retrieval_bot :
    does_phase_retrieval ((⊥ : Submodule ℂ Z) : Set Z) :=
  is_phase_retrievable_on_bot (𝕜 := ℂ) (fun f : Z ↦ |f|_ℂ)

/-- If `s ⊆ t ⊆ Z` and `t` does PR, then `s` does PR as well. -/
theorem does_phase_retrieval_of_subset {s t : Set Z} (hst : s ⊆ t)
    (ht : does_phase_retrieval t) : does_phase_retrieval s :=
  is_retrievable_on_of_subset hst ht

/-- The complex linear subspace spanned by a vector `u ∈ Z` does PR. -/
theorem does_phase_retrieval_span_singleton (u : Z) :
    does_phase_retrieval (Submodule.span ℂ {u} : Set Z) :=
  is_phase_retrievable_on_span_singleton (𝕜 := ℂ)
    (fun f : Z ↦ |f|_ℂ)
    (fun a f ↦ by
      simpa only [← Subtype.coe_inj, ComplexVectorLattice.coe_smul,
        selfAdjoint.val_smul] using ComplexVectorLattice.modulus_smul a f)
    (fun f ↦ (ComplexVectorLattice.modulus_eq_zero_iff f).mp) u

/-- A complex linear subspace `F ⊆ Z` with dimension at most one does PR. -/
theorem does_phase_retrieval_of_rank_le_one (F : Submodule ℂ Z)
    (hF : Module.rank ℂ F ≤ 1) : does_phase_retrieval (F : Set Z) :=
  is_phase_retrievable_on_of_rank_le_one (𝕜 := ℂ)
    (fun f : Z ↦ |f|_ℂ)
    (fun a f ↦ by
      simpa only [← Subtype.coe_inj, ComplexVectorLattice.coe_smul,
        selfAdjoint.val_smul] using ComplexVectorLattice.modulus_smul a f)
    (fun f ↦ (ComplexVectorLattice.modulus_eq_zero_iff f).mp) F hF

end PhaseRetrieval.VectorLattices.Complex
