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
-/

namespace PhaseRetrieval.VectorLattices.Complex

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
variable [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]
variable [ComplexVectorLattice Z]

/-- A subset `s ⊆ Z` does PR when equal lattice moduli determine its vectors
up to a complex scalar of norm one. This specializes Core's `PhaseRetrieval.is_phase_retrievable_on`
to the measurement map `f ↦ |f|_ℂ` and scalar field `ℂ`.

The name follows the usual wording in vector and Banach lattice theory: a subset “does PR” (with
respect to the ambient lattice modulus). We omit `_on` because the measurement map is fixed in
this setting and the subset is already an explicit argument. -/
def does_PR (s : Set Z) : Prop :=
  is_phase_retrievable_on (𝕜 := ℂ) (fun f : Z ↦ |f|_ℂ) s

/-- A subset `s ⊆ Z` of a complex vector lattice does PR iff
equal lattice moduli determine vectors up to a complex scalar of norm one. -/
theorem does_PR_iff (s : Set Z) :
    does_PR s ↔
      ∀ f ∈ s, ∀ g ∈ s, |f|_ℂ = |g|_ℂ →
        ∃ α : ℂ, ‖α‖ = 1 ∧ f = α • g := by
  rfl

/-- If `s ⊆ t ⊆ Z` and `t` does PR, then `s` does PR as well. -/
theorem does_PR_of_subset {s t : Set Z} (hst : s ⊆ t)
    (ht : does_PR t) : does_PR s :=
  is_retrievable_on_of_subset hst ht

/-- The zero subspace of a complex vector lattice `Z` does PR. -/
@[simp] theorem does_PR_bot :
    does_PR ((⊥ : Submodule ℂ Z) : Set Z) :=
  is_phase_retrievable_on_bot (𝕜 := ℂ) (fun f : Z ↦ |f|_ℂ)

/-- The complex linear subspace spanned by a vector `u ∈ Z` does PR. -/
theorem does_PR_span_singleton (u : Z) :
    does_PR (Submodule.span ℂ {u} : Set Z) :=
  is_phase_retrievable_on_span_singleton (𝕜 := ℂ)
    (fun f : Z ↦ |f|_ℂ)
    (fun a f ↦ by
      simpa only [← Subtype.coe_inj, ComplexVectorLattice.coe_smul,
        selfAdjoint.val_smul] using ComplexVectorLattice.modulus_smul a f)
    (fun f ↦ (ComplexVectorLattice.modulus_eq_zero_iff f).mp) u

/-- A complex linear subspace `F ⊆ Z` with dimension at most one does PR. -/
theorem does_PR_of_rank_le_one (F : Submodule ℂ Z)
    (hF : Module.rank ℂ F ≤ 1) : does_PR (F : Set Z) :=
  is_phase_retrievable_on_of_rank_le_one (𝕜 := ℂ)
    (fun f : Z ↦ |f|_ℂ)
    (fun a f ↦ by
      simpa only [← Subtype.coe_inj, ComplexVectorLattice.coe_smul,
        selfAdjoint.val_smul] using ComplexVectorLattice.modulus_smul a f)
    (fun f ↦ (ComplexVectorLattice.modulus_eq_zero_iff f).mp) F hF

end PhaseRetrieval.VectorLattices.Complex
