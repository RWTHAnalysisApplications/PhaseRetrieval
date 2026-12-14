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
up to a complex scalar of norm one. This specializes Core's `PhaseRetrieval.IsPhaseRetrievableOn`
to the measurement map `f ↦ |f|_ℂ` and scalar field `ℂ`.

The name follows the usual wording in vector and Banach lattice theory: a subset “does PR” (with
respect to the ambient lattice modulus). We omit `On` because the measurement map is fixed in
this setting and the subset is already an explicit argument. -/
def DoesPR (s : Set Z) : Prop :=
  IsPhaseRetrievableOn ℂ (fun f : Z ↦ |f|_ℂ) s

/-- A subset `s ⊆ Z` of a complex vector lattice does PR iff
equal lattice moduli determine vectors up to a complex scalar of norm one. -/
theorem doesPR_iff (s : Set Z) :
    DoesPR s ↔
      ∀ f ∈ s, ∀ g ∈ s, |f|_ℂ = |g|_ℂ →
        ∃ α : ℂ, ‖α‖ = 1 ∧ f = α • g := by
  rfl

/-- If `s ⊆ t ⊆ Z` and `t` does PR, then `s` does PR as well. -/
theorem doesPR_of_subset {s t : Set Z} (hst : s ⊆ t)
    (ht : DoesPR t) : DoesPR s :=
  isRetrievableOn_of_subset hst ht

/-- The zero subspace of a complex vector lattice `Z` does PR. -/
theorem doesPR_bot :
    DoesPR ((⊥ : Submodule ℂ Z) : Set Z) :=
  isPhaseRetrievableOn_bot (𝕜 := ℂ) (fun f : Z ↦ |f|_ℂ)

/-- The complex linear subspace spanned by a vector `u ∈ Z` does PR. -/
theorem doesPR_span_singleton (u : Z) :
    DoesPR (Submodule.span ℂ {u} : Set Z) :=
  isPhaseRetrievableOn_span_singleton (𝕜 := ℂ)
    (fun f : Z ↦ |f|_ℂ)
    (fun a f ↦ by
      simpa only [← Subtype.coe_inj, ComplexVectorLattice.coe_smul,
        selfAdjoint.val_smul] using ComplexVectorLattice.modulus_smul a f)
    (fun f ↦ (ComplexVectorLattice.modulus_eq_zero_iff f).mp) u

/-- A complex linear subspace `F ⊆ Z` with dimension at most one does PR. -/
theorem doesPR_of_rank_le_one (F : Submodule ℂ Z)
    (hF : Module.rank ℂ F ≤ 1) : DoesPR (F : Set Z) :=
  isPhaseRetrievableOn_of_rank_le_one (𝕜 := ℂ)
    (fun f : Z ↦ |f|_ℂ)
    (fun a f ↦ by
      simpa only [← Subtype.coe_inj, ComplexVectorLattice.coe_smul,
        selfAdjoint.val_smul] using ComplexVectorLattice.modulus_smul a f)
    (fun f ↦ (ComplexVectorLattice.modulus_eq_zero_iff f).mp) F hF

end PhaseRetrieval.VectorLattices.Complex
