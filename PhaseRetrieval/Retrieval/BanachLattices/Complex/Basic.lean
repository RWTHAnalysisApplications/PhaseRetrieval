/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.BanachLattices.Basic
import BanLat.ComplexBanachLattice.Basic

/-!
# Phase retrieval in complex vector lattices

Phase retrieval on subsets of complex vector lattices from the self-adjoint-valued modulus.
The definition requires neither a norm nor completeness.
-/

namespace PhaseRetrieval.BanachLattices.Complex

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable [StarAddMonoid E] [StarModule ℂ E]
variable [Lattice (selfAdjoint E)] [IsOrderedAddMonoid (selfAdjoint E)]
variable [ComplexVectorLattice E]

/-- Equal lattice moduli determine vectors in `s` up to a complex scalar of norm one. -/
def does_phase_retrieval (s : Set E) : Prop :=
  BanachLattices.does_phase_retrieval (𝕜 := ℂ) ComplexVectorLattice.modulus s

/-- A subset of a complex vector lattice does phase retrieval iff equal lattice moduli
determine its vectors up to a unimodular scalar. -/
theorem does_phase_retrieval_iff (s : Set E) :
    does_phase_retrieval s ↔
      ∀ f ∈ s, ∀ g ∈ s, ComplexVectorLattice.modulus f = ComplexVectorLattice.modulus g →
        ∃ α : ℂ, ‖α‖ = 1 ∧ f = α • g := by
  rfl

/-- Every complex linear subspace spanned by one vector does phase retrieval. -/
theorem does_phase_retrieval_span_singleton (u : E) :
    does_phase_retrieval (Submodule.span ℂ {u} : Set E) :=
  BanachLattices.does_phase_retrieval_span_singleton (𝕜 := ℂ)
    ComplexVectorLattice.modulus
    (fun a f ↦ Subtype.ext <| by
      simpa only [ComplexVectorLattice.coe_smul, selfAdjoint.val_smul] using
        congrArg (fun x : selfAdjoint E ↦ (x : E))
          (ComplexVectorLattice.modulus_smul a f))
    (fun f ↦ (ComplexVectorLattice.modulus_eq_zero_iff f).mp) u

/-- The zero subspace does phase retrieval. -/
@[simp] theorem does_phase_retrieval_bot :
    does_phase_retrieval ((⊥ : Submodule ℂ E) : Set E) :=
  BanachLattices.does_phase_retrieval_bot (𝕜 := ℂ) ComplexVectorLattice.modulus

/-- Every complex linear subspace of dimension at most one does phase retrieval. -/
theorem does_phase_retrieval_of_rank_le_one (F : Submodule ℂ E)
    (hF : Module.rank ℂ F ≤ 1) : does_phase_retrieval (F : Set E) :=
  BanachLattices.does_phase_retrieval_of_rank_le_one (𝕜 := ℂ)
    ComplexVectorLattice.modulus
    (fun a f ↦ Subtype.ext <| by
      simpa only [ComplexVectorLattice.coe_smul, selfAdjoint.val_smul] using
        congrArg (fun x : selfAdjoint E ↦ (x : E))
          (ComplexVectorLattice.modulus_smul a f))
    (fun f ↦ (ComplexVectorLattice.modulus_eq_zero_iff f).mp) F hF

end PhaseRetrieval.BanachLattices.Complex
