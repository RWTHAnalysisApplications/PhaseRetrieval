/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.BanachLattices.Basic
import BanLat.Basic

/-!
# Phase retrieval in real vector lattices

Phase retrieval on subsets of real vector lattices from the ambient lattice modulus,
with basic consequences for linear subspaces. The definitions require neither a norm
nor completeness.
-/

namespace PhaseRetrieval.BanachLattices.Real

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [VectorLattice E]

/-- Equal lattice moduli determine vectors in `s` up to a real scalar of norm one. -/
def does_phase_retrieval (s : Set E) : Prop :=
  BanachLattices.does_phase_retrieval (𝕜 := ℝ) (fun f : E ↦ |f|) s

/-- A subset of a real vector lattice does phase retrieval iff equal lattice moduli
determine its vectors up to sign. -/
theorem does_phase_retrieval_iff (s : Set E) :
    does_phase_retrieval s ↔
      ∀ f ∈ s, ∀ g ∈ s, |f| = |g| → f = g ∨ f = -g := by
  change (∀ f ∈ s, ∀ g ∈ s, |f| = |g| → phase_equivalent (𝕜 := ℝ) f g) ↔ _
  simp only [phase_equivalent_real_iff]

/-- Every real linear subspace spanned by one vector does phase retrieval. -/
theorem does_phase_retrieval_span_singleton (u : E) :
    does_phase_retrieval (Submodule.span ℝ {u} : Set E) :=
  BanachLattices.does_phase_retrieval_span_singleton (𝕜 := ℝ) (fun f : E ↦ |f|)
    (fun a f ↦ by simpa only [Real.norm_eq_abs] using abs_smul' f a)
    (fun f ↦ (abs_eq_zero_iff_zero f).mp) u

/-- The zero subspace does phase retrieval. -/
@[simp] theorem does_phase_retrieval_bot :
    does_phase_retrieval ((⊥ : Submodule ℝ E) : Set E) :=
  BanachLattices.does_phase_retrieval_bot (𝕜 := ℝ) (fun f : E ↦ |f|)

/-- Every real linear subspace of dimension at most one does phase retrieval. -/
theorem does_phase_retrieval_of_rank_le_one (F : Submodule ℝ E)
    (hF : Module.rank ℝ F ≤ 1) : does_phase_retrieval (F : Set E) :=
  BanachLattices.does_phase_retrieval_of_rank_le_one (𝕜 := ℝ) (fun f : E ↦ |f|)
    (fun a f ↦ by simpa only [Real.norm_eq_abs] using abs_smul' f a)
    (fun f ↦ (abs_eq_zero_iff_zero f).mp) F hF

end PhaseRetrieval.BanachLattices.Real
