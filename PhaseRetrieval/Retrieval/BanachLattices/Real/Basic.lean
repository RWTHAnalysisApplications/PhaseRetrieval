/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Core.Basic
import BanLat.Basic

/-!
# Phase retrieval in real vector lattices

Phase retrieval on linear subspaces of a real vector lattice from the ambient lattice modulus.
The definitions require neither a norm nor completeness.
-/

namespace PhaseRetrieval.BanachLattices.Real

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [VectorLattice E]

/-- A linear subspace does phase retrieval if equal lattice moduli determine its vectors
up to a real scalar of norm one. -/
def does_phase_retrieval (F : Submodule ℝ E) : Prop :=
  is_phase_retrievable_on (𝕜 := ℝ) (fun f : E ↦ |f|) (F : Set E)

/-- A real linear subspace does phase retrieval iff equal lattice moduli
determine its vectors up to sign. -/
theorem does_phase_retrieval_iff (F : Submodule ℝ E) :
    does_phase_retrieval F ↔
      ∀ f ∈ F, ∀ g ∈ F, |f| = |g| → f = g ∨ f = -g := by
  change (∀ f ∈ F, ∀ g ∈ F, |f| = |g| → phase_equivalent (𝕜 := ℝ) f g) ↔ _
  simp only [phase_equivalent_real_iff]

/-- Every linear subspace of a phase retrievable subspace does phase retrieval. -/
theorem does_phase_retrieval_of_le {F G : Submodule ℝ E} (hFG : F ≤ G)
    (hG : does_phase_retrieval G) : does_phase_retrieval F :=
  is_retrievable_on_of_subset hFG hG

/-- Every real linear subspace spanned by one vector does phase retrieval. -/
theorem does_phase_retrieval_span_singleton (u : E) :
    does_phase_retrieval (Submodule.span ℝ {u}) := by
  rw [does_phase_retrieval_iff]
  intro f hf g hg hfg
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hg
  by_cases hu : u = 0
  · simp [hu]
  have huabs : |u| ≠ 0 := mt (abs_eq_zero_iff_zero u).mp hu
  have hab : |a| = |b| := (smul_left_inj huabs).mp (by
    simpa only [abs_smul'] using hfg)
  exact (abs_eq_abs.mp hab).imp
    (fun h ↦ congrArg (fun c : ℝ ↦ c • u) h)
    (fun h ↦ by rw [h, neg_smul])

/-- The zero subspace does phase retrieval. -/
@[simp] theorem does_phase_retrieval_bot :
    does_phase_retrieval (⊥ : Submodule ℝ E) := by
  simpa only [Submodule.span_zero_singleton] using
    does_phase_retrieval_span_singleton (0 : E)

/-- Every real linear subspace of dimension at most one does phase retrieval. -/
theorem does_phase_retrieval_of_rank_le_one (F : Submodule ℝ E)
    (hF : Module.rank ℝ F ≤ 1) : does_phase_retrieval F := by
  obtain ⟨u, _, hu⟩ := (rank_submodule_le_one_iff F).mp hF
  exact does_phase_retrieval_of_le hu (does_phase_retrieval_span_singleton u)

end PhaseRetrieval.BanachLattices.Real
