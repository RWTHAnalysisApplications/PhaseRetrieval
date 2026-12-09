/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Topology of linearly independent families

In a finite-dimensional inner product space, linearly independent families with at most as many
vectors as the dimension are dense. The same holds for families that are linearly independent
on a fixed finite set of indices, and these sets are moreover open.
-/

namespace PhaseRetrieval

variable {𝕜 H I : Type*}
variable [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

-- Finite dimensionality is not needed for the proof, as `Module.finrank` is zero otherwise. It is
-- kept here and below to make explicit that the statements concern finite-dimensional spaces.
@[nolint unusedArguments]
private lemma dense_compl_span_of_linearIndependent [FiniteDimensional 𝕜 H]
    {n : ℕ} {v : Fin n → H} (hv : LinearIndependent 𝕜 v)
    (h_dim : n < Module.finrank 𝕜 H) :
    Dense (Submodule.span 𝕜 (Set.range v) : Set H)ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  apply Set.not_nonempty_iff_eq_empty.mp
  intro h
  have h_card := finrank_span_eq_card hv
  rw [Submodule.eq_top_of_nonempty_interior' _ h, finrank_top, Fintype.card_fin] at h_card
  omega

private lemma exists_linearIndependent_fin_near [FiniteDimensional 𝕜 H]
    {n : ℕ} (h_dim : n ≤ Module.finrank 𝕜 H) (v : Fin n → H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin n → H, LinearIndependent 𝕜 w ∧ ∀ i, dist (v i) (w i) < ε := by
  induction n with
  | zero => exact ⟨v, linearIndependent_empty_type, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨w, hw, h_dist⟩ := ih (Nat.le_of_succ_le h_dim) (Fin.tail v)
    obtain ⟨x, hx, hx_dist⟩ :=
      (dense_compl_span_of_linearIndependent hw (Nat.lt_of_succ_le h_dim)).exists_dist_lt (v 0) hε
    refine ⟨Fin.cons x w, hw.finCons hx, ?_⟩
    exact Fin.forall_fin_succ.mpr ⟨hx_dist, h_dist⟩

/-- Linearly independent families are dense when their cardinality does not exceed
the dimension of the space. -/
theorem dense_setOf_linearIndependent
    [FiniteDimensional 𝕜 H] [Fintype I]
    (h_card : Fintype.card I ≤ Module.finrank 𝕜 H) :
    Dense {Φ : I → H | LinearIndependent 𝕜 Φ} := by
  intro Φ
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨v, hv, h_dist⟩ :=
    exists_linearIndependent_fin_near h_card (Φ ∘ (Fintype.equivFin I).symm) hε
  refine ⟨v ∘ Fintype.equivFin I, hv.comp _ (Fintype.equivFin I).injective,
    (dist_pi_lt_iff hε).mpr ?_⟩
  intro i
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h_dist (Fintype.equivFin I i)

/-- For a finite set `S` of indices with at most as many elements as the dimension of the
space, the families that are linearly independent on `S` are dense. -/
theorem dense_setOf_linearIndependent_restrict [FiniteDimensional 𝕜 H]
    (S : Finset I) (hS : S.card ≤ Module.finrank 𝕜 H) :
    Dense {Φ : I → H | LinearIndependent 𝕜 (fun n : S ↦ Φ n)} := by
  classical
  intro Φ
  -- Extend a family on `S` by `Φ` outside of `S`.
  let e : (S → H) → I → H := fun w i ↦ if h : i ∈ S then w ⟨i, h⟩ else Φ i
  have he : Continuous e := continuous_pi fun i ↦ by
    by_cases h : i ∈ S
    · simpa only [e, h, ↓reduceDIte] using continuous_apply _
    · simpa only [e, h, ↓reduceDIte] using continuous_const
  have hΦ : e (fun n : S ↦ Φ n) = Φ := funext fun i ↦ by by_cases h : i ∈ S <;> simp [e, h]
  rw [← hΦ]
  refine map_mem_closure he (dense_setOf_linearIndependent (by simpa using hS) _) ?_
  intro w hw
  simpa [e] using hw

/-- For a finite set `S` of indices, the families that are linearly independent on `S` form an
open set. -/
theorem isOpen_setOf_linearIndependent_restrict (S : Finset I) :
    IsOpen {Φ : I → H | LinearIndependent 𝕜 (fun n : S ↦ Φ n)} :=
  (isOpen_setOfPred_linearIndependent (ι := S)).preimage
    (f := fun (Φ : I → H) (n : S) ↦ Φ n) (continuous_pi fun n ↦ continuous_apply (n : I))

end PhaseRetrieval
