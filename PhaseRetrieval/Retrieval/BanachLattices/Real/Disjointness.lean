/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.BanachLattices.Real.Basic
import BanLat.LLexpr

/-!
# Phase retrieval and disjointness in real vector lattices

Phase retrieval on a real linear subspace is characterized by the absence
of two nonzero disjoint vectors in that subspace.
-/

namespace PhaseRetrieval.BanachLattices.Real

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [VectorLattice E]

private lemma real_abs_abs_add_sub_abs_sub (a b : ℝ) :
    |(|a + b| - |a - b|)| = 2 * min |a| |b| := by
  simp only [abs, max_def, min_def]
  split_ifs <;> linarith

/-- The absolute difference of the moduli of a sum and a difference equals twice the
infimum of the moduli of the two vectors. -/
lemma abs_abs_add_sub_abs_sub (u v : E) :
    |(|u + v| - |u - v|)| = (2 : ℝ) • (|u| ⊓ |v|) := by
  let absExpr (e : LLexpr 2) : LLexpr 2 := .sup e (.smul (-1) e)
  let lhs := absExpr (.add (absExpr (.add (.var 0) (.var 1)))
    (.smul (-1) (absExpr (.add (.var 0) (.smul (-1) (.var 1))))))
  let rhs : LLexpr 2 := .smul 2 (.inf (absExpr (.var 0)) (absExpr (.var 1)))
  have hreal : LLexpr.Vanishes ℝ (.add lhs (.smul (-1) rhs)) := by
    intro r
    simpa [lhs, rhs, absExpr, LLexpr.eval, abs, sub_eq_add_neg] using
      sub_eq_zero.mpr (real_abs_abs_add_sub_abs_sub (r 0) (r 1))
  have h := LLexpr.eval_eq_of_vanishes_real ![u, v] lhs rhs hreal
  simpa [lhs, rhs, absExpr, LLexpr.eval, abs, sub_eq_add_neg,
    add_assoc, add_comm, add_left_comm] using h

private lemma abs_add_eq_abs_sub_iff (u v : E) :
    |u + v| = |u - v| ↔ |u| ⊓ |v| = 0 := by
  rw [← sub_eq_zero, ← abs_eq_zero_iff_zero, abs_abs_add_sub_abs_sub, smul_eq_zero]
  norm_num

private lemma eq_zero_of_add_eq_sub (u v : E) (h : u + v = u - v) : v = 0 := by
  have hzero : (2 : ℝ) • v = 0 := by
    calc
      (2 : ℝ) • v = (u + v) - (u - v) := by rw [two_smul, add_sub_sub_cancel]
      _ = 0 := sub_eq_zero.mpr h
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

private lemma inf_abs_add_sub_eq_zero_of_abs_eq (u v : E) (h : |u| = |v|) :
    |u + v| ⊓ |u - v| = 0 := by
  apply (abs_add_eq_abs_sub_iff (u + v) (u - v)).mp
  rw [add_add_sub_cancel, add_sub_sub_cancel, ← two_smul ℝ u, ← two_smul ℝ v,
    abs_smul', abs_smul', h]

/-- A real linear subspace does phase retrieval iff the moduli of any two
nonzero vectors in it have nonzero infimum. -/
theorem does_phase_retrieval_iff_abs_inf_abs_ne_zero
    (F : Submodule ℝ E) :
    does_phase_retrieval (F : Set E) ↔
      ∀ u ∈ F, ∀ v ∈ F,
        u ≠ 0 → v ≠ 0 → |u| ⊓ |v| ≠ 0 := by
  rw [does_phase_retrieval_iff]
  constructor
  · intro h u hu v hv hu0 hv0 huv
    have heq := (abs_add_eq_abs_sub_iff u v).mpr huv
    rcases h (u + v) (F.add_mem hu hv) (u - v) (F.sub_mem hu hv) heq with hsame | hneg
    · exact hv0 (eq_zero_of_add_eq_sub u v hsame)
    · exact hu0 (eq_zero_of_add_eq_sub v u (by simpa only [add_comm, neg_sub] using hneg))
  · intro h f hf g hg hfg
    by_contra! hne
    apply h (f + g) (F.add_mem hf hg) (f - g) (F.sub_mem hf hg) ?_ ?_
      (inf_abs_add_sub_eq_zero_of_abs_eq f g hfg)
    · simpa only [ne_eq, add_eq_zero_iff_eq_neg] using hne.2
    · exact sub_ne_zero.mpr hne.1

end PhaseRetrieval.BanachLattices.Real
