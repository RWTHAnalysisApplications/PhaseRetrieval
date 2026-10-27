/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.BanachLattices.Complex.Basic

/-!
# Phase retrieval and disjointness in complex vector lattices

A complex linear subspace with phase retrieval contains no pair of nonzero disjoint vectors.
-/

namespace PhaseRetrieval.BanachLattices.Complex

open ComplexVectorLattice

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable [StarAddMonoid E] [StarModule ℂ E]
variable [Lattice (selfAdjoint E)] [IsOrderedAddMonoid (selfAdjoint E)]
variable [ComplexVectorLattice E]

/-- The absolute difference of the moduli of a sum and a difference is bounded by twice
the infimum of the moduli of the two vectors. -/
lemma abs_modulus_add_sub_modulus_sub_le (u v : E) :
    |modulus (u + v) - modulus (u - v)| ≤ (2 : ℝ) • (modulus u ⊓ modulus v) := by
  have hv := abs_modulus_sub_modulus_le (u + v) (u - v)
  have hu := abs_modulus_sub_modulus_le (u + v) (v - u)
  rw [add_sub_sub_cancel, ← two_smul ℂ v, modulus_smul] at hv
  rw [show u + v - (v - u) = (2 : ℂ) • u by module,
    show v - u = -(u - v) by abel, modulus_neg, modulus_smul] at hu
  have hinf := nonneg_smul_inf (modulus u) (modulus v) 2 (by norm_num)
  simp only [two_smul] at hinf
  have htwo (x : selfAdjoint E) : (2 : ℝ) • x = x + x := by
    apply Subtype.ext
    simp [selfAdjoint.val_smul, two_smul]
  simpa only [Complex.norm_two, htwo, ← hinf] using le_inf hu hv

private lemma linearIndependent_of_modulus_inf_modulus_eq_zero {u v : E}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : modulus u ⊓ modulus v = 0) :
    LinearIndependent ℂ ![u, v] := by
  let _ : SMul ℝ (selfAdjoint E) :=
    (inferInstance : VectorLattice (selfAdjoint E)).toModule.toSMul
  let _ : MulAction ℝ (selfAdjoint E) :=
    (inferInstance : VectorLattice (selfAdjoint E)).toModule.toMulAction
  refine linearIndependent_fin2.mpr ⟨hv, fun a ha ↦ ?_⟩
  change a • v = u at ha
  have hmod : modulus (a • v) = ‖a‖ • modulus v := by
    simpa only [← Subtype.coe_inj, coe_smul, selfAdjoint.val_smul] using modulus_smul a v
  have hmin : (min ‖a‖ 1) • modulus v = 0 := by
    simpa only [inf_smul_nonneg _ _ _ (modulus_nonneg v), one_smul,
      ← hmod, ha] using h
  have ha0 : a ≠ 0 := fun ha0 ↦ hu (by simpa [ha0] using ha.symm)
  exact (smul_ne_zero (ne_of_gt (lt_min (norm_pos_iff.mpr ha0) zero_lt_one))
    ((modulus_eq_zero_iff v).not.mpr hv)) hmin

/-- In a complex subspace with phase retrieval, two nonzero vectors have moduli with
nonzero infimum. -/
theorem modulus_inf_modulus_ne_zero_of_does_phase_retrieval
    (F : Submodule ℂ E) (hF : does_phase_retrieval (F : Set E))
    {u v : E} (hu : u ∈ F) (hv : v ∈ F) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    modulus u ⊓ modulus v ≠ 0 := by
  intro huv
  have hmod : modulus (u + v) = modulus (u - v) := sub_eq_zero.mp
    ((abs_eq_zero_iff_zero _).mp (le_antisymm
      (by simpa only [huv, smul_zero] using abs_modulus_add_sub_modulus_sub_le u v)
      (abs_nonneg _)))
  obtain ⟨a, _, ha⟩ := (does_phase_retrieval_iff _).mp hF
    (u + v) (F.add_mem hu hv) (u - v) (F.sub_mem hu hv) hmod
  have hcoeff := (linearIndependent_of_modulus_inf_modulus_eq_zero hu0 hv0 huv).eq_of_pair
    (s := 1) (t := 1) (s' := a) (t' := -a)
    (by simpa only [one_smul, smul_sub, neg_smul, sub_eq_add_neg, smul_add, smul_neg] using ha)
  norm_num [← hcoeff.1] at hcoeff

end PhaseRetrieval.BanachLattices.Complex
