/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.VectorLattices.Complex.Basic

/-!
# Disjoint vectors and PR in complex vector lattices

Let `F` be a complex linear subspace of a complex vector lattice `Z`.

If `F` does PR, then `F` contains no pair of nonzero disjoint vectors.
These results require neither a norm nor completeness.
-/

namespace PhaseRetrieval.VectorLattices.Complex

open ComplexVectorLattice

/-! ## PR and disjoint vectors -/

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
variable [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]
variable [ComplexVectorLattice Z]

/-- The absolute value of the difference between the moduli of a sum and a difference
is bounded by twice the infimum of the moduli of the two vectors. -/
lemma abs_modulus_add_sub_modulus_sub_le (u v : Z) :
    |(|u + v|_ℂ - |u - v|_ℂ)| ≤ (2 : ℝ) • (|u|_ℂ ⊓ |v|_ℂ) := by
  have hv := abs_modulus_sub_modulus_le (u + v) (u - v)
  have hu := abs_modulus_sub_modulus_le (u + v) (v - u)
  rw [add_sub_sub_cancel, ← two_smul ℂ v, modulus_smul] at hv
  rw [show u + v - (v - u) = (2 : ℂ) • u by module,
    show v - u = -(u - v) by abel, modulus_neg, modulus_smul] at hu
  have hinf := nonneg_smul_inf |u|_ℂ |v|_ℂ 2 (by norm_num)
  simp only [two_smul] at hinf
  have htwo (x : selfAdjoint Z) : (2 : ℝ) • x = x + x := by
    apply Subtype.ext
    simp [selfAdjoint.val_smul, two_smul]
  simpa only [Complex.norm_two, htwo, ← hinf] using le_inf hu hv

/-- For disjoint vectors `u` and `v`, the sum `u + v` and difference `u - v`
have equal moduli. -/
private lemma modulus_add_eq_modulus_sub_of_inf_eq_zero {u v : Z}
    (h : |u|_ℂ ⊓ |v|_ℂ = 0) : |u + v|_ℂ = |u - v|_ℂ :=
  sub_eq_zero.mp ((abs_eq_zero_iff_zero _).mp (le_antisymm
    (by simpa only [h, smul_zero] using abs_modulus_add_sub_modulus_sub_le u v)
    (abs_nonneg _)))

/-- Two nonzero disjoint vectors are linearly independent over `ℂ`. -/
private lemma linearIndependent_of_modulus_inf_modulus_eq_zero {u v : Z}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : |u|_ℂ ⊓ |v|_ℂ = 0) :
    LinearIndependent ℂ ![u, v] := by
  -- Use the scalar action from the real vector lattice structure on `selfAdjoint Z`.
  let _ : SMul ℝ (selfAdjoint Z) :=
    (inferInstance : VectorLattice (selfAdjoint Z)).toModule.toSMul
  let _ : MulAction ℝ (selfAdjoint Z) :=
    (inferInstance : VectorLattice (selfAdjoint Z)).toModule.toMulAction
  refine linearIndependent_fin2.mpr ⟨hv, fun a ha ↦ ?_⟩
  change a • v = u at ha
  have hmod : |a • v|_ℂ = ‖a‖ • |v|_ℂ := by
    simpa only [← Subtype.coe_inj, coe_smul, selfAdjoint.val_smul] using modulus_smul a v
  have hmin : (min ‖a‖ 1) • |v|_ℂ = 0 := by
    simpa only [inf_smul_nonneg _ _ _ (modulus_nonneg v), one_smul,
      ← hmod, ha] using h
  have ha0 : a ≠ 0 := fun ha0 ↦ hu (by simpa [ha0] using ha.symm)
  exact (smul_ne_zero (ne_of_gt (lt_min (norm_pos_iff.mpr ha0) zero_lt_one))
    ((modulus_eq_zero_iff v).not.mpr hv)) hmin

/-- If a complex linear subspace `F ⊆ Z` does PR, then the moduli of any two
nonzero vectors in `F` have nonzero infimum. -/
theorem modulus_inf_modulus_ne_zero_of_does_phase_retrieval
    (F : Submodule ℂ Z) (hF : does_phase_retrieval (F : Set Z))
    {u v : Z} (hu : u ∈ F) (hv : v ∈ F) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    |u|_ℂ ⊓ |v|_ℂ ≠ 0 := by
  intro huv
  obtain ⟨a, _, ha⟩ := (does_phase_retrieval_iff _).mp hF
    (u + v) (F.add_mem hu hv) (u - v) (F.sub_mem hu hv)
    (modulus_add_eq_modulus_sub_of_inf_eq_zero huv)
  have hcoeff := (linearIndependent_of_modulus_inf_modulus_eq_zero hu0 hv0 huv).eq_of_pair
    (s := 1) (t := 1) (s' := a) (t' := -a)
    (by simpa only [one_smul, smul_sub, neg_smul, sub_eq_add_neg, smul_add, smul_neg] using ha)
  norm_num [← hcoeff.1] at hcoeff

end PhaseRetrieval.VectorLattices.Complex
