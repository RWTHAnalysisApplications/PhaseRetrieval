/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.HolderImpliesLipschitz
import PhaseRetrieval.Retrieval.VectorLattices.Complex.OrthogonalReduction

/-!
# Hölder stability implies Lipschitz stability in complex vector lattices

This file states that, over linear subspaces of complex normed vector lattices,
Hölder stable phase retrieval (SPR) at any fixed exponent `0 < γ ≤ 1` implies
Lipschitz-SPR (changing the recovery constant).

The quasi-normed version requires a *uniform Euclidean comparison* on two-dimensional
subspaces: that is, a single constant `D ≥ 1` such that, for every linearly independent
pair `f, g ∈ F`, there is a complex-linear equivalence `e : span ℂ {f, g} → (ℂ², ‖·‖₂)`
satisfying `‖x‖ ≤ ‖e x‖ ≤ D * ‖x‖` for every `x ∈ span ℂ {f, g}`.
-/

namespace PhaseRetrieval.VectorLattices.Complex

variable {Z : Type*}

section QuasiNormedVectorLattice

open scoped QuasiNormedSelfAdjoint

variable [AddCommGroup Z] [Module ℂ Z] [Norm Z] [IsQuasiNorm Z] [instNormSMul : NormSMulClass ℂ Z]
variable [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]
variable [ComplexVectorLattice Z]
variable [instUniformComplete : IsUniformlyCompleteComplexVectorLattice Z]
variable [instSolid : HasSolidQuasiSeminorm (selfAdjoint Z)]

include instNormSMul instUniformComplete instSolid

/-- Let `F` be a complex linear subspace of a complex quasi-normed vector lattice,
with uniform Euclidean comparison factor `D` over all two-dimensional complex subspaces of `F`.
Then `(C, γ)`-Hölder-SPR on `F` implies Lipschitz-SPR on `F` with constant
`D * C ^ (1 / γ) * (√2 * D) ^ ((1 - γ) / γ)`. -/
theorem doesLipschitzSPRWith_of_doesHolderSPRWith_quasiNormed
    (F : Submodule ℂ Z) {C γ D : ℝ} (hD : 1 ≤ D)
    (hCompare : ∀ f ∈ F, ∀ g ∈ F, LinearIndependent ℂ ![f, g] →
      ∃ e : Submodule.span ℂ ({f, g} : Set Z) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2),
        ∀ x : Submodule.span ℂ ({f, g} : Set Z),
          ‖(x : Z)‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ D * ‖(x : Z)‖)
    (h : DoesHolderSPRWith C γ (F : Set Z)) :
    DoesLipschitzSPRWith
      (D * C ^ (1 / γ) * (Real.sqrt 2 * D) ^ ((1 - γ) / γ)) (F : Set Z) := by
  let : QuasiNormedSpace ℂ Z := {}
  exact PhaseRetrieval.hasLipschitzSPROn_of_hasHolderSPROn_quasiNormed_complex
    F (fun f : Z ↦ |f|_ℂ)
    (fun ω hω f _ ↦ by simp only [ComplexVectorLattice.modulus_smul, hω, one_smul])
    (fun f _ g _ r hr hr_half ↦ norm_modulus_sub_modulus_le_of_mixing f g hr hr_half)
    hD hCompare h

/-- In a subspace `F` of a complex quasi-normed vector lattice with uniform Euclidean comparison
factor `D` over all two-dimensional complex subspaces of `F`, `γ`-Hölder-SPR for `0 < γ ≤ 1`
is equivalent to Lipschitz-SPR. -/
theorem doesGammaHolderSPRWith_iff_doesLipschitzSPR_quasiNormed
    (F : Submodule ℂ Z) {γ D : ℝ} (hD : 1 ≤ D)
    (hCompare : ∀ f ∈ F, ∀ g ∈ F, LinearIndependent ℂ ![f, g] →
      ∃ e : Submodule.span ℂ ({f, g} : Set Z) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2),
        ∀ x : Submodule.span ℂ ({f, g} : Set Z),
          ‖(x : Z)‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ D * ‖(x : Z)‖)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    DoesGammaHolderSPRWith γ (F : Set Z) ↔ DoesLipschitzSPR (F : Set Z) := by
  let : QuasiNormedSpace ℂ Z := {}
  exact PhaseRetrieval.exists_hasHolderSPROn_iff_exists_hasLipschitzSPROn_quasiNormed_complex
    F (fun f : Z ↦ |f|_ℂ)
    (fun ω hω f _ ↦ by simp only [ComplexVectorLattice.modulus_smul, hω, one_smul])
    (fun f _ g _ r hr hr_half ↦ norm_modulus_sub_modulus_le_of_mixing f g hr hr_half)
    hD hCompare hγ hγ₁

/-- In a subspace `F` of a complex quasi-normed vector lattice with uniform Euclidean comparison
factor `D` over all two-dimensional complex subspaces of `F`, Hölder-SPR is equivalent
to Lipschitz-SPR. -/
theorem doesHolderSPR_iff_doesLipschitzSPR_quasiNormed
    (F : Submodule ℂ Z) {D : ℝ} (hD : 1 ≤ D)
    (hCompare : ∀ f ∈ F, ∀ g ∈ F, LinearIndependent ℂ ![f, g] →
      ∃ e : Submodule.span ℂ ({f, g} : Set Z) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2),
        ∀ x : Submodule.span ℂ ({f, g} : Set Z),
          ‖(x : Z)‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ D * ‖(x : Z)‖) :
    DoesHolderSPR (F : Set Z) ↔ DoesLipschitzSPR (F : Set Z) := by
  constructor
  · exact fun ⟨C, γ, h⟩ ↦
      (doesGammaHolderSPRWith_iff_doesLipschitzSPR_quasiNormed
        F hD hCompare h.2.1 h.2.2.1).mp ⟨C, h⟩
  · exact fun ⟨C, h⟩ ↦ ⟨C, 1, doesHolderSPRWith_one_iff.mpr h⟩

end QuasiNormedVectorLattice

section NormedVectorLattice

open scoped QuasiNormedSelfAdjoint

variable [NormedAddCommGroup Z] [NormedSpace ℂ Z]
variable [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]
variable [ComplexVectorLattice Z]
variable [instUniformComplete : IsUniformlyCompleteComplexVectorLattice Z]
variable [instSolid : HasSolidQuasiSeminorm (selfAdjoint Z)]

include instUniformComplete instSolid

/-- In a subspace of a complex normed vector lattice, `(C, γ)`-Hölder-SPR
implies Lipschitz-SPR with constant
`√2 * C ^ (1 / γ) * 2 ^ ((1 - γ) / γ)`. -/
theorem doesLipschitzSPRWith_of_doesHolderSPRWith
    (F : Submodule ℂ Z) {C γ : ℝ}
    (h : DoesHolderSPRWith C γ (F : Set Z)) :
    DoesLipschitzSPRWith
      (Real.sqrt 2 * C ^ (1 / γ) * 2 ^ ((1 - γ) / γ)) (F : Set Z) := by
  exact PhaseRetrieval.hasLipschitzSPROn_of_hasHolderSPROn_normed
    F (fun f : Z ↦ |f|_ℂ)
    (fun ω hω f _ ↦ by simp only [ComplexVectorLattice.modulus_smul, hω, one_smul])
    (fun f _ g _ r hr hr_half ↦ norm_modulus_sub_modulus_le_of_mixing f g hr hr_half) h

/-- In a subspace of a complex normed vector lattice, `γ`-Hölder-SPR
for `0 < γ ≤ 1` is equivalent to Lipschitz-SPR. -/
theorem doesGammaHolderSPRWith_iff_doesLipschitzSPR
    (F : Submodule ℂ Z) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    DoesGammaHolderSPRWith γ (F : Set Z) ↔ DoesLipschitzSPR (F : Set Z) := by
  exact doesGammaHolderSPRWith_iff_doesLipschitzSPR_quasiNormed F
    (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))
    (fun f _ g _ hfg ↦
      PhaseRetrieval.exists_euclidean_equiv_span_pair_of_linearIndependent hfg) hγ hγ₁

/-- In a subspace of a complex normed vector lattice,
Hölder-SPR is equivalent to Lipschitz-SPR. -/
theorem doesHolderSPR_iff_doesLipschitzSPR (F : Submodule ℂ Z) :
    DoesHolderSPR (F : Set Z) ↔ DoesLipschitzSPR (F : Set Z) := by
  exact doesHolderSPR_iff_doesLipschitzSPR_quasiNormed F
    (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))
    (fun f _ g _ hfg ↦
      PhaseRetrieval.exists_euclidean_equiv_span_pair_of_linearIndependent hfg)

end NormedVectorLattice

end PhaseRetrieval.VectorLattices.Complex
