/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.HolderImpliesLipschitz
import PhaseRetrieval.Retrieval.VectorLattices.Real.OrthogonalReduction

/-!
# Hölder stability implies Lipschitz stability in real vector lattices

This file shows that, over linear subspaces of real normed and quasi-normed
vector lattices, Hölder stable phase retrieval (SPR) at any fixed exponent
`0 < γ ≤ 1` implies Lipschitz-SPR (changing the recovery constant).
-/

namespace PhaseRetrieval.VectorLattices.Real

variable {E : Type*}

section QuasiNormedVectorLattice

variable [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [Norm E] [IsQuasiNorm E] [QuasiNormedVectorLattice E]

/-- In a real quasi-normed vector lattice with quasi-triangle constant `K`,
`(C, γ)`-Hölder-SPR on a linear subspace implies Lipschitz-SPR with constant
`C ^ (1 / γ) * (2 * K) ^ ((1 - γ) / γ)`. -/
theorem does_lipschitz_SPR_with_of_does_holder_SPR_with_quasiNormed
    (F : Submodule ℝ E) {C γ K : ℝ} (hK : IsQuasiTriangleConstant E K)
    (h : does_holder_SPR_with C γ (F : Set E)) :
    does_lipschitz_SPR_with
      (C ^ (1 / γ) * (2 * K) ^ ((1 - γ) / γ)) (F : Set E) := by
  let : QuasiNormedSpace ℝ E := {}
  exact PhaseRetrieval.has_lipschitz_SPR_on_of_has_holder_SPR_on_quasiNormed_real
    F (fun f : E ↦ |f|) hK
    (fun ω hω f _ ↦ by simp only [abs_smul', ← Real.norm_eq_abs, hω, one_smul])
    (fun f _ g _ r hr hr_half ↦ norm_abs_sub_abs_le_of_mixing f g hr hr_half) h

/-- In a real quasi-normed vector lattice, `γ`-Hölder-SPR for `0 < γ ≤ 1`
is equivalent to Lipschitz-SPR on linear subspaces, allowing different recovery constants. -/
theorem does_gamma_holder_SPR_with_iff_does_lipschitz_SPR
    (F : Submodule ℝ E) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    does_gamma_holder_SPR_with γ (F : Set E) ↔ does_lipschitz_SPR (F : Set E) := by
  let : QuasiNormedSpace ℝ E := {}
  exact PhaseRetrieval.exists_has_holder_SPR_on_iff_exists_has_lipschitz_SPR_on_quasiNormed_real
    F (fun f : E ↦ |f|)
    (fun ω hω f _ ↦ by simp only [abs_smul', ← Real.norm_eq_abs, hω, one_smul])
    (fun f _ g _ r hr hr_half ↦ norm_abs_sub_abs_le_of_mixing f g hr hr_half) hγ hγ₁

/-- In a real quasi-normed vector lattice, Hölder-SPR is equivalent to Lipschitz-SPR
on linear subspaces, allowing different recovery constants. -/
theorem does_holder_SPR_iff_does_lipschitz_SPR (F : Submodule ℝ E) :
    does_holder_SPR (F : Set E) ↔ does_lipschitz_SPR (F : Set E) := by
  constructor
  · exact fun ⟨C, γ, h⟩ ↦
      (does_gamma_holder_SPR_with_iff_does_lipschitz_SPR F h.2.1 h.2.2.1).mp ⟨C, h⟩
  · exact fun ⟨C, h⟩ ↦ ⟨C, 1, does_holder_SPR_with_one_iff.mpr h⟩

end QuasiNormedVectorLattice

section NormedVectorLattice

variable [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [NormedVectorLattice E]

/-- In a real normed vector lattice, `(C, γ)`-Hölder-SPR on a linear subspace
implies Lipschitz-SPR with constant `C ^ (1 / γ) * 2 ^ ((1 - γ) / γ)`. -/
theorem does_lipschitz_SPR_with_of_does_holder_SPR_with
    (F : Submodule ℝ E) {C γ : ℝ}
    (h : does_holder_SPR_with C γ (F : Set E)) :
    does_lipschitz_SPR_with
      (C ^ (1 / γ) * 2 ^ ((1 - γ) / γ)) (F : Set E) := by
  exact PhaseRetrieval.has_lipschitz_SPR_on_of_has_holder_SPR_on_normed_real
    F (fun f : E ↦ |f|)
    (fun ω hω f _ ↦ by simp only [abs_smul', ← Real.norm_eq_abs, hω, one_smul])
    (fun f _ g _ r hr hr_half ↦ norm_abs_sub_abs_le_of_mixing f g hr hr_half) h

end NormedVectorLattice

section L2

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- In real `L²(μ)`, `(C, γ)`-Hölder-SPR on a linear subspace implies
Lipschitz-SPR with constant `C ^ (1 / γ) * √2 ^ ((1 - γ) / γ)`. -/
theorem does_lipschitz_SPR_with_of_does_holder_SPR_with_L2
    (F : Submodule ℝ (Lp ℝ 2 μ)) {C γ : ℝ}
    (h : does_holder_SPR_with C γ (F : Set (Lp ℝ 2 μ))) :
    does_lipschitz_SPR_with
      (C ^ (1 / γ) * Real.sqrt 2 ^ ((1 - γ) / γ)) (F : Set (Lp ℝ 2 μ)) := by
  exact PhaseRetrieval.has_lipschitz_SPR_on_of_has_holder_SPR_on_innerProduct
    F (fun f : Lp ℝ 2 μ ↦ |f|)
    (fun ω hω f _ ↦ by simp only [abs_smul', ← Real.norm_eq_abs, hω, one_smul])
    (fun f _ g _ r hr hr_half ↦ norm_abs_sub_abs_le_of_mixing f g hr hr_half) h

end L2

end PhaseRetrieval.VectorLattices.Real
