/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.OrthogonalReduction
import PhaseRetrieval.Retrieval.VectorLattices.Real.Stability
import BanLat.FunctionalCalculus
import BanLat.Examples.Lp.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Orthogonal reduction in real vector lattices

Given vectors `f, g` and a real parameter `0 ≤ r ≤ 1 / 2`, the transformation
replaces `(f, g) ↦ (f - r • (f + g), g - r • (f + g))`, which we refer to as
*simultaneous mixing*, does not increase the discrepancy `‖|f| - |g|‖`.

This allows Lipschitz stable phase retrieval (SPR) to be tested on orthogonal pairs
in real `L²(μ)`. We then extend this reduction to separated pairs in normed and
quasi-normed vector lattices, preserving the recovery constant.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.VectorLattices.Real

variable {E : Type*}

section Mixing

private lemma real_abs_abs_sub_abs_le_of_mixing (a b r : ℝ)
    (hr : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    |(|a - r * (a + b)| - |b - r * (a + b)|)| ≤ |(|a| - |b|)| := by
  simp only [abs, max_def]
  split_ifs <;> nlinarith

variable [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [VectorLattice E]

/-- Simultaneous mixing with `0 ≤ r ≤ 1 / 2` does not increase the lattice
absolute value of the difference between absolute values. -/
theorem abs_abs_sub_abs_le_of_mixing (f g : E) {r : ℝ}
    (hr : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    |(|f - r • (f + g)| - |g - r • (f + g)|)| ≤ |(|f| - |g|)| := by
  let p : latticeLinearFunctions 2 := LatticeLinearFunction.coordinate 0
  let q : latticeLinearFunctions 2 := LatticeLinearFunction.coordinate 1
  have h : |(|p - r • (p + q)| - |q - r • (p + q)|)| ≤ |(|p| - |q|)| :=
    fun x ↦ real_abs_abs_sub_abs_le_of_mixing (x 0) (x 1) r hr hr_half
  simpa [VecLatHom.map_abs, map_sub, map_smul, map_add, p, q] using
    (LatticeLinearFunction.functionalCalculus ![f, g]).monotone h

variable [Norm E] [IsQuasiSeminorm E] [HasSolidQuasiSeminorm E]

/-- For a solid quasi-seminorm, simultaneous mixing with `0 ≤ r ≤ 1 / 2`
does not increase the discrepancy between lattice absolute values. -/
theorem norm_abs_sub_abs_le_of_mixing (f g : E) {r : ℝ}
    (hr : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    ‖|f - r • (f + g)| - |g - r • (f + g)|‖ ≤ ‖|f| - |g|‖ := by
  exact HasSolidQuasiSeminorm.norm_le_norm_of_abs_le_abs
    (abs_abs_sub_abs_le_of_mixing f g hr hr_half)

end Mixing

section L2

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Every pair in real `L²(μ)` admits orthogonal replacements in its span with the
same phase distance and no greater discrepancy between lattice absolute values. -/
theorem exists_orthogonal_pair (f g : Lp ℝ 2 μ) :
    ∃ u ∈ Submodule.span ℝ ({f, g} : Set (Lp ℝ 2 μ)),
      ∃ v ∈ Submodule.span ℝ ({f, g} : Set (Lp ℝ 2 μ)),
        ⟪u, v⟫_ℝ = 0 ∧
        min_{‖ω : ℝ‖ = 1} ‖u - ω • v‖ = min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ ∧
        ‖|u| - |v|‖ ≤ ‖|f| - |g|‖ := by
  exact PhaseRetrieval.exists_orthogonal_pair (𝕜 := ℝ) (⊤ : Submodule ℝ (Lp ℝ 2 μ))
    (fun f : Lp ℝ 2 μ ↦ |f|)
    (fun ω hω f _ ↦ by simp only [abs_smul', ← Real.norm_eq_abs, hω, one_smul])
    (fun f _ g _ r hr hr_half ↦ norm_abs_sub_abs_le_of_mixing f g hr hr_half)
    Submodule.mem_top Submodule.mem_top

/-- In real `L²(μ)`, `C`-Lipschitz-SPR can be tested on orthogonal pairs. -/
theorem does_lipschitz_SPR_with_iff_orthogonal
    (F : Submodule ℝ (Lp ℝ 2 μ)) (C : ℝ) :
    does_lipschitz_SPR_with C (F : Set (Lp ℝ 2 μ)) ↔
      0 < C ∧ ∀ f ∈ F, ∀ g ∈ F, ⟪f, g⟫_ℝ = 0 →
        min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f| - |g|‖ := by
  exact PhaseRetrieval.has_lipschitz_SPR_on_iff_orthogonal (𝕜 := ℝ)
    F (fun f : Lp ℝ 2 μ ↦ |f|)
    (fun ω hω f _ ↦ by simp only [abs_smul', ← Real.norm_eq_abs, hω, one_smul])
    (fun f _ g _ r hr hr_half ↦ norm_abs_sub_abs_le_of_mixing f g hr hr_half) C

end L2

section QuasiNormedVectorLattice

variable [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [Norm E] [IsQuasiNorm E] [QuasiNormedVectorLattice E]

/-- In a real quasi-normed vector lattice with quasi-triangle constant `K`, `C`-Lipschitz-SPR
can be tested on pairs with phase distance at least `(1 / D) * √(‖f‖ ^ 2 + ‖g‖ ^ 2)`,
provided `√2 * K ≤ D`. -/
theorem does_lipschitz_SPR_with_iff_almost_orthogonal_quasiNormed
    (F : Submodule ℝ E) (C : ℝ) {K D : ℝ}
    (hK : IsQuasiTriangleConstant E K) (hD : Real.sqrt 2 * K ≤ D) :
    does_lipschitz_SPR_with C (F : Set E) ↔
      0 < C ∧ ∀ f ∈ F, ∀ g ∈ F,
        (1 / D) * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) ≤
          min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ →
        min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f| - |g|‖ := by
  let : QuasiNormedSpace ℝ E := {}
  constructor
  · exact fun h ↦ ⟨h.1, fun f hf g hg _ ↦ h.2 f hf g hg⟩
  · rintro ⟨hC, horth⟩
    exact PhaseRetrieval.has_lipschitz_SPR_on_of_almost_orthogonal_real hK
      F (fun f : E ↦ |f|)
      (fun ω hω f _ ↦ by simp only [abs_smul', ← Real.norm_eq_abs, hω, one_smul])
      (fun f _ g _ r hr hr_half ↦ norm_abs_sub_abs_le_of_mixing f g hr hr_half)
      hD hC horth

end QuasiNormedVectorLattice

section NormedVectorLattice

variable [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [NormedVectorLattice E]

/-- In a real normed vector lattice, `C`-Lipschitz-SPR can be tested on pairs
with phase distance at least `(1 / √2) * √(‖f‖ ^ 2 + ‖g‖ ^ 2)`. -/
theorem does_lipschitz_SPR_with_iff_almost_orthogonal
    (F : Submodule ℝ E) (C : ℝ) :
    does_lipschitz_SPR_with C (F : Set E) ↔
      0 < C ∧ ∀ f ∈ F, ∀ g ∈ F,
        (1 / Real.sqrt 2) * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) ≤
          min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ →
        min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f| - |g|‖ := by
  constructor
  · exact fun h ↦ ⟨h.1, fun f hf g hg _ ↦ h.2 f hf g hg⟩
  · rintro ⟨hC, horth⟩
    exact PhaseRetrieval.has_lipschitz_SPR_on_of_almost_orthogonal_normed_real
      F (fun f : E ↦ |f|)
      (fun ω hω f _ ↦ by simp only [abs_smul', ← Real.norm_eq_abs, hω, one_smul])
      (fun f _ g _ r hr hr_half ↦ norm_abs_sub_abs_le_of_mixing f g hr hr_half)
      hC horth

end NormedVectorLattice
end PhaseRetrieval.VectorLattices.Real
