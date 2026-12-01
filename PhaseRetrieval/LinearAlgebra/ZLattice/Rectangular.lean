/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Rectangular lattices in the plane

The rectangular lattice `aℤ × cℤ` in `ℝ²`, given by the basis `(a, 0)`, `(0, c)`, has covolume
`|a * c|`, and a point lies in it exactly when its coordinates are integer multiples of `a` and
`c`.
-/

namespace PhaseRetrieval

/-- The basis `(a, 0)`, `(0, c)` of `ℝ²`, which spans the rectangular lattice `aℤ × cℤ`. -/
noncomputable def rectangularBasis {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).isUnitSMul (w := ![a, c]) fun i ↦ by fin_cases i <;> simp [ha, hc]

/-- The rectangular lattice `aℤ × cℤ` has covolume `|a * c|`. -/
theorem covolume_rectangularBasis {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (rectangularBasis ha hc))) = |a * c| := by
  set B := rectangularBasis ha hc
  have h (i : Fin 2) : ((B.restrictScalars ℤ i : Submodule.span ℤ (Set.range B)) : Fin 2 → ℝ) =
      B i := B.restrictScalars_apply ℤ i
  rw [ZLattice.covolume_eq_det _ (B.restrictScalars ℤ)]
  simp only [Matrix.det_fin_two, Matrix.of_apply, Function.comp_apply, h]
  simp [B, rectangularBasis, Module.Basis.isUnitSMul_apply, abs_mul]

/-- A point lies in the rectangular lattice `aℤ × cℤ` exactly when its coordinates are integer
multiples of `a` and `c`. -/
theorem mem_span_rectangularBasis_iff {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (x : Fin 2 → ℝ) :
    x ∈ Submodule.span ℤ (Set.range (rectangularBasis ha hc)) ↔
      (∃ m : ℤ, x 0 = m * a) ∧ ∃ k : ℤ, x 1 = k * c := by
  have hB (d : Fin 2 → ℤ) : ∑ i, d i • rectangularBasis ha hc i = ![d 0 * a, d 1 * c] := by
    ext i
    fin_cases i <;> simp [rectangularBasis, Module.Basis.isUnitSMul_apply, mul_comm]
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [hB]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨⟨d 0, rfl⟩, ⟨d 1, rfl⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    refine ⟨![m, k], ?_⟩
    ext i
    fin_cases i <;> simp [hm, hk]

end PhaseRetrieval
