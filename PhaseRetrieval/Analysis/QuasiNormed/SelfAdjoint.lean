/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import BanLat.QuasiNormed.Basic
import Mathlib.Algebra.Star.SelfAdjoint

/-!
# Restricted quasi-seminorms on self-adjoint elements

The scope `QuasiNormedSelfAdjoint` equips `selfAdjoint Z` with the restriction of the
ambient norm and its quasi-seminorm laws.
-/

-- *To do:* Remove this file and its containing folder once the corresponding BanLat PRs are merged
-- and PhaseRetrieval updates its BanLat dependency.

namespace QuasiNormedSelfAdjoint

variable {Z : Type*} [AddCommGroup Z] [StarAddMonoid Z] [Norm Z]

/-- Self-adjoint elements inherit the restriction of the ambient norm. -/
scoped instance instNorm : Norm (selfAdjoint Z) :=
  ⟨fun x ↦ ‖(x : Z)‖⟩

/-- The restriction of a quasi-seminorm to self-adjoint elements is a quasi-seminorm. -/
scoped instance instIsQuasiSeminorm [IsQuasiSeminorm Z] : IsQuasiSeminorm (selfAdjoint Z) where
  norm_zero := IsQuasiSeminorm.norm_zero (E := Z)
  norm_nonneg x := IsQuasiSeminorm.norm_nonneg (x : Z)
  norm_neg x := IsQuasiSeminorm.norm_neg (x : Z)
  exists_quasi_triangle_constant :=
    let ⟨K, hK⟩ := IsQuasiSeminorm.exists_quasi_triangle_constant (E := Z)
    ⟨K, hK.1, fun x y ↦ hK.2 (x : Z) (y : Z)⟩

end QuasiNormedSelfAdjoint
