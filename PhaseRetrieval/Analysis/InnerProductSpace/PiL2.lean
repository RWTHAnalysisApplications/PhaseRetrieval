/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Inner products on Euclidean spaces in coordinates

The inner product on the two-dimensional Euclidean space `𝕜²` written out in coordinates.
-/

open scoped InnerProductSpace ComplexConjugate

namespace PhaseRetrieval

/-- The inner product on `𝕜²` in coordinates. -/
theorem inner_euclideanSpace_fin_two {𝕜 : Type*} [RCLike 𝕜] (x y : EuclideanSpace 𝕜 (Fin 2)) :
    ⟪x, y⟫_𝕜 = conj (x 0) * y 0 + conj (x 1) * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

end PhaseRetrieval
