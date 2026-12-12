/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.OrthogonalReduction
import PhaseRetrieval.Retrieval.VectorLattices.Complex.Stability
import BanLat.QuasiNormed.Lattice
import BanLat.ComplexBanachLattice.FunctionalCalculus

/-!
# Orthogonal reduction in complex vector lattices

Given vectors `f, g` and a real parameter `0 ≤ r ≤ 1 / 2`, the transformation
replaces `(f, g) ↦ (f - r • (f + g), g - r • (f + g))`, which we refer to as
*simultaneous mixing* does not increase the discrepancy `‖|f| - |g|‖`.

This allows Lipschitz stable phase retrieval (SPR) to be tested on separated pairs,
with a factor `√2` in the normed setting and a Euclidean comparison factor in the
quasi-normed setting.
-/

namespace PhaseRetrieval.VectorLattices.Complex

variable {Z : Type*}

section Mixing

private lemma abs_sub_le_of_sq_sub_eq {u v a b t : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hsum : t * (a + b) ≤ u + v) (hsq : u ^ 2 - v ^ 2 = t * (a ^ 2 - b ^ 2)) :
    |u - v| ≤ |a - b| := by
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0]
  · apply le_of_mul_le_mul_right (a := u + v) ?_
      (lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm huv))
    calc
      |u - v| * (u + v) = |(u - v) * (u + v)| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg hu hv)]
      _ = |t * (a - b) * (a + b)| := congrArg abs (by nlinarith only [hsq])
      _ = |a - b| * (t * (a + b)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg (add_nonneg ha hb)]
        ring
      _ ≤ |a - b| * (u + v) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

private lemma mul_norm_le_of_mixing (a b : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    (1 - 2 * r) * ‖a‖ ≤
      (1 - r) * ‖a - (r : ℂ) * (a + b)‖ + r * ‖b - (r : ℂ) * (a + b)‖ := by
  have heq : ((1 - 2 * r : ℝ) : ℂ) * a =
      ((1 - r : ℝ) : ℂ) * (a - (r : ℂ) * (a + b)) +
        (r : ℂ) * (b - (r : ℂ) * (a + b)) := by push_cast; ring
  simpa only [← heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, abs_of_nonneg (show 0 ≤ 1 - r by linarith),
    abs_of_nonneg (show 0 ≤ 1 - 2 * r by linarith)] using
    norm_add_le (((1 - r : ℝ) : ℂ) * (a - (r : ℂ) * (a + b)))
      ((r : ℂ) * (b - (r : ℂ) * (a + b)))

private lemma complex_abs_norm_sub_norm_le_of_mixing (a b : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    |‖a - (r : ℂ) * (a + b)‖ - ‖b - (r : ℂ) * (a + b)‖| ≤ |‖a‖ - ‖b‖| := by
  refine abs_sub_le_of_sq_sub_eq (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (by linarith : 0 ≤ 1 - 2 * r) ?_ ?_
  · have ha := mul_norm_le_of_mixing a b r hr hr_half
    have hb := mul_norm_le_of_mixing b a r hr hr_half
    rw [add_comm b a] at hb
    nlinarith only [ha, hb]
  · simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring

open scoped QuasiNormedSelfAdjoint

variable [AddCommGroup Z] [Module ℂ Z] [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]
variable [ComplexVectorLattice Z] [IsUniformlyCompleteComplexVectorLattice Z]

/-- Simultaneous mixing with `0 ≤ r ≤ 1 / 2` does not increase the lattice
absolute value of the difference between moduli. -/
theorem abs_modulus_sub_modulus_le_of_mixing (f g : Z) {r : ℝ}
    (hr : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    |(|f - (r : ℂ) • (f + g)|_ℂ - |g - (r : ℂ) • (f + g)|_ℂ)| ≤
      |(|f|_ℂ - |g|_ℂ)| := by
  have hcoords :
      let p : complexLatticeLinearFunctions 2 := ComplexLatticeLinearFunction.coordinate 0
      let q : complexLatticeLinearFunctions 2 := ComplexLatticeLinearFunction.coordinate 1
      |(|p - (r : ℂ) • (p + q)|_ℂ - |q - (r : ℂ) • (p + q)|_ℂ)| ≤
        |(|p|_ℂ - |q|_ℂ)| := by
    let j := (complexLatticeLinearFunctions 2).subtype
    have hmod (z : complexLatticeLinearFunctions 2) :
        j.toSelfAdjointVecLatHom |z|_ℂ = |j z|_ℂ := Subtype.ext (j.map_modulus z)
    apply j.toSelfAdjointVecLatHom.le_of_map_le
      (fun x y h ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : selfAdjoint C(Fin 2 → ℂ, ℂ) ↦ z.val) h)))
    simp only [VecLatHom.map_abs, map_sub, hmod]
    let e : VecLatEquiv (selfAdjoint C(Fin 2 → ℂ, ℂ)) C(Fin 2 → ℂ, ℝ) :=
      { toLinearEquiv := ContinuousMap.selfAdjointRealLinearEquiv
        map_sup' := fun _ _ ↦ rfl
        map_inf' := fun _ _ ↦ rfl }
    apply e.toOrderIso.le_iff_le.mp
    change e.toVecLatHom _ ≤ e.toVecLatHom _
    simp only [VecLatHom.map_abs, map_sub]
    have hemod (f : C(Fin 2 → ℂ, ℂ)) (x : Fin 2 → ℂ) :
        (e.toVecLatHom |f|_ℂ) x = ‖f x‖ := by
      change ((|f|_ℂ : C(Fin 2 → ℂ, ℂ)) x).re = _
      rw [ContinuousMap.modulus_apply, Complex.ofReal_re]
    change ∀ x : Fin 2 → ℂ, _
    intro x
    simpa [hemod, map_smul, map_add, mul_add, j,
      ComplexLatticeLinearFunction.coordinate, continuousComplexCoordinate]
      using complex_abs_norm_sub_norm_le_of_mixing (x 0) (x 1) r hr hr_half
  let T := ComplexLatticeLinearFunction.functionalCalculus ![f, g]
  have hmod (z : complexLatticeLinearFunctions 2) :
      T.toSelfAdjointVecLatHom |z|_ℂ = |T z|_ℂ := Subtype.ext (T.map_modulus z)
  have h := T.toSelfAdjointVecLatHom.monotone hcoords
  simpa only [VecLatHom.map_abs, map_sub, hmod, map_smul, map_add, T,
    ComplexLatticeLinearFunction.functionalCalculus_coordinate,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h

variable [Norm Z] [IsQuasiSeminorm Z] [HasSolidQuasiSeminorm (selfAdjoint Z)]

/-- For a solid quasi-seminorm on the self-adjoint part, simultaneous mixing with
`0 ≤ r ≤ 1 / 2` does not increase the discrepancy between lattice moduli. -/
theorem norm_modulus_sub_modulus_le_of_mixing (f g : Z) {r : ℝ}
    (hr : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    ‖|f - (r : ℂ) • (f + g)|_ℂ - |g - (r : ℂ) • (f + g)|_ℂ‖ ≤
      ‖|f|_ℂ - |g|_ℂ‖ := by
  exact HasSolidQuasiSeminorm.norm_le_norm_of_abs_le_abs
    (abs_modulus_sub_modulus_le_of_mixing f g hr hr_half)

end Mixing

section QuasiNormedVectorLattice

open scoped QuasiNormedSelfAdjoint

variable [AddCommGroup Z] [Module ℂ Z] [Norm Z] [IsQuasiNorm Z] [NormSMulClass ℂ Z]
variable [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]
variable [ComplexVectorLattice Z] [IsUniformlyCompleteComplexVectorLattice Z]
variable [HasSolidQuasiSeminorm (selfAdjoint Z)]

/-- In a complex quasi-normed vector lattice, under Euclidean comparison with factor `D`,
a `C`-Lipschitz-SPR estimate on pairs with phase distance at least
`(1 / D) * √(‖f‖ ^ 2 + ‖g‖ ^ 2)` gives Lipschitz-SPR with constant `D * C`. -/
theorem does_lipschitz_SPR_with_of_almost_orthogonal_quasiNormed
    (F : Submodule ℂ Z) {C D : ℝ} (hD : 1 ≤ D) (hC : 0 < C)
    (hCompare : ∀ f ∈ F, ∀ g ∈ F, LinearIndependent ℂ ![f, g] →
      ∃ e : Submodule.span ℂ ({f, g} : Set Z) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2),
        ∀ x : Submodule.span ℂ ({f, g} : Set Z),
          ‖(x : Z)‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ D * ‖(x : Z)‖)
    (horth : ∀ f ∈ F, ∀ g ∈ F,
      (1 / D) * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) ≤
        inf_{‖ω : ℂ‖ = 1} ‖f - ω • g‖ →
      inf_{‖ω : ℂ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f|_ℂ - |g|_ℂ‖) :
    does_lipschitz_SPR_with (D * C) (F : Set Z) := by
  let : QuasiNormedSpace ℂ Z := {}
  exact PhaseRetrieval.has_lipschitz_SPR_on_of_almost_orthogonal_complex
    F (fun f : Z ↦ |f|_ℂ)
    (fun ω hω f _ ↦ by rw [ComplexVectorLattice.modulus_smul, hω, one_smul])
    (fun f _ g _ r hr hr_half ↦ norm_modulus_sub_modulus_le_of_mixing f g hr hr_half)
    hD hC hCompare horth

end QuasiNormedVectorLattice

section NormedVectorLattice

open scoped QuasiNormedSelfAdjoint

variable [NormedAddCommGroup Z] [NormedSpace ℂ Z]
variable [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]
variable [ComplexVectorLattice Z] [IsUniformlyCompleteComplexVectorLattice Z]
variable [HasSolidQuasiSeminorm (selfAdjoint Z)]

/-- In a complex normed vector lattice, a `C`-Lipschitz-SPR estimate on pairs with
phase distance at least `(1 / √2) * √(‖f‖ ^ 2 + ‖g‖ ^ 2)` gives Lipschitz-SPR on the
 whole subspace with constant `√2 * C`. -/
theorem does_lipschitz_SPR_with_of_almost_orthogonal
    (F : Submodule ℂ Z) {C : ℝ} (hC : 0 < C)
    (horth : ∀ f ∈ F, ∀ g ∈ F,
      (1 / Real.sqrt 2) * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) ≤
        inf_{‖ω : ℂ‖ = 1} ‖f - ω • g‖ →
      inf_{‖ω : ℂ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f|_ℂ - |g|_ℂ‖) :
    does_lipschitz_SPR_with (Real.sqrt 2 * C) (F : Set Z) := by
  exact PhaseRetrieval.has_lipschitz_SPR_on_of_almost_orthogonal_normed_complex
    F (fun f : Z ↦ |f|_ℂ)
    (fun ω hω f _ ↦ by rw [ComplexVectorLattice.modulus_smul, hω, one_smul])
    (fun f _ g _ r hr hr_half ↦ norm_modulus_sub_modulus_le_of_mixing f g hr hr_half)
    hC horth

end NormedVectorLattice

end PhaseRetrieval.VectorLattices.Complex
