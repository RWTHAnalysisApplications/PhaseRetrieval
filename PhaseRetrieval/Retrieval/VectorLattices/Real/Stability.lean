/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.Stability
import PhaseRetrieval.Retrieval.VectorLattices.Real.Basic
import BanLat.QuasiNormed.Lattice

/-!
# Stability of phase retrieval (SPR) in real vector lattices

This file defines Lipschitz-SPR and Hölder-SPR for subsets of real quasi-seminormed vector lattices:
* Lipschitz-SPR: `min_{‖ω : ℝ‖ = 1} ‖f - ω · g‖ ≤ C · ‖|f| - |g|‖`.
* Hölder-SPR: `min_{‖ω : ℝ‖ = 1} ‖f - ω · g‖ ≤ C · ‖|f| - |g|‖ ^ γ · (‖f‖ + ‖g‖) ^ (1 - γ)`.
Both inequalities hold for all `f, g ∈ s`, with `C > 0` and `0 < γ ≤ 1`.

Predicates ending in `_with` fix the supplied parameters, whereas omitted parameters are
existentially quantified. For example:
* `does_lipschitz_SPR` asserts Lipschitz-SPR for some constant `C`.
* `does_lipschitz_SPR_with` specifies the stability constant `C`.

It establishes that:
* SPR implies PR under positive definiteness and scalar homogeneity.
* For homogeneous solid quasi-seminorms, subspaces of dimension at most one have Lipschitz-SPR
with constant one.
* For solid quasi-norms, recovery constants are at least one on sets containing zero and a
nonzero vector.
* SPR extends to closures when the quasi-seminorm and absolute value are continuous in the
induced topology, with specializations to normed vector lattices.
* In normed vector lattices, Lipschitz-SPR implies Hölder-SPR with the same constant for every
`0 < γ ≤ 1`; subspaces of dimension at most one have Hölder-SPR with constant one.
-/

namespace PhaseRetrieval.VectorLattices.Real

variable {E : Type*}

section QuasiSeminorm

variable [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [VectorLattice E]
variable [Norm E] [IsQuasiSeminorm E]

/-- Specializes `has_lipschitz_SPR_on` to `f ↦ |f|` over `ℝ`.

A subset `s ⊆ E` does `C`-Lipschitz-SPR when `C > 0` and
`min ‖f - g‖ ‖f + g‖ ≤ C · ‖|f| - |g|‖` for all `f, g ∈ s`. -/
def does_lipschitz_SPR_with (C : ℝ) (s : Set E) : Prop :=
  PhaseRetrieval.has_lipschitz_SPR_on (𝕜 := ℝ) (fun f : E ↦ |f|) C s

/-- The defining inequality for `C`-Lipschitz-SPR, expressed using minimization over
real scalars `ω` with `|ω| = 1`. -/
theorem does_lipschitz_SPR_with_iff (C : ℝ) (s : Set E) :
    does_lipschitz_SPR_with C s ↔
      0 < C ∧ ∀ f ∈ s, ∀ g ∈ s,
        min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f| - |g|‖ := by
  rfl

/-- A subset `s ⊆ E` does Lipschitz-SPR when there exists `C > 0` such that
`min ‖f - g‖ ‖f + g‖ ≤ C · ‖|f| - |g|‖` for all `f, g ∈ s`. -/
def does_lipschitz_SPR (s : Set E) : Prop :=
  ∃ C : ℝ, does_lipschitz_SPR_with C s

/-- Specializes `has_holder_SPR_on` to `f ↦ |f|` over `ℝ`.

A subset `s ⊆ E` does `(C, γ)`-Hölder-SPR when `C > 0`, `0 < γ ≤ 1`, and
`min ‖f - g‖ ‖f + g‖ ≤ C · ‖|f| - |g|‖ ^ γ · (‖f‖ + ‖g‖) ^ (1 - γ)` for all `f, g ∈ s`. -/
def does_holder_SPR_with (C γ : ℝ) (s : Set E) : Prop :=
  PhaseRetrieval.has_holder_SPR_on (𝕜 := ℝ) (fun f : E ↦ |f|) C γ s

/-- The defining inequality for `(C, γ)`-Hölder-SPR, expressed using minimization over
real scalars `± 1`. -/
theorem does_holder_SPR_with_iff (C γ : ℝ) (s : Set E) :
    does_holder_SPR_with C γ s ↔
      0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f ∈ s, ∀ g ∈ s,
        min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f| - |g|‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ) := by
  rfl

/-- A subset `s ⊆ E` does `γ`-Hölder-SPR when `0 < γ ≤ 1` and there exists `C > 0`
such that the `(C, γ)`-Hölder-SPR inequality holds for all `f, g ∈ s`. -/
def does_gamma_holder_SPR_with (γ : ℝ) (s : Set E) : Prop :=
  ∃ C : ℝ, does_holder_SPR_with C γ s

/-- A subset `s ⊆ E` does Hölder-SPR when there exist `C > 0` and `0 < γ ≤ 1`
such that the `(C, γ)`-Hölder-SPR inequality holds for all `f, g ∈ s`. -/
def does_holder_SPR (s : Set E) : Prop :=
  ∃ C γ : ℝ, does_holder_SPR_with C γ s

/-- For `γ = 1`, `(C, γ)`-Hölder-SPR is equivalent to `C`-Lipschitz-SPR. -/
theorem does_holder_SPR_with_one_iff {C : ℝ} {s : Set E} :
    does_holder_SPR_with C 1 s ↔ does_lipschitz_SPR_with C s :=
  PhaseRetrieval.has_holder_SPR_on_one_iff

/-- Every real linear subspace `F ⊆ E` of dimension at most one does `1`-Lipschitz-SPR. -/
theorem does_lipschitz_SPR_with_of_rank_le_one
    [NormSMulClass ℝ E] [HasSolidQuasiSeminorm E]
    (F : Submodule ℝ E) (hF : Module.rank ℝ F ≤ 1) :
    does_lipschitz_SPR_with 1 (F : Set E) :=
  PhaseRetrieval.has_lipschitz_SPR_on_of_rank_le_one
    (𝕜 := ℝ) (fun f : E ↦ |f|)
    (fun a f ↦ by simpa only [Real.norm_eq_abs] using abs_smul' f a)
    HasSolidQuasiSeminorm.norm_abs_eq_norm F hF

end QuasiSeminorm

section QuasiNorm

variable [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [VectorLattice E]
variable [Norm E] [IsQuasiNorm E]

/-- Under Lipschitz-SPR, `|f| = |g|` implies `f = g ∨ f = -g` for `f, g ∈ s`. -/
theorem does_PR_of_does_lipschitz_SPR
    [NormSMulClass ℝ E] {s : Set E} (h : does_lipschitz_SPR s) :
    does_PR s :=
  h.elim fun _ hC ↦
    PhaseRetrieval.is_phase_retrievable_on_of_has_lipschitz_SPR_on hC

/-- Under Hölder-SPR, `|f| = |g|` implies `f = g ∨ f = -g` for `f, g ∈ s`. -/
theorem does_PR_of_does_holder_SPR
    [NormSMulClass ℝ E] {s : Set E} (h : does_holder_SPR s) :
    does_PR s :=
  h.elim fun _ hC ↦ hC.elim fun _ hγ ↦
    PhaseRetrieval.is_phase_retrievable_on_of_has_holder_SPR_on hγ

/-- If `0 ∈ s` and `s` contains a nonzero vector, every Lipschitz-SPR constant
satisfies `1 ≤ C`. -/
theorem one_le_of_does_lipschitz_SPR_with
    [HasSolidQuasiSeminorm E] {C : ℝ} {s : Set E} (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : does_lipschitz_SPR_with C s) : 1 ≤ C :=
  PhaseRetrieval.one_le_of_has_lipschitz_SPR_on
    HasSolidQuasiSeminorm.norm_abs_eq_norm hzero hs h

/-- If `0 ∈ s` and `s` contains a nonzero vector, every Hölder-SPR constant
satisfies `1 ≤ C`. -/
theorem one_le_of_does_holder_SPR_with
    [HasSolidQuasiSeminorm E] {C γ : ℝ} {s : Set E} (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : does_holder_SPR_with C γ s) : 1 ≤ C :=
  PhaseRetrieval.one_le_of_has_holder_SPR_on
    HasSolidQuasiSeminorm.norm_abs_eq_norm hzero hs h

end QuasiNorm

section QuasiSeminormClosure

variable [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [VectorLattice E]
variable [Norm E] [IsQuasiSeminorm E] [NormSMulClass ℝ E]

/-- For a continuous quasi-seminorm and absolute value, Lipschitz stability extends
to the closure in the induced topology with the same constant. -/
theorem does_lipschitz_SPR_with_closure_of_continuous_norm
    (hnorm : @Continuous E ℝ (IsQuasiSeminorm.topology E) _ (fun f : E ↦ ‖f‖))
    (habs : @Continuous E E (IsQuasiSeminorm.topology E) (IsQuasiSeminorm.topology E)
      (fun f : E ↦ |f|))
    {C : ℝ} {s : Set E} (h : does_lipschitz_SPR_with C s) :
    let _ : TopologicalSpace E := IsQuasiSeminorm.topology E
    does_lipschitz_SPR_with C (closure s) :=
  PhaseRetrieval.has_lipschitz_SPR_on_closure_of_continuous_norm hnorm hnorm habs h

/-- For a continuous quasi-seminorm and absolute value, Hölder stability extends
to the closure in the induced topology with the same constant and exponent. -/
theorem does_holder_SPR_with_closure_of_continuous_norm
    (hnorm : @Continuous E ℝ (IsQuasiSeminorm.topology E) _ (fun f : E ↦ ‖f‖))
    (habs : @Continuous E E (IsQuasiSeminorm.topology E) (IsQuasiSeminorm.topology E)
      (fun f : E ↦ |f|))
    {C γ : ℝ} {s : Set E} (h : does_holder_SPR_with C γ s) :
    let _ : TopologicalSpace E := IsQuasiSeminorm.topology E
    does_holder_SPR_with C γ (closure s) :=
  PhaseRetrieval.has_holder_SPR_on_closure_of_continuous_norm hnorm hnorm habs h

end QuasiSeminormClosure

section NormedVectorLattice

variable [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [NormedVectorLattice E]

/-- For every `0 < γ ≤ 1`, `C`-Lipschitz-SPR implies `(C, γ)`-Hölder-SPR. -/
theorem does_holder_SPR_with_of_does_lipschitz_SPR_with
    {C γ : ℝ} {s : Set E} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h : does_lipschitz_SPR_with C s) :
    does_holder_SPR_with C γ s :=
  PhaseRetrieval.has_holder_SPR_on_of_lipschitz_of_norm_le
    (𝕜 := ℝ) (fun f ↦ (norm_abs_eq_norm f).le) hγ hγ₁ h

/-- If `s` does `C`-Lipschitz-SPR, then `closure s` does so with the same constant `C`. -/
theorem does_lipschitz_SPR_with_closure
    {C : ℝ} {s : Set E} (h : does_lipschitz_SPR_with C s) :
    does_lipschitz_SPR_with C (closure s) :=
  PhaseRetrieval.has_lipschitz_SPR_on_closure
    NormedVectorLattice.lipschitzWith_abs.continuous h

/-- If `s` does `(C, γ)`-Hölder-SPR, then `closure s` does so with the same `C` and `γ`. -/
theorem does_holder_SPR_with_closure
    {C γ : ℝ} {s : Set E} (h : does_holder_SPR_with C γ s) :
    does_holder_SPR_with C γ (closure s) :=
  PhaseRetrieval.has_holder_SPR_on_closure
    NormedVectorLattice.lipschitzWith_abs.continuous h

/-- Every real linear subspace `F ⊆ E` of dimension at most one does `(1, γ)`-Hölder-SPR
for every `0 < γ ≤ 1`. -/
theorem does_holder_SPR_with_of_rank_le_one
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (F : Submodule ℝ E) (hF : Module.rank ℝ F ≤ 1) :
    does_holder_SPR_with 1 γ (F : Set E) :=
  does_holder_SPR_with_of_does_lipschitz_SPR_with hγ hγ₁
    (does_lipschitz_SPR_with_of_rank_le_one F hF)

end NormedVectorLattice

end PhaseRetrieval.VectorLattices.Real
