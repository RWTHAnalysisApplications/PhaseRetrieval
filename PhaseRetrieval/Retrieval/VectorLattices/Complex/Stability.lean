/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Analysis.QuasiNormed.SelfAdjoint
import PhaseRetrieval.Retrieval.Core.Stability
import PhaseRetrieval.Retrieval.VectorLattices.Complex.Basic

/-!
# Stability of phase retrieval (SPR) in complex vector lattices

This file defines Lipschitz-SPR and Hölder-SPR for subsets of complex vector lattices
equipped with a quasi-seminorm:
* Lipschitz-SPR: `inf_{‖ω : ℂ‖ = 1} ‖f - ω · g‖ ≤ C · ‖|f|_ℂ - |g|_ℂ‖`.
* Hölder-SPR: `inf_{‖ω : ℂ‖ = 1} ‖f - ω · g‖ ≤ C · ‖|f|_ℂ - |g|_ℂ‖ ^ γ · (‖f‖ + ‖g‖) ^ (1 - γ)`.

The scope `QuasiNormedSelfAdjoint` equips `selfAdjoint Z` with the ambient quasi-seminorm.

Both inequalities hold for all `f, g ∈ s`, with `C > 0` and `0 < γ ≤ 1`.
Predicates ending in `_with` fix the supplied parameters, whereas omitted parameters are
existentially quantified:
* `does_lipschitz_SPR` asserts Lipschitz-SPR for some constant `C`.
* `does_lipschitz_SPR_with` specifies the stability constant `C`.

It establishes that:
* SPR implies PR under positive definiteness and scalar homogeneity.
* For homogeneous quasi-seminorms whose modulus preserves norms, subspaces of dimension at
most one have Lipschitz-SPR with constant one.
* For quasi-norms whose modulus preserves norms, recovery constants are at least one on sets
containing zero and a nonzero vector.
* SPR extends to closures when the quasi-seminorm and modulus are continuous in the induced
topology, with specializations to complex Banach lattices.
* In complex Banach lattices, Lipschitz-SPR implies Hölder-SPR with the same constant for every
`0 < γ ≤ 1`; subspaces of dimension at most one have Hölder-SPR with constant one.
-/

namespace PhaseRetrieval.VectorLattices.Complex

variable {Z : Type*}

section QuasiSeminorm

open scoped QuasiNormedSelfAdjoint

variable [AddCommGroup Z] [Module ℂ Z] [Norm Z] [IsQuasiSeminorm Z]
variable [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]
variable [ComplexVectorLattice Z]

/-! ## Lipschitz-SPR -/

/-- Specializes `PhaseRetrieval.has_lipschitz_SPR_on` to `f ↦ |f|_ℂ` over `ℂ`.

A subset `s ⊆ Z` does `C`-Lipschitz-SPR when `C > 0` and
`inf_{‖ω : ℂ‖ = 1} ‖f - ω · g‖ ≤ C · ‖|f|_ℂ - |g|_ℂ‖` for all `f, g ∈ s`. -/
def does_lipschitz_SPR_with (C : ℝ) (s : Set Z) : Prop :=
  PhaseRetrieval.has_lipschitz_SPR_on
    (𝕜 := ℂ) (fun f : Z ↦ |f|_ℂ) C s

/-- The defining inequality for `C`-Lipschitz-SPR, expressed using an infimum over
complex scalars of norm one. -/
theorem does_lipschitz_SPR_with_iff (C : ℝ) (s : Set Z) :
    does_lipschitz_SPR_with C s ↔
      0 < C ∧ ∀ f ∈ s, ∀ g ∈ s,
        inf_{‖ω : ℂ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f|_ℂ - |g|_ℂ‖ := by
  rfl

/-- A subset `s ⊆ Z` does Lipschitz-SPR when there exists `C > 0` such that
`inf_{‖ω : ℂ‖ = 1} ‖f - ω · g‖ ≤ C · ‖|f|_ℂ - |g|_ℂ‖` for all `f, g ∈ s`. -/
def does_lipschitz_SPR (s : Set Z) : Prop :=
  ∃ C : ℝ, does_lipschitz_SPR_with C s

/-! ## Hölder-SPR -/

/-- Specializes `PhaseRetrieval.has_holder_SPR_on` to `f ↦ |f|_ℂ` over `ℂ`.

A subset `s ⊆ Z` does `(C, γ)`-Hölder-SPR when `C > 0`, `0 < γ ≤ 1`, and, for `f, g ∈ s`,
`inf_{‖ω : ℂ‖ = 1} ‖f - ω · g‖ ≤ C · ‖|f|_ℂ - |g|_ℂ‖ ^ γ · (‖f‖ + ‖g‖) ^ (1 - γ)`. -/
def does_holder_SPR_with (C γ : ℝ) (s : Set Z) : Prop :=
  PhaseRetrieval.has_holder_SPR_on
    (𝕜 := ℂ) (fun f : Z ↦ |f|_ℂ) C γ s

/-- The defining inequality for `(C, γ)`-Hölder-SPR, expressed using an infimum over
complex scalars of norm one. -/
theorem does_holder_SPR_with_iff (C γ : ℝ) (s : Set Z) :
    does_holder_SPR_with C γ s ↔
      0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f ∈ s, ∀ g ∈ s,
        inf_{‖ω : ℂ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f|_ℂ - |g|_ℂ‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ) := by
  rfl

/-- A subset `s ⊆ Z` does `γ`-Hölder-SPR when `0 < γ ≤ 1` and there exists `C > 0`
such that the `(C, γ)`-Hölder-SPR inequality holds for all `f, g ∈ s`. -/
def does_gamma_holder_SPR_with (γ : ℝ) (s : Set Z) : Prop :=
  ∃ C : ℝ, does_holder_SPR_with C γ s

/-- A subset `s ⊆ Z` does Hölder-SPR when there exist `C > 0` and `0 < γ ≤ 1`
such that the `(C, γ)`-Hölder-SPR inequality holds for all `f, g ∈ s`. -/
def does_holder_SPR (s : Set Z) : Prop :=
  ∃ C γ : ℝ, does_holder_SPR_with C γ s

/-! ## Comparison of stability notions -/

/-- `(C, 1)`-Hölder-SPR is equivalent to `C`-Lipschitz-SPR. -/
theorem does_holder_SPR_with_one_iff {C : ℝ} {s : Set Z} :
    does_holder_SPR_with C 1 s ↔ does_lipschitz_SPR_with C s :=
  PhaseRetrieval.has_holder_SPR_on_one_iff

/-- If the modulus preserves norms, every complex subspace of dimension at most one
has Lipschitz-SPR with constant one. -/
theorem does_lipschitz_SPR_with_of_rank_le_one_of_norm_modulus [NormSMulClass ℂ Z]
    (hmod : ∀ f : Z, ‖|f|_ℂ‖ = ‖f‖)
    (F : Submodule ℂ Z) (hF : Module.rank ℂ F ≤ 1) :
    does_lipschitz_SPR_with 1 (F : Set Z) := by
  let : NormSMulClass ℝ Z := ⟨fun a f ↦ by
    rw [← Complex.coe_smul, norm_smul, Complex.norm_real]⟩
  exact PhaseRetrieval.has_lipschitz_SPR_on_of_rank_le_one
    (𝕜 := ℂ) (fun f : Z ↦ (|f|_ℂ : Z))
    (fun a f ↦ by
      simpa only [ComplexVectorLattice.coe_smul, selfAdjoint.val_smul] using
        congrArg Subtype.val (ComplexVectorLattice.modulus_smul a f))
    hmod F hF

end QuasiSeminorm

section QuasiNorm

open scoped QuasiNormedSelfAdjoint

variable [AddCommGroup Z] [Module ℂ Z] [Norm Z] [IsQuasiNorm Z]
variable [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]
variable [ComplexVectorLattice Z]
variable [NormSMulClass ℂ Z]

/-! ## SPR implies PR -/

/-- Under Lipschitz-SPR, `|f|_ℂ = |g|_ℂ` implies phase equivalence
for `f, g ∈ s`. -/
theorem does_PR_of_does_lipschitz_SPR
    {s : Set Z} (h : does_lipschitz_SPR s) :
    does_PR s :=
  h.elim fun _ hC ↦
    PhaseRetrieval.is_phase_retrievable_on_of_has_lipschitz_SPR_on hC

/-- Under Hölder-SPR, `|f|_ℂ = |g|_ℂ` implies phase equivalence
for `f, g ∈ s`. -/
theorem does_PR_of_does_holder_SPR
    {s : Set Z} (h : does_holder_SPR s) :
    does_PR s :=
  h.elim fun _ hC ↦ hC.elim fun _ hγ ↦
    PhaseRetrieval.is_phase_retrievable_on_of_has_holder_SPR_on hγ

omit [NormSMulClass ℂ Z] in
/-- If the modulus preserves norms and `s` contains zero and a nonzero vector,
every Lipschitz-SPR recovery constant on `s` is at least one. -/
theorem one_le_of_does_lipschitz_SPR_with_of_norm_modulus
    (hmod : ∀ f : Z, ‖|f|_ℂ‖ = ‖f‖)
    {C : ℝ} {s : Set Z} (hzero : (0 : Z) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : does_lipschitz_SPR_with C s) : 1 ≤ C :=
  PhaseRetrieval.one_le_of_has_lipschitz_SPR_on
    (𝕜 := ℂ) (M := fun f : Z ↦ (|f|_ℂ : Z)) hmod hzero hs h

omit [NormSMulClass ℂ Z] in
/-- If the modulus preserves norms and `s` contains zero and a nonzero vector,
every Hölder-SPR recovery constant on `s` is at least one. -/
theorem one_le_of_does_holder_SPR_with_of_norm_modulus
    (hmod : ∀ f : Z, ‖|f|_ℂ‖ = ‖f‖)
    {C γ : ℝ} {s : Set Z} (hzero : (0 : Z) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : does_holder_SPR_with C γ s) : 1 ≤ C :=
  PhaseRetrieval.one_le_of_has_holder_SPR_on
    (𝕜 := ℂ) (M := fun f : Z ↦ (|f|_ℂ : Z)) hmod hzero hs h

end QuasiNorm

section QuasiSeminormClosure

open scoped QuasiNormedSelfAdjoint

variable [AddCommGroup Z] [Module ℂ Z] [Norm Z] [IsQuasiSeminorm Z]
variable [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]
variable [ComplexVectorLattice Z] [NormSMulClass ℂ Z]

/-- For a continuous quasi-seminorm and modulus, Lipschitz stability extends
to the closure in the induced topology with the same constant. -/
theorem does_lipschitz_SPR_with_closure_of_continuous_norm
    (hnorm : @Continuous Z ℝ (IsQuasiSeminorm.topology Z) _ (fun f : Z ↦ ‖f‖))
    (hmod : @Continuous Z Z (IsQuasiSeminorm.topology Z) (IsQuasiSeminorm.topology Z)
      (fun f : Z ↦ (|f|_ℂ : Z)))
    {C : ℝ} {s : Set Z} (h : does_lipschitz_SPR_with C s) :
    let _ : TopologicalSpace Z := IsQuasiSeminorm.topology Z
    does_lipschitz_SPR_with C (closure s) :=
  PhaseRetrieval.has_lipschitz_SPR_on_closure_of_continuous_norm
    (M := fun f : Z ↦ (|f|_ℂ : Z)) hnorm hnorm hmod h

/-- For a continuous quasi-seminorm and modulus, Hölder stability extends
to the closure in the induced topology with the same constant and exponent. -/
theorem does_holder_SPR_with_closure_of_continuous_norm
    (hnorm : @Continuous Z ℝ (IsQuasiSeminorm.topology Z) _ (fun f : Z ↦ ‖f‖))
    (hmod : @Continuous Z Z (IsQuasiSeminorm.topology Z) (IsQuasiSeminorm.topology Z)
      (fun f : Z ↦ (|f|_ℂ : Z)))
    {C γ : ℝ} {s : Set Z} (h : does_holder_SPR_with C γ s) :
    let _ : TopologicalSpace Z := IsQuasiSeminorm.topology Z
    does_holder_SPR_with C γ (closure s) :=
  PhaseRetrieval.has_holder_SPR_on_closure_of_continuous_norm
    (M := fun f : Z ↦ (|f|_ℂ : Z)) hnorm hnorm hmod h

end QuasiSeminormClosure

section BanachLattice

variable [NormedAddCommGroup Z] [NormedSpace ℂ Z]
variable [StarAddMonoid Z] [StarModule ℂ Z]
variable [Lattice (selfAdjoint Z)] [IsOrderedAddMonoid (selfAdjoint Z)]

/-- For every `0 < γ ≤ 1`, `C`-Lipschitz-SPR implies `(C, γ)`-Hölder-SPR. -/
theorem does_holder_SPR_with_of_does_lipschitz_SPR_with
    [ComplexBanachLattice Z] {C γ : ℝ} {s : Set Z} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h : does_lipschitz_SPR_with C s) :
    does_holder_SPR_with C γ s :=
  PhaseRetrieval.has_holder_SPR_on_of_lipschitz_of_norm_le
    (𝕜 := ℂ) (fun f ↦ (ComplexBanachLattice.norm_modulus f).le) hγ hγ₁ h

/-! ## Stability passes to closures -/

private lemma continuous_modulus [ComplexBanachLattice Z] :
    Continuous (fun f : Z ↦ |f|_ℂ) := by
  exact (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      ComplexBanachLattice.norm_modulus_sub_modulus_le f g).continuous

/-- If `s` does `C`-Lipschitz-SPR, then `closure s` does so with the same constant `C`. -/
theorem does_lipschitz_SPR_with_closure
    [ComplexBanachLattice Z] {C : ℝ} {s : Set Z} (h : does_lipschitz_SPR_with C s) :
    does_lipschitz_SPR_with C (closure s) :=
  PhaseRetrieval.has_lipschitz_SPR_on_closure continuous_modulus h

/-- If `s` does `(C, γ)`-Hölder-SPR, then `closure s` does so with the same `C` and `γ`. -/
theorem does_holder_SPR_with_closure
    [ComplexBanachLattice Z] {C γ : ℝ} {s : Set Z} (h : does_holder_SPR_with C γ s) :
    does_holder_SPR_with C γ (closure s) :=
  PhaseRetrieval.has_holder_SPR_on_closure continuous_modulus h

/-! ## Basic properties -/

/-- Every complex linear subspace `F ⊆ Z` of dimension at most one does `1`-Lipschitz-SPR. -/
theorem does_lipschitz_SPR_with_of_rank_le_one [ComplexBanachLattice Z]
    (F : Submodule ℂ Z) (hF : Module.rank ℂ F ≤ 1) :
    does_lipschitz_SPR_with 1 (F : Set Z) :=
  does_lipschitz_SPR_with_of_rank_le_one_of_norm_modulus
    ComplexBanachLattice.norm_modulus F hF

/-- Every complex linear subspace `F ⊆ Z` of dimension at most one does `(1, γ)`-Hölder-SPR
for every `0 < γ ≤ 1`. -/
theorem does_holder_SPR_with_of_rank_le_one [ComplexBanachLattice Z]
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (F : Submodule ℂ Z) (hF : Module.rank ℂ F ≤ 1) :
    does_holder_SPR_with 1 γ (F : Set Z) :=
  does_holder_SPR_with_of_does_lipschitz_SPR_with hγ hγ₁
    (does_lipschitz_SPR_with_of_rank_le_one F hF)

/-- If `0 ∈ s` and `s` contains a nonzero vector, every Lipschitz-SPR constant
satisfies `1 ≤ C`. -/
theorem one_le_of_does_lipschitz_SPR_with
    [ComplexBanachLattice Z] {C : ℝ} {s : Set Z} (hzero : (0 : Z) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : does_lipschitz_SPR_with C s) : 1 ≤ C :=
  one_le_of_does_lipschitz_SPR_with_of_norm_modulus
    ComplexBanachLattice.norm_modulus hzero hs h

/-- If `0 ∈ s` and `s` contains a nonzero vector, every Hölder-SPR constant
satisfies `1 ≤ C`. -/
theorem one_le_of_does_holder_SPR_with
    [ComplexBanachLattice Z] {C γ : ℝ} {s : Set Z} (hzero : (0 : Z) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : does_holder_SPR_with C γ s) : 1 ≤ C :=
  one_le_of_does_holder_SPR_with_of_norm_modulus
    ComplexBanachLattice.norm_modulus hzero hs h

end BanachLattice

end PhaseRetrieval.VectorLattices.Complex
