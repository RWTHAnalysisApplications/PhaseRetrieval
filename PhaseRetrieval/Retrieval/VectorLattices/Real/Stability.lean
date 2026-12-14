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

Predicates ending in `With` fix the supplied parameters, whereas omitted parameters are
existentially quantified. For example:
* `DoesLipschitzSPR` asserts Lipschitz-SPR for some constant `C`.
* `DoesLipschitzSPRWith` specifies the stability constant `C`.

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

/-- Specializes `HasLipschitzSPROn` to `f ↦ |f|` over `ℝ`.

A subset `s ⊆ E` does `C`-Lipschitz-SPR when `C > 0` and
`min ‖f - g‖ ‖f + g‖ ≤ C · ‖|f| - |g|‖` for all `f, g ∈ s`. -/
def DoesLipschitzSPRWith (C : ℝ) (s : Set E) : Prop :=
  PhaseRetrieval.HasLipschitzSPROn ℝ (fun f : E ↦ |f|) C s

/-- The defining inequality for `C`-Lipschitz-SPR, expressed using minimization over
real scalars `ω` with `|ω| = 1`. -/
theorem doesLipschitzSPRWith_iff (C : ℝ) (s : Set E) :
    DoesLipschitzSPRWith C s ↔
      0 < C ∧ ∀ f ∈ s, ∀ g ∈ s,
        min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f| - |g|‖ := by
  rfl

/-- A subset `s ⊆ E` does Lipschitz-SPR when there exists `C > 0` such that
`min ‖f - g‖ ‖f + g‖ ≤ C · ‖|f| - |g|‖` for all `f, g ∈ s`. -/
def DoesLipschitzSPR (s : Set E) : Prop :=
  ∃ C : ℝ, DoesLipschitzSPRWith C s

/-- Specializes `HasHolderSPROn` to `f ↦ |f|` over `ℝ`.

A subset `s ⊆ E` does `(C, γ)`-Hölder-SPR when `C > 0`, `0 < γ ≤ 1`, and
`min ‖f - g‖ ‖f + g‖ ≤ C · ‖|f| - |g|‖ ^ γ · (‖f‖ + ‖g‖) ^ (1 - γ)` for all `f, g ∈ s`. -/
def DoesHolderSPRWith (C γ : ℝ) (s : Set E) : Prop :=
  PhaseRetrieval.HasHolderSPROn ℝ (fun f : E ↦ |f|) C γ s

/-- The defining inequality for `(C, γ)`-Hölder-SPR, expressed using minimization over
real scalars `± 1`. -/
theorem doesHolderSPRWith_iff (C γ : ℝ) (s : Set E) :
    DoesHolderSPRWith C γ s ↔
      0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f ∈ s, ∀ g ∈ s,
        min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f| - |g|‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ) := by
  rfl

/-- A subset `s ⊆ E` does `γ`-Hölder-SPR when `0 < γ ≤ 1` and there exists `C > 0`
such that the `(C, γ)`-Hölder-SPR inequality holds for all `f, g ∈ s`. -/
def DoesGammaHolderSPRWith (γ : ℝ) (s : Set E) : Prop :=
  ∃ C : ℝ, DoesHolderSPRWith C γ s

/-- A subset `s ⊆ E` does Hölder-SPR when there exist `C > 0` and `0 < γ ≤ 1`
such that the `(C, γ)`-Hölder-SPR inequality holds for all `f, g ∈ s`. -/
def DoesHolderSPR (s : Set E) : Prop :=
  ∃ C γ : ℝ, DoesHolderSPRWith C γ s

/-- For `γ = 1`, `(C, γ)`-Hölder-SPR is equivalent to `C`-Lipschitz-SPR. -/
theorem doesHolderSPRWith_one_iff {C : ℝ} {s : Set E} :
    DoesHolderSPRWith C 1 s ↔ DoesLipschitzSPRWith C s :=
  PhaseRetrieval.hasHolderSPROn_one_iff

/-- Every real linear subspace `F ⊆ E` of dimension at most one does `1`-Lipschitz-SPR. -/
theorem doesLipschitzSPRWith_of_rank_le_one
    [NormSMulClass ℝ E] [HasSolidQuasiSeminorm E]
    (F : Submodule ℝ E) (hF : Module.rank ℝ F ≤ 1) :
    DoesLipschitzSPRWith 1 (F : Set E) :=
  PhaseRetrieval.hasLipschitzSPROn_of_rank_le_one
    (𝕜 := ℝ) (fun f : E ↦ |f|)
    (fun a f ↦ by simpa only [Real.norm_eq_abs] using abs_smul' f a)
    HasSolidQuasiSeminorm.norm_abs_eq_norm F hF

end QuasiSeminorm

section QuasiNorm

variable [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [VectorLattice E]
variable [Norm E] [IsQuasiNorm E]

/-- Under Lipschitz-SPR, `|f| = |g|` implies `f = g ∨ f = -g` for `f, g ∈ s`. -/
theorem doesPR_of_doesLipschitzSPR
    [NormSMulClass ℝ E] {s : Set E} (h : DoesLipschitzSPR s) :
    DoesPR s :=
  h.elim fun _ hC ↦
    PhaseRetrieval.isPhaseRetrievableOn_of_hasLipschitzSPROn hC

/-- Under Hölder-SPR, `|f| = |g|` implies `f = g ∨ f = -g` for `f, g ∈ s`. -/
theorem doesPR_of_doesHolderSPR
    [NormSMulClass ℝ E] {s : Set E} (h : DoesHolderSPR s) :
    DoesPR s :=
  h.elim fun _ hC ↦ hC.elim fun _ hγ ↦
    PhaseRetrieval.isPhaseRetrievableOn_of_hasHolderSPROn hγ

/-- If `0 ∈ s` and `s` contains a nonzero vector, every Lipschitz-SPR constant
satisfies `1 ≤ C`. -/
theorem one_le_of_doesLipschitzSPRWith
    [HasSolidQuasiSeminorm E] {C : ℝ} {s : Set E} (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : DoesLipschitzSPRWith C s) : 1 ≤ C :=
  PhaseRetrieval.one_le_of_hasLipschitzSPROn
    HasSolidQuasiSeminorm.norm_abs_eq_norm hzero hs h

/-- If `0 ∈ s` and `s` contains a nonzero vector, every Hölder-SPR constant
satisfies `1 ≤ C`. -/
theorem one_le_of_doesHolderSPRWith
    [HasSolidQuasiSeminorm E] {C γ : ℝ} {s : Set E} (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : DoesHolderSPRWith C γ s) : 1 ≤ C :=
  PhaseRetrieval.one_le_of_hasHolderSPROn
    HasSolidQuasiSeminorm.norm_abs_eq_norm hzero hs h

end QuasiNorm

section QuasiSeminormClosure

variable [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [VectorLattice E]
variable [Norm E] [IsQuasiSeminorm E] [NormSMulClass ℝ E]

/-- For a continuous quasi-seminorm and absolute value, Lipschitz stability extends
to the closure in the induced topology with the same constant. -/
theorem doesLipschitzSPRWith_closure_of_continuous_norm
    (hnorm : @Continuous E ℝ (IsQuasiSeminorm.topology E) _ (fun f : E ↦ ‖f‖))
    (habs : @Continuous E E (IsQuasiSeminorm.topology E) (IsQuasiSeminorm.topology E)
      (fun f : E ↦ |f|))
    {C : ℝ} {s : Set E} (h : DoesLipschitzSPRWith C s) :
    let _ : TopologicalSpace E := IsQuasiSeminorm.topology E
    DoesLipschitzSPRWith C (closure s) :=
  PhaseRetrieval.hasLipschitzSPROn_closure_of_continuous_norm hnorm hnorm habs h

/-- For a continuous quasi-seminorm and absolute value, Hölder stability extends
to the closure in the induced topology with the same constant and exponent. -/
theorem doesHolderSPRWith_closure_of_continuous_norm
    (hnorm : @Continuous E ℝ (IsQuasiSeminorm.topology E) _ (fun f : E ↦ ‖f‖))
    (habs : @Continuous E E (IsQuasiSeminorm.topology E) (IsQuasiSeminorm.topology E)
      (fun f : E ↦ |f|))
    {C γ : ℝ} {s : Set E} (h : DoesHolderSPRWith C γ s) :
    let _ : TopologicalSpace E := IsQuasiSeminorm.topology E
    DoesHolderSPRWith C γ (closure s) :=
  PhaseRetrieval.hasHolderSPROn_closure_of_continuous_norm hnorm hnorm habs h

end QuasiSeminormClosure

section NormedVectorLattice

variable [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [NormedVectorLattice E]

/-- For every `0 < γ ≤ 1`, `C`-Lipschitz-SPR implies `(C, γ)`-Hölder-SPR. -/
theorem doesHolderSPRWith_of_doesLipschitzSPRWith
    {C γ : ℝ} {s : Set E} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h : DoesLipschitzSPRWith C s) :
    DoesHolderSPRWith C γ s :=
  PhaseRetrieval.hasHolderSPROn_of_lipschitz_of_norm_le
    (𝕜 := ℝ) (fun f ↦ (norm_abs_eq_norm f).le) hγ hγ₁ h

/-- If `s` does `C`-Lipschitz-SPR, then `closure s` does so with the same constant `C`. -/
theorem doesLipschitzSPRWith_closure
    {C : ℝ} {s : Set E} (h : DoesLipschitzSPRWith C s) :
    DoesLipschitzSPRWith C (closure s) :=
  PhaseRetrieval.hasLipschitzSPROn_closure
    NormedVectorLattice.lipschitzWith_abs.continuous h

/-- If `s` does `(C, γ)`-Hölder-SPR, then `closure s` does so with the same `C` and `γ`. -/
theorem doesHolderSPRWith_closure
    {C γ : ℝ} {s : Set E} (h : DoesHolderSPRWith C γ s) :
    DoesHolderSPRWith C γ (closure s) :=
  PhaseRetrieval.hasHolderSPROn_closure
    NormedVectorLattice.lipschitzWith_abs.continuous h

/-- Every real linear subspace `F ⊆ E` of dimension at most one does `(1, γ)`-Hölder-SPR
for every `0 < γ ≤ 1`. -/
theorem doesHolderSPRWith_of_rank_le_one
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (F : Submodule ℝ E) (hF : Module.rank ℝ F ≤ 1) :
    DoesHolderSPRWith 1 γ (F : Set E) :=
  doesHolderSPRWith_of_doesLipschitzSPRWith hγ hγ₁
    (doesLipschitzSPRWith_of_rank_le_one F hF)

end NormedVectorLattice

end PhaseRetrieval.VectorLattices.Real
