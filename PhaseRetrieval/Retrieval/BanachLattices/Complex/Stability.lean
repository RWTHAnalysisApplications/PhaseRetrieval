/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.BanachLattices.Stability
import PhaseRetrieval.Retrieval.BanachLattices.Complex.Basic

/-!
# Stability of phase retrieval in complex vector lattices

Lipschitz and Hölder-stable phase retrieval on subsets of complex vector lattices equipped
with a complex normed-space structure. Results using compatibility between the norm and
the modulus assume a complex Banach lattice.
-/

namespace PhaseRetrieval.BanachLattices.Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [StarAddMonoid E] [StarModule ℂ E]
variable [Lattice (selfAdjoint E)] [IsOrderedAddMonoid (selfAdjoint E)]

section VectorLattice

variable [ComplexVectorLattice E]

/-- Lipschitz-stable phase retrieval from the modulus on subsets of complex vector lattices
equipped with a complex normed-space structure. -/
def has_lipschitz_stable_phase_retrieval (C : ℝ) (s : Set E) : Prop :=
  BanachLattices.has_lipschitz_stable_phase_retrieval
    (𝕜 := ℂ) ComplexVectorLattice.modulus C s

/-- Lipschitz-stable phase retrieval is a bound on phase distance by the norm of the
difference of lattice moduli, with a positive recovery constant. -/
theorem has_lipschitz_stable_phase_retrieval_iff (C : ℝ) (s : Set E) :
    has_lipschitz_stable_phase_retrieval C s ↔
      0 < C ∧ ∀ f ∈ s, ∀ g ∈ s,
        min_{‖ω : ℂ‖ = 1} ‖f - ω • g‖ ≤
          C * ‖ComplexVectorLattice.modulus f - ComplexVectorLattice.modulus g‖ := by
  rfl

/-- Hölder-stable phase retrieval from the modulus on subsets of complex vector lattices
equipped with a complex normed-space structure. -/
def has_holder_stable_phase_retrieval (C γ : ℝ) (s : Set E) : Prop :=
  BanachLattices.has_holder_stable_phase_retrieval
    (𝕜 := ℂ) ComplexVectorLattice.modulus C γ s

/-- Hölder-stable phase retrieval bounds phase distance using the norm of the difference
of lattice moduli, with `C > 0` and `0 < γ ≤ 1`. -/
theorem has_holder_stable_phase_retrieval_iff (C γ : ℝ) (s : Set E) :
    has_holder_stable_phase_retrieval C γ s ↔
      0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f ∈ s, ∀ g ∈ s,
        min_{‖ω : ℂ‖ = 1} ‖f - ω • g‖ ≤
          C * ‖ComplexVectorLattice.modulus f - ComplexVectorLattice.modulus g‖ ^ γ
            * (‖f‖ + ‖g‖) ^ (1 - γ) := by
  rfl

/-- Lipschitz-stable phase retrieval implies phase retrieval. -/
theorem does_phase_retrieval_of_has_lipschitz_stable_phase_retrieval
    {C : ℝ} {s : Set E} (h : has_lipschitz_stable_phase_retrieval C s) :
    does_phase_retrieval s :=
  BanachLattices.does_phase_retrieval_of_has_lipschitz_stable_phase_retrieval h

/-- Hölder-stable phase retrieval implies phase retrieval. -/
theorem does_phase_retrieval_of_has_holder_stable_phase_retrieval
    {C γ : ℝ} {s : Set E} (h : has_holder_stable_phase_retrieval C γ s) :
    does_phase_retrieval s :=
  BanachLattices.does_phase_retrieval_of_has_holder_stable_phase_retrieval h

/-- Hölder stability with exponent one is Lipschitz stability with the same constant. -/
theorem has_holder_stable_phase_retrieval_one_iff {C : ℝ} {s : Set E} :
    has_holder_stable_phase_retrieval C 1 s ↔ has_lipschitz_stable_phase_retrieval C s :=
  BanachLattices.has_holder_stable_phase_retrieval_one_iff

end VectorLattice

private lemma continuous_modulus [ComplexBanachLattice E] :
    Continuous (ComplexVectorLattice.modulus : E → selfAdjoint E) := by
  exact (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      ComplexBanachLattice.norm_modulus_sub_modulus_le f g).continuous

/-- Lipschitz stability extends to the closure with the same recovery constant. -/
theorem has_lipschitz_stable_phase_retrieval_closure
    [ComplexBanachLattice E] {C : ℝ} {s : Set E} (h : has_lipschitz_stable_phase_retrieval C s) :
    has_lipschitz_stable_phase_retrieval C (closure s) :=
  BanachLattices.has_lipschitz_stable_phase_retrieval_closure continuous_modulus h

/-- Hölder stability extends to the closure with the same recovery constant and exponent. -/
theorem has_holder_stable_phase_retrieval_closure
    [ComplexBanachLattice E] {C γ : ℝ} {s : Set E} (h : has_holder_stable_phase_retrieval C γ s) :
    has_holder_stable_phase_retrieval C γ (closure s) :=
  BanachLattices.has_holder_stable_phase_retrieval_closure continuous_modulus h

/-- Lipschitz stability implies Hölder-stable phase retrieval with the same constant
for every exponent `0 < γ ≤ 1`. -/
theorem has_holder_stable_phase_retrieval_of_has_lipschitz_stable_phase_retrieval
    [ComplexBanachLattice E] {C γ : ℝ} {s : Set E} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h : has_lipschitz_stable_phase_retrieval C s) :
    has_holder_stable_phase_retrieval C γ s :=
  BanachLattices.has_holder_stable_phase_retrieval_of_lipschitz_of_norm_le
    (𝕜 := ℂ) (fun f ↦ (ComplexBanachLattice.norm_modulus f).le) hγ hγ₁ h

/-- Every complex linear subspace of dimension at most one has Lipschitz-stable
phase retrieval with recovery constant one. -/
theorem has_lipschitz_stable_phase_retrieval_of_rank_le_one [ComplexBanachLattice E]
    (F : Submodule ℂ E) (hF : Module.rank ℂ F ≤ 1) :
    has_lipschitz_stable_phase_retrieval 1 (F : Set E) :=
  BanachLattices.has_lipschitz_stable_phase_retrieval_of_rank_le_one
    (𝕜 := ℂ) ComplexVectorLattice.modulus
    (fun a f ↦ by
      apply Subtype.ext
      simpa only [ComplexVectorLattice.coe_smul, selfAdjoint.val_smul] using
        congrArg (fun x : selfAdjoint E ↦ (x : E))
          (ComplexVectorLattice.modulus_smul a f))
    ComplexBanachLattice.norm_modulus F hF

/-- Lipschitz stability on a set containing zero and a nonzero vector requires `1 ≤ C`. -/
theorem one_le_of_has_lipschitz_stable_phase_retrieval
    [ComplexBanachLattice E] {C : ℝ} {s : Set E} (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : has_lipschitz_stable_phase_retrieval C s) : 1 ≤ C :=
  BanachLattices.one_le_of_has_lipschitz_stable_phase_retrieval
    ComplexBanachLattice.norm_modulus hzero hs h

/-- Hölder stability on a set containing zero and a nonzero vector requires `1 ≤ C`. -/
theorem one_le_of_has_holder_stable_phase_retrieval
    [ComplexBanachLattice E] {C γ : ℝ} {s : Set E} (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : has_holder_stable_phase_retrieval C γ s) : 1 ≤ C :=
  BanachLattices.one_le_of_has_holder_stable_phase_retrieval
    ComplexBanachLattice.norm_modulus hzero hs h

end PhaseRetrieval.BanachLattices.Complex
