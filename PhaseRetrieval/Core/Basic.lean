/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Abstract phase retrieval

Basic predicates describing measurements that respect an ambiguity relation and recover signals
up to that relation.
-/

namespace PhaseRetrieval

universe u v w

variable {X : Type u} {Y : Type v}

/-- Equality of measurements determines the signal up to `r`. -/
def is_retrievable (r : Setoid X) (M : X → Y) : Prop :=
  ∀ ⦃x y : X⦄, M x = M y → r.r x y

/-- Equality of measurements determines the signals in the class `𝒞` up to `r`. -/
def is_retrievable_on (r : Setoid X) (M : X → Y) (𝒞 : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ 𝒞 → ∀ ⦃y⦄, y ∈ 𝒞 → M x = M y → r.r x y

/-- Retrieval on a set implies retrieval on each of its subsets. -/
theorem is_retrievable_on_of_subset {r : Setoid X} {M : X → Y} {𝒞 𝒟 : Set X}
    (h𝒞 : 𝒞 ⊆ 𝒟) (hM : is_retrievable_on r M 𝒟) : is_retrievable_on r M 𝒞 :=
  fun _ hx _ hy ↦ hM (h𝒞 hx) (h𝒞 hy)

/-- Equivalence of vectors up to multiplication by a scalar of norm one. -/
def phaseSetoid (𝕜 : Type w) (X : Type u) [RCLike 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] : Setoid X where
  r f g := ∃ α : 𝕜, ‖α‖ = 1 ∧ f = α • g
  iseqv := by
    constructor
    · intro f
      exact ⟨1, norm_one, (one_smul 𝕜 f).symm⟩
    · rintro f g ⟨α, hα, rfl⟩
      have hα0 : α ≠ 0 := by
        intro h
        simp [h] at hα
      exact ⟨α⁻¹, by simp [hα], (inv_smul_smul₀ hα0 g).symm⟩
    · rintro f g h ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩
      exact ⟨α * β, by simp [norm_mul, hα, hβ], (mul_smul α β h).symm⟩

/-- Two vectors are phase equivalent if one is a unimodular scalar multiple of the other. -/
def phase_equivalent {𝕜 : Type w} [RCLike 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] (f g : X) : Prop :=
  (phaseSetoid 𝕜 X).r f g

/-- Two vectors over the real scalars are phase equivalent iff they are equal up to sign. -/
theorem phase_equivalent_real_iff [AddCommGroup X] [Module ℝ X] (f g : X) :
    phase_equivalent (𝕜 := ℝ) f g ↔ f = g ∨ f = -g := by
  change (∃ α : ℝ, ‖α‖ = 1 ∧ f = α • g) ↔ f = g ∨ f = -g
  simp [Real.norm_eq_abs, abs_eq (zero_le_one : (0 : ℝ) ≤ 1), or_and_right, exists_or]

/-- Equal measurements determine vectors up to multiplication by a scalar of norm one. -/
def is_phase_retrievable {𝕜 : Type w} [RCLike 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] (M : X → Y) : Prop :=
  is_retrievable (phaseSetoid 𝕜 X) M

/-- Equal measurements determine the vectors in the class `𝒞` up to multiplication by a scalar
of norm one. -/
def is_phase_retrievable_on {𝕜 : Type w} [RCLike 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] (M : X → Y) (𝒞 : Set X) : Prop :=
  is_retrievable_on (phaseSetoid 𝕜 X) M 𝒞

/-- A measurement on phase-equivalence classes is exactly phase retrievable when it is
injective. -/
def is_phase_retrievable_quotient {𝕜 : Type w} [RCLike 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] (M : Quotient (phaseSetoid 𝕜 X) → Y) : Prop :=
  Function.Injective M

/-- A set `Z` is a set of uniqueness for a class `𝓕` of functions if every function in `𝓕` that
vanishes on `Z` vanishes identically. -/
def is_uniqueness_set {X Y : Type*} [Zero Y] (𝓕 : Set (X → Y)) (Z : Set X) : Prop :=
  ∀ F ∈ 𝓕, Set.EqOn F 0 Z → F = 0

/-- A set of uniqueness for a class of functions is a set of uniqueness for every subclass. -/
theorem is_uniqueness_set_of_subset {X Y : Type*} [Zero Y] {𝓕 𝓖 : Set (X → Y)} {Z : Set X}
    (h𝓖 : 𝓖 ⊆ 𝓕) (hZ : is_uniqueness_set 𝓕 Z) : is_uniqueness_set 𝓖 Z :=
  fun F hF ↦ hZ F (h𝓖 hF)

end PhaseRetrieval
