/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Abstract phase retrieval

Basic predicates describing measurements that respect an ambiguity relation and recover signals
up to that relation. Phase retrieval transfers along injective linear maps.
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
def is_uniqueness_set [Zero Y] (𝓕 : Set (X → Y)) (Z : Set X) : Prop :=
  ∀ F ∈ 𝓕, Set.EqOn F 0 Z → F = 0

/-- A set of uniqueness for a class of functions is a set of uniqueness for every subclass. -/
theorem is_uniqueness_set_of_subset [Zero Y] {𝓕 𝓖 : Set (X → Y)} {Z : Set X}
    (h𝓖 : 𝓖 ⊆ 𝓕) (hZ : is_uniqueness_set 𝓕 Z) : is_uniqueness_set 𝓖 Z :=
  fun F hF ↦ hZ F (h𝓖 hF)

/-- The zero subspace does phase retrieval for every measurement. -/
@[simp] theorem is_phase_retrievable_on_bot {𝕜 : Type w} [RCLike 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] (M : X → Y) :
    is_phase_retrievable_on (𝕜 := 𝕜) M ((⊥ : Submodule 𝕜 X) : Set X) :=
  fun f hf g hg _ ↦ ⟨1, norm_one, by
    rw [(Submodule.mem_bot 𝕜).mp hf, (Submodule.mem_bot 𝕜).mp hg, smul_zero]⟩

section OneDimensional

variable {𝕜 : Type w} [RCLike 𝕜]
variable [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module ℝ Y]

/-- A measurement map `M` such that `M(af) = |a|M(f)` and that vanishes only
at zero gives phase retrieval on every subspace spanned by one vector. -/
theorem is_phase_retrievable_on_span_singleton
    (M : X → Y) (hM_smul : ∀ (a : 𝕜) (f : X), M (a • f) = ‖a‖ • M f)
    (hM_zero : ∀ f : X, M f = 0 → f = 0) (u : X) :
    is_phase_retrievable_on (𝕜 := 𝕜) M (Submodule.span 𝕜 {u} : Set X) := by
  intro f hf g hg hfg
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hg
  by_cases hu : u = 0
  · subst u
    exact ⟨1, norm_one, by simp only [smul_zero]⟩
  have hab : ‖a‖ = ‖b‖ := (smul_left_inj (mt (hM_zero u) hu)).mp
    (by simpa only [hM_smul] using hfg)
  obtain ⟨α, hα, ha⟩ := RCLike.exists_norm_eq_mul_self a
  obtain ⟨β, hβ, hb⟩ := RCLike.exists_norm_eq_mul_self b
  refine ⟨α⁻¹ * β, by rw [norm_mul, norm_inv, hα, hβ, inv_one, one_mul], ?_⟩
  rw [← mul_smul, mul_assoc, ← hb, ← hab, ha, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)), one_mul]

/-- A measurement map `M` such that `M(af) = |a|M(f)` and that vanishes only
at zero gives phase retrieval on every subspace of dimension at most one. -/
theorem is_phase_retrievable_on_of_rank_le_one
    (M : X → Y) (hM_smul : ∀ (a : 𝕜) (f : X), M (a • f) = ‖a‖ • M f)
    (hM_zero : ∀ f : X, M f = 0 → f = 0)
    (F : Submodule 𝕜 X) (hF : Module.rank 𝕜 F ≤ 1) :
    is_phase_retrievable_on (𝕜 := 𝕜) M (F : Set X) := by
  obtain ⟨u, _, hu⟩ := (rank_submodule_le_one_iff F).mp hF
  exact is_retrievable_on_of_subset hu
    (is_phase_retrievable_on_span_singleton M hM_smul hM_zero u)

end OneDimensional

section PhaseEquivalence

variable {𝕜 : Type*} [RCLike 𝕜]
variable [AddCommMonoid X] [Module 𝕜 X]
variable [AddCommMonoid Y] [Module 𝕜 Y]

/-- Being phase equivalent is preserved under linear maps. -/
theorem phase_equivalent_map (T : X →ₗ[𝕜] Y) {f g : X}
    (h : phase_equivalent (𝕜 := 𝕜) f g) :
    phase_equivalent (𝕜 := 𝕜) (T f) (T g) := by
  obtain ⟨α, hα, rfl⟩ := h
  exact ⟨α, hα, map_smul T α g⟩

/-- Two vectors are phase equivalent if and only if their images under
an injective linear map are phase equivalent. -/
theorem phase_equivalent_map_iff (T : X →ₗ[𝕜] Y)
    (hT : Function.Injective T) (f g : X) :
    phase_equivalent (𝕜 := 𝕜) (T f) (T g) ↔
      phase_equivalent (𝕜 := 𝕜) f g := by
  constructor
  · rintro ⟨α, hα, hfg⟩
    exact ⟨α, hα, hT (hfg.trans (map_smul T α g).symm)⟩
  · exact phase_equivalent_map T

end PhaseEquivalence

section Transfer

variable {𝕜 : Type w} [RCLike 𝕜] [AddCommMonoid X] [Module 𝕜 X]
variable {Z : Type*} [AddCommMonoid Z] [Module 𝕜 Z]

/-- For an injective linear map `T`, the measurement `N ∘ T` does phase retrieval on `𝒞`
exactly when `N` does phase retrieval on `T '' 𝒞`. -/
theorem is_phase_retrievable_on_comp_iff {T : X →ₗ[𝕜] Z} (hT : Function.Injective T)
    (N : Z → Y) (𝒞 : Set X) :
    is_phase_retrievable_on (𝕜 := 𝕜) (N ∘ T) 𝒞 ↔ is_phase_retrievable_on (𝕜 := 𝕜) N (T '' 𝒞) := by
  constructor
  · rintro h _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hfg
    exact phase_equivalent_map T (h hf hg hfg)
  · intro h f hf g hg hfg
    exact (phase_equivalent_map_iff T hT f g).mp
      (h ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ hfg)

/-- For an injective linear map `T`, the measurement `N ∘ T` does phase retrieval exactly when
`N` does phase retrieval on the range of `T`. -/
theorem is_phase_retrievable_comp_iff {T : X →ₗ[𝕜] Z} (hT : Function.Injective T) (N : Z → Y) :
    is_phase_retrievable (𝕜 := 𝕜) (N ∘ T) ↔
      is_phase_retrievable_on (𝕜 := 𝕜) N (Set.range T) := by
  rw [← Set.image_univ, ← is_phase_retrievable_on_comp_iff hT]
  exact ⟨fun h _ _ _ _ hfg ↦ h hfg, fun h _ _ hfg ↦ h trivial trivial hfg⟩

end Transfer

end PhaseRetrieval
