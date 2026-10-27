/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen, Jesús Illescas-Fiorito
-/
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Abstract phase retrieval

Basic predicates describing measurements that recover signals up to an ambiguity relation,
and the phase distance between vectors in real or complex normed spaces.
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

section PhaseDistance

variable {𝕜 E : Type*}
variable [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The phase distance between two vectors is the infimum of the distances
from one to any phase equivalent vector. -/
noncomputable def phaseDistance (f g : E) : ℝ :=
  sInf {d : ℝ | ∃ α : 𝕜, ‖α‖ = 1 ∧ d = ‖f - α • g‖}

/-- The phase distance between two vectors is nonnegative. -/
theorem phaseDistance_nonneg (f g : E) :
    0 ≤ phaseDistance (𝕜 := 𝕜) f g := by
  unfold phaseDistance
  apply Real.sInf_nonneg
  rintro d ⟨α, hα, rfl⟩
  exact norm_nonneg _

/-- Phase distance is bounded by the distance to any unimodular scalar multiple. -/
theorem phaseDistance_le_norm_sub_smul (f g : E) {α : 𝕜} (hα : ‖α‖ = 1) :
    phaseDistance (𝕜 := 𝕜) f g ≤ ‖f - α • g‖ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d ⟨α, hα, rfl⟩
    exact norm_nonneg _
  · exact ⟨α, hα, rfl⟩

/-- Phase distance is bounded by the norm of the difference. -/
theorem phaseDistance_le_norm_sub (f g : E) :
    phaseDistance (𝕜 := 𝕜) f g ≤ ‖f - g‖ := by
  simpa only [one_smul] using
    phaseDistance_le_norm_sub_smul (𝕜 := 𝕜) f g (α := 1) norm_one

/-- The phase distance from a vector to itself is zero. -/
@[simp] theorem phaseDistance_self (f : E) : phaseDistance (𝕜 := 𝕜) f f = 0 := by
  exact le_antisymm
    (by simpa only [sub_self, norm_zero] using phaseDistance_le_norm_sub (𝕜 := 𝕜) f f)
    (phaseDistance_nonneg f f)

/-- The phase distance is attained by a unimodular scalar multiple. -/
theorem exists_phaseDistance_eq_norm_sub_smul (f g : E) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ phaseDistance (𝕜 := 𝕜) f g = ‖f - α • g‖ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨α, hα, hmin⟩ := (isCompact_sphere (0 : 𝕜) 1).exists_isMinOn
    ⟨1, by simp only [Metric.mem_sphere, dist_zero_right, norm_one]⟩
    (f := fun α : 𝕜 ↦ ‖f - α • g‖)
    (continuous_const.sub (continuous_id.smul continuous_const)).norm.continuousOn
  simp only [Metric.mem_sphere, dist_zero_right] at hα
  refine ⟨α, hα, le_antisymm (phaseDistance_le_norm_sub_smul f g hα) ?_⟩
  apply le_csInf
  · exact ⟨‖f - α • g‖, α, hα, rfl⟩
  · rintro d ⟨β, hβ, rfl⟩
    exact hmin (by simpa only [Metric.mem_sphere, dist_zero_right] using hβ)

/-- Two vectors have zero phase distance exactly when they are phase equivalent. -/
@[simp] theorem phaseDistance_eq_zero_iff (f g : E) :
    phaseDistance (𝕜 := 𝕜) f g = 0 ↔ phase_equivalent (𝕜 := 𝕜) f g := by
  constructor
  · intro h
    obtain ⟨α, hα, hfg⟩ := exists_phaseDistance_eq_norm_sub_smul (𝕜 := 𝕜) f g
    exact ⟨α, hα, sub_eq_zero.mp (norm_eq_zero.mp (hfg.symm.trans h))⟩
  · rintro ⟨α, hα, hfg⟩
    exact le_antisymm
      (by simpa only [hfg, sub_self, norm_zero] using phaseDistance_le_norm_sub_smul f g hα)
      (phaseDistance_nonneg f g)

/-- Phase distance is symmetric. -/
theorem phaseDistance_comm (f g : E) :
    phaseDistance (𝕜 := 𝕜) f g = phaseDistance (𝕜 := 𝕜) g f := by
  suffices h : ∀ f g : E, phaseDistance (𝕜 := 𝕜) f g ≤ phaseDistance (𝕜 := 𝕜) g f from
    le_antisymm (h f g) (h g f)
  intro f g
  obtain ⟨α, hα, hfg⟩ := exists_phaseDistance_eq_norm_sub_smul (𝕜 := 𝕜) g f
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)
  calc
    phaseDistance (𝕜 := 𝕜) f g ≤ ‖f - α⁻¹ • g‖ :=
      phaseDistance_le_norm_sub_smul f g (by rw [norm_inv, hα, inv_one])
    _ = ‖α • (f - α⁻¹ • g)‖ := by rw [norm_smul, hα, one_mul]
    _ = phaseDistance (𝕜 := 𝕜) g f := by
      rw [smul_sub, smul_inv_smul₀ hα0, norm_sub_rev, hfg]

/-- The phase distance from a vector to zero is its norm. -/
@[simp] theorem phaseDistance_zero_right (f : E) :
    phaseDistance (𝕜 := 𝕜) f 0 = ‖f‖ := by
  apply le_antisymm
  · simpa only [sub_zero] using phaseDistance_le_norm_sub (𝕜 := 𝕜) f 0
  · unfold phaseDistance
    apply le_csInf
    · exact ⟨‖f‖, 1, norm_one, by rw [smul_zero, sub_zero]⟩
    · rintro d ⟨α, hα, rfl⟩
      rw [smul_zero, sub_zero]

/-- The phase distance from zero to a vector is its norm. -/
@[simp] theorem phaseDistance_zero_left (f : E) :
    phaseDistance (𝕜 := 𝕜) 0 f = ‖f‖ := by
  rw [phaseDistance_comm, phaseDistance_zero_right]

/-- Perturbing either vector changes phase distance by at most the corresponding norm
distances. -/
theorem phaseDistance_le_norm_sub_add_phaseDistance_add_norm_sub
    (f f' g g' : E) :
    phaseDistance (𝕜 := 𝕜) f g ≤
      ‖f - f'‖ + phaseDistance (𝕜 := 𝕜) f' g' + ‖g - g'‖ := by
  have haux : phaseDistance (𝕜 := 𝕜) f g - (‖f - f'‖ + ‖g - g'‖) ≤
      phaseDistance (𝕜 := 𝕜) f' g' := by
    change phaseDistance (𝕜 := 𝕜) f g - (‖f - f'‖ + ‖g - g'‖) ≤
      sInf {d : ℝ | ∃ α : 𝕜, ‖α‖ = 1 ∧ d = ‖f' - α • g'‖}
    apply le_csInf
    · exact ⟨‖f' - g'‖, 1, norm_one, by simp only [one_smul]⟩
    · rintro d ⟨α, hα, rfl⟩
      have hphase := phaseDistance_le_norm_sub_smul (𝕜 := 𝕜) f g hα
      have hnorm : ‖f - α • g‖ ≤ ‖f - f'‖ + ‖f' - α • g'‖ + ‖g - g'‖ := by
        simpa only [dist_eq_norm, ← smul_sub, norm_smul, hα, one_mul,
          norm_sub_rev g' g] using dist_triangle4 f f' (α • g') (α • g)
      linarith
  linarith

end PhaseDistance

end PhaseRetrieval
