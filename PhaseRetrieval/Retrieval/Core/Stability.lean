/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.PhaseDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Stability of phase retrieval for general measurements

Lipschitz and Hölder-stable phase retrieval from a measurement map `M : E → R`,
on subsets of real or complex normed spaces, with values in a normed additive commutative
group. Additional properties of the measurement map are assumed in individual results.
-/

open scoped NNReal

namespace PhaseRetrieval

variable {𝕜 E R : Type*} [RCLike 𝕜]

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup R]

/-- Lipschitz-stable phase retrieval from `M` on the whole normed space, with `C > 0`. -/
def has_lipschitz_stable_phase_retrieval (M : E → R) (C : ℝ) : Prop :=
  0 < C ∧ ∀ f g : E,
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖M f - M g‖

/-- Lipschitz-stable phase retrieval from `M` on a subset `s` of a normed space, with `C > 0`. -/
def has_lipschitz_stable_phase_retrieval_on (M : E → R) (C : ℝ) (s : Set E) : Prop :=
  0 < C ∧ ∀ f ∈ s, ∀ g ∈ s,
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖M f - M g‖

/-- Hölder-stable phase retrieval from `M` on the whole normed space,
with `C > 0` and `0 < γ ≤ 1`. -/
def has_holder_stable_phase_retrieval (M : E → R) (C γ : ℝ) : Prop :=
  0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f g : E,
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
      C * ‖M f - M g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)

/-- Hölder-stable phase retrieval from `M` on a subset `s` of a normed space,
with `C > 0` and `0 < γ ≤ 1`. -/
def has_holder_stable_phase_retrieval_on (M : E → R) (C γ : ℝ) (s : Set E) : Prop :=
  0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f ∈ s, ∀ g ∈ s,
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
      C * ‖M f - M g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)

/-- The measurement distance under `M` is bounded by `C > 0` times the phase distance. -/
def has_upper_phase_lipschitz_bound (M : E → R) (C : ℝ) : Prop :=
  0 < C ∧ ∀ f g : E,
    ‖M f - M g‖ ≤ C * min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖

/-- Lipschitz stability on the universal set is stability on the whole space. -/
theorem has_lipschitz_stable_phase_retrieval_on_univ_iff (M : E → R) (C : ℝ) :
    has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M C Set.univ ↔
      has_lipschitz_stable_phase_retrieval (𝕜 := 𝕜) M C := by
  simp only [has_lipschitz_stable_phase_retrieval_on, has_lipschitz_stable_phase_retrieval,
    Set.mem_univ, forall_const]

/-- Hölder stability on the universal set is stability on the whole space. -/
theorem has_holder_stable_phase_retrieval_on_univ_iff (M : E → R) (C γ : ℝ) :
    has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M C γ Set.univ ↔
      has_holder_stable_phase_retrieval (𝕜 := 𝕜) M C γ := by
  simp only [has_holder_stable_phase_retrieval_on, has_holder_stable_phase_retrieval,
    Set.mem_univ, forall_const]

/-- Lipschitz stability passes to subsets with the same recovery constant. -/
theorem has_lipschitz_stable_phase_retrieval_on_of_subset
    {M : E → R} {C : ℝ} {s t : Set E} (hst : s ⊆ t)
    (ht : has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M C t) :
    has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M C s :=
  ⟨ht.1, fun f hf g hg ↦ ht.2 f (hst hf) g (hst hg)⟩

/-- Hölder stability passes to subsets with the same recovery constant and exponent. -/
theorem has_holder_stable_phase_retrieval_on_of_subset
    {M : E → R} {C γ : ℝ} {s t : Set E} (hst : s ⊆ t)
    (ht : has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M C γ t) :
    has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M C γ s :=
  ⟨ht.1, ht.2.1, ht.2.2.1, fun f hf g hg ↦ ht.2.2.2 f (hst hf) g (hst hg)⟩

/-- Lipschitz-stable phase retrieval from a measurement map implies phase retrieval
on the same subset. -/
theorem is_phase_retrievable_on_of_has_lipschitz_stable_phase_retrieval_on
    {M : E → R} {C : ℝ} {s : Set E}
    (h : has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M C s) :
    is_phase_retrievable_on (𝕜 := 𝕜) M s :=
  fun f hf g hg hfg ↦ (phaseDistance_eq_zero_iff (𝕜 := 𝕜) f g).mp
    (le_antisymm
      (by simpa only [hfg, sub_self, norm_zero, mul_zero] using h.2 f hf g hg)
      (phaseDistance_nonneg f g))

/-- Hölder-stable phase retrieval from a measurement map implies phase retrieval
on the same subset. -/
theorem is_phase_retrievable_on_of_has_holder_stable_phase_retrieval_on
    {M : E → R} {C γ : ℝ} {s : Set E}
    (h : has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M C γ s) :
    is_phase_retrievable_on (𝕜 := 𝕜) M s :=
  fun f hf g hg hfg ↦ (phaseDistance_eq_zero_iff (𝕜 := 𝕜) f g).mp
    (le_antisymm
      (by simpa only [hfg, sub_self, norm_zero, Real.zero_rpow h.2.1.ne', mul_zero,
        zero_mul] using h.2.2.2 f hf g hg)
      (phaseDistance_nonneg f g))

/-- Increasing the recovery constant preserves Lipschitz stability. -/
theorem has_lipschitz_stable_phase_retrieval_on_mono
    {M : E → R} {C D : ℝ} {s : Set E} (hCD : C ≤ D)
    (h : has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M C s) :
    has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M D s :=
  ⟨h.1.trans_le hCD, fun f hf g hg ↦
    (h.2 f hf g hg).trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg _))⟩

/-- Increasing the recovery constant preserves Hölder stability. -/
theorem has_holder_stable_phase_retrieval_on_mono
    {M : E → R} {C D γ : ℝ} {s : Set E} (hCD : C ≤ D)
    (h : has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M C γ s) :
    has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M D γ s :=
  ⟨h.1.trans_le hCD, h.2.1, h.2.2.1, fun f hf g hg ↦
    (h.2.2.2 f hf g hg).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _))⟩

/-- Hölder stability with exponent one is Lipschitz stability with the same constant. -/
theorem has_holder_stable_phase_retrieval_on_one_iff {M : E → R} {C : ℝ} {s : Set E} :
    has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M C 1 s ↔
      has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M C s := by
  simp only [has_holder_stable_phase_retrieval_on, has_lipschitz_stable_phase_retrieval_on,
    zero_lt_one, le_refl, Real.rpow_one, sub_self, Real.rpow_zero, mul_one, true_and]

private lemma le_rpow_mul_rpow {d a b γ : ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hb : d ≤ b) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) : d ≤ a ^ γ * b ^ (1 - γ) := by
  calc
    d = d ^ γ * d ^ (1 - γ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_of_add_eq hd one_ne_zero (show γ + (1 - γ) = 1 by ring)
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hd ha hγ)
      (Real.rpow_le_rpow hd hb (sub_nonneg.mpr hγ₁))
      (Real.rpow_nonneg hd _) (Real.rpow_nonneg (hd.trans ha) _)

/-- Lipschitz stability with constant `C` gives Hölder-stable phase retrieval with
constant `C ^ γ` for every exponent `0 < γ ≤ 1`. -/
theorem has_holder_stable_phase_retrieval_on_of_has_lipschitz_stable_phase_retrieval_on
    {M : E → R} {C γ : ℝ} {s : Set E} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h : has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M C s) :
    has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M (C ^ γ) γ s := by
  refine ⟨Real.rpow_pos_of_pos h.1 γ, hγ, hγ₁, fun f hf g hg ↦ ?_⟩
  simpa only [Real.mul_rpow h.1.le (norm_nonneg _)] using
    le_rpow_mul_rpow (phaseDistance_nonneg (𝕜 := 𝕜) f g) (h.2 f hf g hg)
      ((phaseDistance_le_norm_sub (𝕜 := 𝕜) f g).trans (norm_sub_le f g)) hγ.le hγ₁

/-- For a measurement map satisfying `‖M f‖ ≤ ‖f‖`, Lipschitz stability implies Hölder-stable
phase retrieval with the same constant for every exponent `0 < γ ≤ 1`. -/
theorem has_holder_stable_phase_retrieval_on_of_lipschitz_of_norm_le
    {M : E → R} {C γ : ℝ} {s : Set E} (hM : ∀ f : E, ‖M f‖ ≤ ‖f‖)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h : has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M C s) :
    has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M C γ s := by
  refine ⟨h.1, hγ, hγ₁, fun f hf g hg ↦ ?_⟩
  simpa only [mul_assoc] using (h.2 f hf g hg).trans
    (mul_le_mul_of_nonneg_left
      (le_rpow_mul_rpow (norm_nonneg _) le_rfl
        ((norm_sub_le (M f) (M g)).trans (add_le_add (hM f) (hM g))) hγ.le hγ₁) h.1.le)

/-- A measurement map that scales by scalar norms and preserves norms gives Lipschitz stability
with constant one on every subspace of dimension at most one over `ℝ` or `ℂ`. -/
theorem has_lipschitz_stable_phase_retrieval_on_of_rank_le_one [NormedSpace ℝ R]
    (M : E → R) (hM_smul : ∀ (a : 𝕜) (f : E), M (a • f) = ‖a‖ • M f)
    (hM_norm : ∀ f : E, ‖M f‖ = ‖f‖)
    (F : Submodule 𝕜 E) (hF : Module.rank 𝕜 F ≤ 1) :
    has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M 1 (F : Set E) := by
  obtain ⟨u, _, hu⟩ := (rank_submodule_le_one_iff F).mp hF
  refine ⟨zero_lt_one, fun f hf g hg ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hu hf)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hu hg)
  simpa only [one_mul, hM_smul, ← sub_smul, norm_smul, Real.norm_eq_abs, hM_norm]
    using phaseDistance_smul_le a b u

/-- For a continuous measurement map, Lipschitz stability extends to the closure with the same
recovery constant. -/
theorem has_lipschitz_stable_phase_retrieval_on_closure
    {M : E → R} {C : ℝ} {s : Set E} (hM : Continuous M)
    (h : has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M C s) :
    has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M C (closure s) := by
  refine ⟨h.1, fun f hf g hg ↦ ?_⟩
  exact closure_minimal (s := s ×ˢ s) (fun p hp ↦ h.2 p.1 hp.1 p.2 hp.2)
    (isClosed_le continuous_phaseDistance
      (continuous_const.mul ((hM.comp continuous_fst).sub (hM.comp continuous_snd)).norm))
    (by simpa only [closure_prod_eq] using
      (show (f, g) ∈ closure s ×ˢ closure s from ⟨hf, hg⟩))

/-- For a continuous measurement map, Hölder stability extends to the closure with the same
recovery constant and exponent. -/
theorem has_holder_stable_phase_retrieval_on_closure
    {M : E → R} {C γ : ℝ} {s : Set E} (hM : Continuous M)
    (h : has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M C γ s) :
    has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M C γ (closure s) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun f hf g hg ↦ ?_⟩
  exact closure_minimal (s := s ×ˢ s) (fun p hp ↦ h.2.2.2 p.1 hp.1 p.2 hp.2)
    (isClosed_le continuous_phaseDistance
      ((continuous_const.mul
        ((Real.continuous_rpow_const h.2.1.le).comp
          ((hM.comp continuous_fst).sub (hM.comp continuous_snd)).norm)).mul
        ((Real.continuous_rpow_const (sub_nonneg.mpr h.2.2.1)).comp
          (continuous_fst.norm.add continuous_snd.norm))))
    (by simpa only [closure_prod_eq] using
      (show (f, g) ∈ closure s ×ˢ closure s from ⟨hf, hg⟩))

/-- If `M` preserves norms and `s` contains zero and a nonzero vector, every recovery constant
`C` for Lipschitz-stable phase retrieval on `s` satisfies `1 ≤ C`. -/
theorem one_le_of_has_lipschitz_stable_phase_retrieval_on
    {M : E → R} {C : ℝ} {s : Set E} (hM : ∀ f : E, ‖M f‖ = ‖f‖)
    (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) M C s) : 1 ≤ C := by
  obtain ⟨f, hf, hf₀⟩ := hs
  have hMzero : M 0 = 0 := norm_eq_zero.mp (by simpa only [norm_zero] using hM 0)
  exact one_le_of_le_mul_right₀ (norm_pos_iff.mpr hf₀)
    (by simpa only [phaseDistance_zero_right, hMzero, sub_zero, hM] using h.2 f hf 0 hzero)

/-- If `M` preserves norms and `s` contains zero and a nonzero vector, every recovery constant
`C` for Hölder-stable phase retrieval on `s` satisfies `1 ≤ C`. -/
theorem one_le_of_has_holder_stable_phase_retrieval_on
    {M : E → R} {C γ : ℝ} {s : Set E} (hM : ∀ f : E, ‖M f‖ = ‖f‖)
    (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) M C γ s) : 1 ≤ C := by
  obtain ⟨f, hf, hf₀⟩ := hs
  have hMzero : M 0 = 0 := norm_eq_zero.mp (by simpa only [norm_zero] using hM 0)
  have hpow : ‖f‖ ^ γ * ‖f‖ ^ (1 - γ) = ‖f‖ := by
    simpa only [Real.rpow_one] using
      (Real.rpow_of_add_eq (norm_nonneg f) one_ne_zero
        (show γ + (1 - γ) = 1 by ring)).symm
  exact one_le_of_le_mul_right₀ (norm_pos_iff.mpr hf₀)
    (by simpa only [phaseDistance_zero_right, hMzero, sub_zero, hM, norm_zero,
      add_zero, mul_assoc, hpow] using h.2.2.2 f hf 0 hzero)

/-- A `K`-Lipschitz measurement map that is invariant under unimodular scalars has upper
phase-Lipschitz bound `K`. -/
theorem has_upper_phase_lipschitz_bound_of_lipschitzWith {M : E → R} {K : ℝ≥0} (hK : 0 < K)
    (hM : LipschitzWith K M) (hM_phase : ∀ (ω : 𝕜) (f : E), ‖ω‖ = 1 → M (ω • f) = M f) :
    has_upper_phase_lipschitz_bound (𝕜 := 𝕜) M K := by
  refine ⟨hK, fun f g ↦ ?_⟩
  obtain ⟨α, hα, hmin⟩ := exists_phaseDistance_eq_norm_sub_smul (𝕜 := 𝕜) f g
  rw [hmin, ← hM_phase α g hα, ← dist_eq_norm, ← dist_eq_norm]
  exact hM.dist_le_mul f (α • g)

end PhaseRetrieval
