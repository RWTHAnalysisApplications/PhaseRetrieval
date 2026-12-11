/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito, Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.Core.PhaseDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Stability of phase retrieval for general measurements

This file defines the usual notions of stable phase retrieval (SPR) for a measurement map
`M : E → R` on subsets of real or complex quasi-seminormed spaces, with quasi-seminormed values:
* Lipschitz-SPR: `inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖M f - M g‖`.
* Hölder-SPR: `inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖M f - M g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)`.

It establishes that:
* SPR extends to closures for continuous measurement maps when the quasi-seminorms
are continuous in their induced topologies; in normed spaces, continuity of `M` suffices.
* Lipschitz-SPR with constant `C` implies Hölder-SPR with constant `C ^ γ * K ^ (1 - γ)`
for every `0 < γ ≤ 1`, where `K` is a quasi-triangle constant of the domain.
In normed spaces, take `K = 1`; if `‖M f‖ ≤ ‖f‖`, the same constant `C` can be used.
* A Lipschitz measurement map invariant under unimodular scalars has an upper
phase-Lipschitz bound `‖M f - M g‖ ≤ C * inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖`.
* SPR transfers along linear maps with lower and upper norm bounds, with explicitly rescaled
constants.
-/

namespace PhaseRetrieval

variable {𝕜 E R : Type*} [RCLike 𝕜]

section QuasiSeminorm

variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [IsQuasiSeminorm E]
variable [AddCommGroup R] [Norm R]

/-! ## Lipschitz-SPR -/

/-- Lipschitz-SPR from `M` on the whole quasi-seminormed space, with `C > 0`. -/
def has_lipschitz_SPR (M : E → R) (C : ℝ) : Prop :=
  0 < C ∧ ∀ f g : E,
    inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖M f - M g‖

/-- Lipschitz-SPR from `M` on a subset `s` of a quasi-seminormed space,
with `C > 0`. -/
def has_lipschitz_SPR_on (M : E → R) (C : ℝ) (s : Set E) : Prop :=
  0 < C ∧ ∀ f ∈ s, ∀ g ∈ s,
    inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖M f - M g‖

/-- Lipschitz-SPR on the universal set is Lipschitz-SPR on the whole space. -/
theorem has_lipschitz_SPR_on_univ_iff (M : E → R) (C : ℝ) :
    has_lipschitz_SPR_on (𝕜 := 𝕜) M C Set.univ ↔
      has_lipschitz_SPR (𝕜 := 𝕜) M C := by
  simp only [has_lipschitz_SPR_on, has_lipschitz_SPR,
    Set.mem_univ, forall_const]

/-- Lipschitz-SPR passes to subsets with the same recovery constant. -/
theorem has_lipschitz_SPR_on_of_subset
    {M : E → R} {C : ℝ} {s t : Set E} (hst : s ⊆ t)
    (ht : has_lipschitz_SPR_on (𝕜 := 𝕜) M C t) :
    has_lipschitz_SPR_on (𝕜 := 𝕜) M C s :=
  ⟨ht.1, fun f hf g hg ↦ ht.2 f (hst hf) g (hst hg)⟩

/-- Increasing the recovery constant preserves Lipschitz-SPR. -/
theorem has_lipschitz_SPR_on_mono
    [IsQuasiSeminorm R] {M : E → R} {C D : ℝ} {s : Set E} (hCD : C ≤ D)
    (h : has_lipschitz_SPR_on (𝕜 := 𝕜) M C s) :
    has_lipschitz_SPR_on (𝕜 := 𝕜) M D s :=
  ⟨h.1.trans_le hCD, fun f hf g hg ↦
    (h.2 f hf g hg).trans (mul_le_mul_of_nonneg_right hCD (IsQuasiSeminorm.norm_nonneg _))⟩

/-! ## Hölder-SPR -/

/-- Hölder-SPR from `M` on the whole quasi-seminormed space,
with `C > 0` and `0 < γ ≤ 1`. -/
def has_holder_SPR (M : E → R) (C γ : ℝ) : Prop :=
  0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f g : E,
    inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖M f - M g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)

/-- Hölder-SPR from `M` on a subset `s` of a quasi-seminormed space,
with `C > 0` and `0 < γ ≤ 1`. -/
def has_holder_SPR_on (M : E → R) (C γ : ℝ) (s : Set E) : Prop :=
  0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f ∈ s, ∀ g ∈ s,
    inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖M f - M g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)

/-- Hölder-SPR on the universal set is Hölder-SPR on the whole space. -/
theorem has_holder_SPR_on_univ_iff (M : E → R) (C γ : ℝ) :
    has_holder_SPR_on (𝕜 := 𝕜) M C γ Set.univ ↔
      has_holder_SPR (𝕜 := 𝕜) M C γ := by
  simp only [has_holder_SPR_on, has_holder_SPR,
    Set.mem_univ, forall_const]

/-- Hölder-SPR passes to subsets with the same recovery constant and exponent. -/
theorem has_holder_SPR_on_of_subset
    {M : E → R} {C γ : ℝ} {s t : Set E} (hst : s ⊆ t)
    (ht : has_holder_SPR_on (𝕜 := 𝕜) M C γ t) :
    has_holder_SPR_on (𝕜 := 𝕜) M C γ s :=
  ⟨ht.1, ht.2.1, ht.2.2.1, fun f hf g hg ↦ ht.2.2.2 f (hst hf) g (hst hg)⟩

/-- Increasing the recovery constant preserves Hölder-SPR. -/
theorem has_holder_SPR_on_mono
    [IsQuasiSeminorm R] {M : E → R} {C D γ : ℝ} {s : Set E} (hCD : C ≤ D)
    (h : has_holder_SPR_on (𝕜 := 𝕜) M C γ s) :
    has_holder_SPR_on (𝕜 := 𝕜) M D γ s :=
  ⟨h.1.trans_le hCD, h.2.1, h.2.2.1, fun f hf g hg ↦
    (h.2.2.2 f hf g hg).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (IsQuasiSeminorm.norm_nonneg _) _))
        (Real.rpow_nonneg
          (add_nonneg (IsQuasiSeminorm.norm_nonneg _) (IsQuasiSeminorm.norm_nonneg _)) _))⟩

/-! ## Upper phase-Lipschitz bounds -/

/-- The measurement distance under `M` is bounded by `C > 0` times the phase distance. -/
def has_upper_phase_lipschitz_bound (M : E → R) (C : ℝ) : Prop :=
  0 < C ∧ ∀ f g : E,
    ‖M f - M g‖ ≤ C * inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖

/-- A measurement map with `‖M f - M g‖ ≤ K * ‖f - g‖` that is invariant under unimodular
scalars has upper phase-Lipschitz bound `K`. -/
theorem has_upper_phase_lipschitz_bound_of_norm_sub_le {M : E → R} {K : ℝ} (hK : 0 < K)
    (hM : ∀ f g : E, ‖M f - M g‖ ≤ K * ‖f - g‖)
    (hM_phase : ∀ (ω : 𝕜) (f : E), ‖ω‖ = 1 → M (ω • f) = M f) :
    has_upper_phase_lipschitz_bound (𝕜 := 𝕜) M K := by
  refine ⟨hK, fun f g ↦ ?_⟩
  rw [← div_le_iff₀' hK]
  refine le_csInf ⟨‖f - g‖, 1, norm_one, by rw [one_smul]⟩ ?_
  rintro d ⟨α, hα, rfl⟩
  rw [div_le_iff₀' hK, ← hM_phase α g hα]
  exact hM f (α • g)

/-! ## Comparison of stability notions -/

/-- Hölder-SPR with exponent one is Lipschitz-SPR with the same constant. -/
theorem has_holder_SPR_on_one_iff {M : E → R} {C : ℝ} {s : Set E} :
    has_holder_SPR_on (𝕜 := 𝕜) M C 1 s ↔
      has_lipschitz_SPR_on (𝕜 := 𝕜) M C s := by
  simp only [has_holder_SPR_on, has_lipschitz_SPR_on,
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

/-- Lipschitz-SPR with constant `C` implies Hölder-SPR with constant
`C ^ γ * K ^ (1 - γ)` when the domain has quasi-triangle constant `K`. -/
theorem has_holder_SPR_on_of_has_lipschitz_SPR_on_quasiSeminorm
    [IsQuasiSeminorm R]
    {M : E → R} {C K γ : ℝ} {s : Set E}
    (hK : IsQuasiTriangleConstant E K)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h : has_lipschitz_SPR_on (𝕜 := 𝕜) M C s) :
    has_holder_SPR_on (𝕜 := 𝕜) M
      (C ^ γ * K ^ (1 - γ)) γ s := by
  refine ⟨mul_pos (Real.rpow_pos_of_pos h.1 _) (Real.rpow_pos_of_pos hK.pos _),
    hγ, hγ₁, fun f hf g hg ↦ ?_⟩
  simpa only [Real.mul_rpow h.1.le (IsQuasiSeminorm.norm_nonneg _),
    Real.mul_rpow hK.nonneg
      (add_nonneg (IsQuasiSeminorm.norm_nonneg _) (IsQuasiSeminorm.norm_nonneg _)),
    mul_assoc, mul_comm, mul_left_comm] using
    le_rpow_mul_rpow (phaseDistance_nonneg (𝕜 := 𝕜) f g) (h.2 f hf g hg)
      ((phaseDistance_le_norm_sub (𝕜 := 𝕜) f g).trans (hK.norm_sub_le f g)) hγ.le hγ₁

end QuasiSeminorm

section QuasiNormDomain

variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [IsQuasiNorm E]
variable [AddCommGroup R] [Norm R]

/-- Lipschitz-SPR from a measurement map implies phase retrieval
on the same subset. -/
theorem is_phase_retrievable_on_of_has_lipschitz_SPR_on
    [NormSMulClass 𝕜 E] [IsQuasiSeminorm R]
    {M : E → R} {C : ℝ} {s : Set E}
    (h : has_lipschitz_SPR_on (𝕜 := 𝕜) M C s) :
    is_phase_retrievable_on (𝕜 := 𝕜) M s :=
  fun f hf g hg hfg ↦ (phaseDistance_eq_zero_iff (𝕜 := 𝕜) f g).mp
    (le_antisymm
      (by simpa only [hfg, sub_self, IsQuasiSeminorm.norm_zero, mul_zero] using h.2 f hf g hg)
      (phaseDistance_nonneg f g))

/-- Hölder-SPR from a measurement map implies phase retrieval
on the same subset. -/
theorem is_phase_retrievable_on_of_has_holder_SPR_on
    [NormSMulClass 𝕜 E] [IsQuasiSeminorm R]
    {M : E → R} {C γ : ℝ} {s : Set E}
    (h : has_holder_SPR_on (𝕜 := 𝕜) M C γ s) :
    is_phase_retrievable_on (𝕜 := 𝕜) M s :=
  fun f hf g hg hfg ↦ (phaseDistance_eq_zero_iff (𝕜 := 𝕜) f g).mp
    (le_antisymm
      (by simpa only [hfg, sub_self, IsQuasiSeminorm.norm_zero, Real.zero_rpow h.2.1.ne', mul_zero,
        zero_mul] using h.2.2.2 f hf g hg)
      (phaseDistance_nonneg f g))

end QuasiNormDomain

section NormedInterpolation

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup R]

/-- Lipschitz-SPR with constant `C` gives Hölder-SPR with
constant `C ^ γ` for every exponent `0 < γ ≤ 1`. -/
theorem has_holder_SPR_on_of_has_lipschitz_SPR_on
    {M : E → R} {C γ : ℝ} {s : Set E} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h : has_lipschitz_SPR_on (𝕜 := 𝕜) M C s) :
    has_holder_SPR_on (𝕜 := 𝕜) M (C ^ γ) γ s := by
  simpa only [Real.one_rpow, mul_one] using
    has_holder_SPR_on_of_has_lipschitz_SPR_on_quasiSeminorm
      (K := 1) ⟨le_rfl, fun f g ↦ by simpa only [one_mul] using norm_add_le f g⟩
      hγ hγ₁ h

/-- For a measurement map satisfying `‖M f‖ ≤ ‖f‖`, Lipschitz-SPR implies Hölder-SPR
with the same constant for every exponent `0 < γ ≤ 1`. -/
theorem has_holder_SPR_on_of_lipschitz_of_norm_le
    {M : E → R} {C γ : ℝ} {s : Set E} (hM : ∀ f : E, ‖M f‖ ≤ ‖f‖)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h : has_lipschitz_SPR_on (𝕜 := 𝕜) M C s) :
    has_holder_SPR_on (𝕜 := 𝕜) M C γ s := by
  refine ⟨h.1, hγ, hγ₁, fun f hf g hg ↦ ?_⟩
  simpa only [mul_assoc] using (h.2 f hf g hg).trans
    (mul_le_mul_of_nonneg_left
      (le_rpow_mul_rpow (norm_nonneg _) le_rfl
        ((norm_sub_le (M f) (M g)).trans (add_le_add (hM f) (hM g))) hγ.le hγ₁) h.1.le)

end NormedInterpolation

section QuasiSeminormRank

variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [IsQuasiSeminorm E]
variable [AddCommGroup R] [Norm R]

/-- Let `F` be a subspace of dimension at most one in a real or complex quasi-seminormed space.
A measurement map that scales by scalar moduli and satisfies `a * ‖f‖ ≤ ‖M f‖` on `F`
for some `a > 0` does Lipschitz-SPR on `F` with constant `1 / a`. -/
theorem has_lipschitz_SPR_on_of_rank_le_one_of_mul_norm_le
    [NormSMulClass 𝕜 E] [Module ℝ R] [NormSMulClass ℝ R]
    (M : E → R) (hM_smul : ∀ (c : 𝕜) (f : E), M (c • f) = ‖c‖ • M f)
    {a : ℝ} (ha : 0 < a) (F : Submodule 𝕜 E)
    (hM_lower : ∀ f ∈ F, a * ‖f‖ ≤ ‖M f‖) (hF : Module.rank 𝕜 F ≤ 1) :
    has_lipschitz_SPR_on (𝕜 := 𝕜) M (1 / a) (F : Set E) := by
  obtain ⟨u, huF, hu⟩ := (rank_submodule_le_one_iff F).mp hF
  refine ⟨one_div_pos.mpr ha, fun f hf g hg ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hu hf)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hu hg)
  calc
    _ ≤ |‖b‖ - ‖c‖| * ‖u‖ := phaseDistance_smul_le b c u
    _ ≤ |‖b‖ - ‖c‖| * (‖M u‖ / a) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀' ha).mpr (hM_lower u huF)) (abs_nonneg _)
    _ = _ := by
      rw [hM_smul, hM_smul, ← sub_smul, norm_smul, Real.norm_eq_abs]
      ring

/-- A measurement map that scales by scalar moduli and preserves norms gives Lipschitz-SPR
with constant one on every subspace of dimension at most one over `ℝ` or `ℂ`. -/
theorem has_lipschitz_SPR_on_of_rank_le_one
    [NormSMulClass 𝕜 E] [Module ℝ R] [NormSMulClass ℝ R]
    (M : E → R) (hM_smul : ∀ (c : 𝕜) (f : E), M (c • f) = ‖c‖ • M f)
    (hM_norm : ∀ f : E, ‖M f‖ = ‖f‖)
    (F : Submodule 𝕜 E) (hF : Module.rank 𝕜 F ≤ 1) :
    has_lipschitz_SPR_on (𝕜 := 𝕜) M 1 (F : Set E) := by
  simpa only [div_one] using
    has_lipschitz_SPR_on_of_rank_le_one_of_mul_norm_le M hM_smul zero_lt_one F
      (fun f _ ↦ by rw [one_mul, hM_norm]) hF

end QuasiSeminormRank

section QuasiSeminormClosure

variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [IsQuasiSeminorm E]
variable [NormSMulClass 𝕜 E] [AddCommGroup R] [Norm R] [IsQuasiSeminorm R]

/-- For continuous quasi-seminorms and a continuous measurement map, Lipschitz-SPR
extends to the closure in the induced topology with the same recovery constant. -/
theorem has_lipschitz_SPR_on_closure_of_continuous_norm
    (hnormE : @Continuous E ℝ (IsQuasiSeminorm.topology E) _ (fun x : E ↦ ‖x‖))
    (hnormR : @Continuous R ℝ (IsQuasiSeminorm.topology R) _ (fun y : R ↦ ‖y‖))
    {M : E → R} {C : ℝ} {s : Set E}
    (hM : @Continuous E R (IsQuasiSeminorm.topology E) (IsQuasiSeminorm.topology R) M)
    (h : has_lipschitz_SPR_on (𝕜 := 𝕜) M C s) :
    let _ : TopologicalSpace E := IsQuasiSeminorm.topology E
    has_lipschitz_SPR_on (𝕜 := 𝕜) M C (closure s) :=
  letI : TopologicalSpace E := IsQuasiSeminorm.topology E
  letI : TopologicalSpace R := IsQuasiSeminorm.topology R
  letI : IsTopologicalAddGroup R :=
    (IsQuasiSeminorm.addGroupFilterBasis R).isTopologicalAddGroup
  ⟨h.1, fun f hf g hg ↦
    closure_minimal (s := s ×ˢ s) (fun p hp ↦ h.2 p.1 hp.1 p.2 hp.2)
      (isClosed_le (continuous_phaseDistance_of_continuous_norm hnormE)
        (continuous_const.mul
          (hnormR.comp ((hM.comp continuous_fst).sub (hM.comp continuous_snd)))))
      (by simpa only [closure_prod_eq] using
        (show (f, g) ∈ closure s ×ˢ closure s from ⟨hf, hg⟩))⟩

/-- For continuous quasi-seminorms and a continuous measurement map, Hölder-SPR extends
to the closure in the induced topology with the same recovery constant and exponent. -/
theorem has_holder_SPR_on_closure_of_continuous_norm
    (hnormE : @Continuous E ℝ (IsQuasiSeminorm.topology E) _ (fun x : E ↦ ‖x‖))
    (hnormR : @Continuous R ℝ (IsQuasiSeminorm.topology R) _ (fun y : R ↦ ‖y‖))
    {M : E → R} {C γ : ℝ} {s : Set E}
    (hM : @Continuous E R (IsQuasiSeminorm.topology E) (IsQuasiSeminorm.topology R) M)
    (h : has_holder_SPR_on (𝕜 := 𝕜) M C γ s) :
    let _ : TopologicalSpace E := IsQuasiSeminorm.topology E
    has_holder_SPR_on (𝕜 := 𝕜) M C γ (closure s) :=
  letI : TopologicalSpace E := IsQuasiSeminorm.topology E
  letI : TopologicalSpace R := IsQuasiSeminorm.topology R
  letI : IsTopologicalAddGroup R :=
    (IsQuasiSeminorm.addGroupFilterBasis R).isTopologicalAddGroup
  ⟨h.1, h.2.1, h.2.2.1, fun f hf g hg ↦
    closure_minimal (s := s ×ˢ s) (fun p hp ↦ h.2.2.2 p.1 hp.1 p.2 hp.2)
      (isClosed_le (continuous_phaseDistance_of_continuous_norm hnormE)
        ((continuous_const.mul
          ((Real.continuous_rpow_const h.2.1.le).comp
            (hnormR.comp ((hM.comp continuous_fst).sub (hM.comp continuous_snd))))).mul
          ((Real.continuous_rpow_const (sub_nonneg.mpr h.2.2.1)).comp
            ((hnormE.comp continuous_fst).add (hnormE.comp continuous_snd)))))
      (by simpa only [closure_prod_eq] using
        (show (f, g) ∈ closure s ×ˢ closure s from ⟨hf, hg⟩))⟩

end QuasiSeminormClosure

section NormedClosure

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup R]

/-- For a continuous measurement map, Lipschitz-SPR extends to the closure with the same
recovery constant. -/
theorem has_lipschitz_SPR_on_closure
    {M : E → R} {C : ℝ} {s : Set E} (hM : Continuous M)
    (h : has_lipschitz_SPR_on (𝕜 := 𝕜) M C s) :
    has_lipschitz_SPR_on (𝕜 := 𝕜) M C (closure s) := by
  simpa +instances only [IsQuasiSeminorm.topology_eq] using
    has_lipschitz_SPR_on_closure_of_continuous_norm
      (by simpa +instances only [IsQuasiSeminorm.topology_eq] using
        (continuous_norm : Continuous (fun x : E ↦ ‖x‖)))
      (by simpa +instances only [IsQuasiSeminorm.topology_eq] using
        (continuous_norm : Continuous (fun y : R ↦ ‖y‖)))
      (by simpa +instances only [IsQuasiSeminorm.topology_eq] using hM) h

/-- For a continuous measurement map, Hölder-SPR extends to the closure with the same
recovery constant and exponent. -/
theorem has_holder_SPR_on_closure
    {M : E → R} {C γ : ℝ} {s : Set E} (hM : Continuous M)
    (h : has_holder_SPR_on (𝕜 := 𝕜) M C γ s) :
    has_holder_SPR_on (𝕜 := 𝕜) M C γ (closure s) := by
  simpa +instances only [IsQuasiSeminorm.topology_eq] using
    has_holder_SPR_on_closure_of_continuous_norm
      (by simpa +instances only [IsQuasiSeminorm.topology_eq] using
        (continuous_norm : Continuous (fun x : E ↦ ‖x‖)))
      (by simpa +instances only [IsQuasiSeminorm.topology_eq] using
        (continuous_norm : Continuous (fun y : R ↦ ‖y‖)))
      (by simpa +instances only [IsQuasiSeminorm.topology_eq] using hM) h

end NormedClosure

section QuasiNorm

variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [IsQuasiNorm E]
variable [AddCommGroup R] [Norm R] [IsQuasiNorm R]

/-- If `M` preserves norms and `s` contains zero and a nonzero vector, every recovery constant
`C` for Lipschitz-SPR on `s` satisfies `1 ≤ C`. -/
theorem one_le_of_has_lipschitz_SPR_on
    {M : E → R} {C : ℝ} {s : Set E} (hM : ∀ f : E, ‖M f‖ = ‖f‖)
    (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : has_lipschitz_SPR_on (𝕜 := 𝕜) M C s) : 1 ≤ C := by
  obtain ⟨f, hf, hf₀⟩ := hs
  have hMzero : M 0 = 0 := (IsQuasiNorm.norm_eq_zero_iff _).mp
    (by simpa only [IsQuasiSeminorm.norm_zero] using hM 0)
  exact one_le_of_le_mul_right₀ ((IsQuasiNorm.norm_pos_iff _).mpr hf₀)
    (by simpa only [phaseDistance_zero_right, hMzero, sub_zero, hM] using h.2 f hf 0 hzero)

/-- If `M` preserves norms and `s` contains zero and a nonzero vector, every recovery constant
`C` for Hölder-SPR on `s` satisfies `1 ≤ C`. -/
theorem one_le_of_has_holder_SPR_on
    {M : E → R} {C γ : ℝ} {s : Set E} (hM : ∀ f : E, ‖M f‖ = ‖f‖)
    (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : has_holder_SPR_on (𝕜 := 𝕜) M C γ s) : 1 ≤ C := by
  obtain ⟨f, hf, hf₀⟩ := hs
  have hMzero : M 0 = 0 := (IsQuasiNorm.norm_eq_zero_iff _).mp
    (by simpa only [IsQuasiSeminorm.norm_zero] using hM 0)
  have hpow : ‖f‖ ^ γ * ‖f‖ ^ (1 - γ) = ‖f‖ := by
    simpa only [Real.rpow_one] using
      (Real.rpow_of_add_eq (IsQuasiSeminorm.norm_nonneg f) one_ne_zero
        (show γ + (1 - γ) = 1 by ring)).symm
  exact one_le_of_le_mul_right₀ ((IsQuasiNorm.norm_pos_iff _).mpr hf₀)
    (by simpa only [phaseDistance_zero_right, hMzero, sub_zero, hM, IsQuasiSeminorm.norm_zero,
      add_zero, mul_assoc, hpow] using h.2.2.2 f hf 0 hzero)

end QuasiNorm

section QuasiSeminormTransfer

variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [IsQuasiSeminorm E]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Norm F] [IsQuasiSeminorm F]
variable [AddCommGroup R] [Norm R]

/-! ## Transfer along linear maps -/

private lemma rpow_le_rpow_mul_rpow {x y c p : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (h : x ≤ c * y) (hy : 0 ≤ y) : x ^ p ≤ c ^ p * y ^ p := by
  rw [← Real.mul_rpow hc hy]
  exact Real.rpow_le_rpow hx h hp

/-- If `a * ‖x‖ ≤ ‖T x‖` with `a > 0` and `N` does `C`-Lipschitz-SPR on `T '' s`, then `N ∘ T`
does `(C / a)`-Lipschitz-SPR on `s`. -/
theorem has_lipschitz_SPR_on_comp {T : E →ₗ[𝕜] F} {N : F → R} {a C : ℝ} {s : Set E}
    (ha : 0 < a) (hT : ∀ x : E, a * ‖x‖ ≤ ‖T x‖)
    (h : has_lipschitz_SPR_on (𝕜 := 𝕜) N C (T '' s)) :
    has_lipschitz_SPR_on (𝕜 := 𝕜) (N ∘ T) (C / a) s := by
  refine ⟨div_pos h.1 ha, fun f hf g hg ↦ ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' ha]
  exact (mul_phaseDistance_le_phaseDistance_map ha hT f g).trans
    (h.2 _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩)

/-- If `‖T x‖ ≤ b * ‖x‖` with `b > 0` and `N ∘ T` does `C`-Lipschitz-SPR on `s`, then `N` does
`(C * b)`-Lipschitz-SPR on `T '' s`. -/
theorem has_lipschitz_SPR_on_image {T : E →ₗ[𝕜] F} {N : F → R} {b C : ℝ} {s : Set E}
    (hb : 0 < b) (hT : ∀ x : E, ‖T x‖ ≤ b * ‖x‖)
    (h : has_lipschitz_SPR_on (𝕜 := 𝕜) (N ∘ T) C s) :
    has_lipschitz_SPR_on (𝕜 := 𝕜) N (C * b) (T '' s) := by
  refine ⟨mul_pos h.1 hb, ?_⟩
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  calc
    _ ≤ b * inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ := phaseDistance_map_le_mul hb hT f g
    _ ≤ b * (C * ‖N (T f) - N (T g)‖) := mul_le_mul_of_nonneg_left (h.2 f hf g hg) hb.le
    _ = C * b * ‖N (T f) - N (T g)‖ := by ring

/-- Two-sided positive norm bounds make existence of a Lipschitz-SPR constant
equivalent on a signal set and its image. -/
theorem exists_has_lipschitz_SPR_on_comp_iff (T : E →ₗ[𝕜] F) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hT_lower : ∀ f : E, a * ‖f‖ ≤ ‖T f‖)
    (hT_upper : ∀ f : E, ‖T f‖ ≤ b * ‖f‖)
    (M : F → R) (s : Set E) :
    (∃ C : ℝ, has_lipschitz_SPR_on (𝕜 := 𝕜) (M ∘ T) C s) ↔
      ∃ C : ℝ, has_lipschitz_SPR_on (𝕜 := 𝕜) M C (T '' s) := by
  exact ⟨fun ⟨C, h⟩ ↦ ⟨_, has_lipschitz_SPR_on_image (T := T) hb hT_upper h⟩,
    fun ⟨C, h⟩ ↦ ⟨_, has_lipschitz_SPR_on_comp (T := T) ha hT_lower h⟩⟩

/-- Two-sided positive norm bounds identify existence of Lipschitz-SPR through a
linear map with existence of Lipschitz-SPR on its range. -/
theorem exists_has_lipschitz_SPR_comp_iff (T : E →ₗ[𝕜] F) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hT_lower : ∀ f : E, a * ‖f‖ ≤ ‖T f‖)
    (hT_upper : ∀ f : E, ‖T f‖ ≤ b * ‖f‖)
    (M : F → R) :
    (∃ C : ℝ, has_lipschitz_SPR (𝕜 := 𝕜) (M ∘ T) C) ↔
      ∃ C : ℝ, has_lipschitz_SPR_on (𝕜 := 𝕜) M C (LinearMap.range T : Set F) := by
  simpa only [has_lipschitz_SPR_on_univ_iff, Set.image_univ, LinearMap.coe_range] using
    exists_has_lipschitz_SPR_on_comp_iff T ha hb hT_lower hT_upper M Set.univ

/-- Norm-preserving linear maps preserve Lipschitz-SPR with the same constant. -/
theorem has_lipschitz_SPR_on_comp_iff_of_norm_map (T : E →ₗ[𝕜] F)
    (hT : ∀ f : E, ‖T f‖ = ‖f‖) (M : F → R) (C : ℝ) (s : Set E) :
    has_lipschitz_SPR_on (𝕜 := 𝕜) (M ∘ T) C s ↔
      has_lipschitz_SPR_on (𝕜 := 𝕜) M C (T '' s) := by
  simp only [has_lipschitz_SPR_on, Set.forall_mem_image,
    phaseDistance_map_eq_of_norm_map hT, Function.comp_apply]

/-- If `a * ‖x‖ ≤ ‖T x‖ ≤ b * ‖x‖` with `a, b > 0` and `N` does `(C, γ)`-Hölder-SPR on `T '' s`,
then `N ∘ T` does `(C * b ^ (1 - γ) / a, γ)`-Hölder-SPR on `s`. -/
theorem has_holder_SPR_on_comp [IsQuasiSeminorm R] {T : E →ₗ[𝕜] F} {N : F → R}
    {a b C γ : ℝ} {s : Set E} (ha : 0 < a) (hb : 0 < b) (hTa : ∀ x : E, a * ‖x‖ ≤ ‖T x‖)
    (hTb : ∀ x : E, ‖T x‖ ≤ b * ‖x‖) (h : has_holder_SPR_on (𝕜 := 𝕜) N C γ (T '' s)) :
    has_holder_SPR_on (𝕜 := 𝕜) (N ∘ T) (C * b ^ (1 - γ) / a) γ s := by
  refine ⟨div_pos (mul_pos h.1 (Real.rpow_pos_of_pos hb _)) ha, h.2.1, h.2.2.1,
    fun f hf g hg ↦ ?_⟩
  have hnorm : (‖T f‖ + ‖T g‖) ^ (1 - γ) ≤ b ^ (1 - γ) * (‖f‖ + ‖g‖) ^ (1 - γ) :=
    rpow_le_rpow_mul_rpow (add_nonneg (IsQuasiSeminorm.norm_nonneg _)
      (IsQuasiSeminorm.norm_nonneg _)) hb.le (sub_nonneg.2 h.2.2.1)
      (by rw [mul_add]; exact add_le_add (hTb f) (hTb g))
      (add_nonneg (IsQuasiSeminorm.norm_nonneg _) (IsQuasiSeminorm.norm_nonneg _))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' ha]
  calc
    _ ≤ inf_{‖ω : 𝕜‖ = 1} ‖T f - ω • T g‖ := mul_phaseDistance_le_phaseDistance_map ha hTa f g
    _ ≤ C * ‖N (T f) - N (T g)‖ ^ γ * (‖T f‖ + ‖T g‖) ^ (1 - γ) :=
      h.2.2.2 _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    _ ≤ C * ‖N (T f) - N (T g)‖ ^ γ * (b ^ (1 - γ) * (‖f‖ + ‖g‖) ^ (1 - γ)) :=
      mul_le_mul_of_nonneg_left hnorm
        (mul_nonneg h.1.le (Real.rpow_nonneg (IsQuasiSeminorm.norm_nonneg _) _))
    _ = _ := by rw [Function.comp_apply, Function.comp_apply]; ring

/-- If `a * ‖x‖ ≤ ‖T x‖ ≤ b * ‖x‖` with `a, b > 0` and `N ∘ T` does `(C, γ)`-Hölder-SPR on `s`,
then `N` does `(C * b / a ^ (1 - γ), γ)`-Hölder-SPR on `T '' s`. -/
theorem has_holder_SPR_on_image [IsQuasiSeminorm R] {T : E →ₗ[𝕜] F} {N : F → R}
    {a b C γ : ℝ} {s : Set E} (ha : 0 < a) (hb : 0 < b) (hTa : ∀ x : E, a * ‖x‖ ≤ ‖T x‖)
    (hTb : ∀ x : E, ‖T x‖ ≤ b * ‖x‖) (h : has_holder_SPR_on (𝕜 := 𝕜) (N ∘ T) C γ s) :
    has_holder_SPR_on (𝕜 := 𝕜) N (C * b / a ^ (1 - γ)) γ (T '' s) := by
  have hp : 0 ≤ 1 - γ := sub_nonneg.2 h.2.2.1
  have hap : 0 < a ^ (1 - γ) := Real.rpow_pos_of_pos ha _
  refine ⟨div_pos (mul_pos h.1 hb) hap, h.2.1, h.2.2.1, ?_⟩
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  have hnorm : (‖f‖ + ‖g‖) ^ (1 - γ) ≤ (a ^ (1 - γ))⁻¹ * (‖T f‖ + ‖T g‖) ^ (1 - γ) := by
    rw [← Real.inv_rpow ha.le]
    refine rpow_le_rpow_mul_rpow (add_nonneg (IsQuasiSeminorm.norm_nonneg _)
      (IsQuasiSeminorm.norm_nonneg _)) (inv_nonneg.2 ha.le) hp ?_
      (add_nonneg (IsQuasiSeminorm.norm_nonneg _) (IsQuasiSeminorm.norm_nonneg _))
    rw [← div_eq_inv_mul, le_div_iff₀' ha, mul_add]
    exact add_le_add (hTa f) (hTa g)
  calc
    _ ≤ b * inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ := phaseDistance_map_le_mul hb hTb f g
    _ ≤ b * (C * ‖N (T f) - N (T g)‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)) :=
      mul_le_mul_of_nonneg_left (h.2.2.2 f hf g hg) hb.le
    _ ≤ b * (C * ‖N (T f) - N (T g)‖ ^ γ *
        ((a ^ (1 - γ))⁻¹ * (‖T f‖ + ‖T g‖) ^ (1 - γ))) := by
      gcongr
      exact mul_nonneg h.1.le (Real.rpow_nonneg (IsQuasiSeminorm.norm_nonneg _) _)
    _ = _ := by ring

variable [IsQuasiSeminorm R]

/-- Two-sided positive norm bounds make existence of a Hölder-SPR constant
equivalent on a signal set and its image, with the same exponent. -/
theorem exists_has_holder_SPR_on_comp_iff (T : E →ₗ[𝕜] F) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hT_lower : ∀ f : E, a * ‖f‖ ≤ ‖T f‖)
    (hT_upper : ∀ f : E, ‖T f‖ ≤ b * ‖f‖)
    (M : F → R) (γ : ℝ) (s : Set E) :
    (∃ C : ℝ, has_holder_SPR_on (𝕜 := 𝕜) (M ∘ T) C γ s) ↔
      ∃ C : ℝ, has_holder_SPR_on (𝕜 := 𝕜) M C γ (T '' s) := by
  exact ⟨fun ⟨C, h⟩ ↦ ⟨_, has_holder_SPR_on_image (T := T) ha hb hT_lower hT_upper h⟩,
    fun ⟨C, h⟩ ↦ ⟨_, has_holder_SPR_on_comp (T := T) ha hb hT_lower hT_upper h⟩⟩

/-- Two-sided positive norm bounds identify existence of Hölder-SPR through a
linear map with existence of Hölder-SPR on its range, with the same exponent. -/
theorem exists_has_holder_SPR_comp_iff (T : E →ₗ[𝕜] F) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hT_lower : ∀ f : E, a * ‖f‖ ≤ ‖T f‖)
    (hT_upper : ∀ f : E, ‖T f‖ ≤ b * ‖f‖)
    (M : F → R) (γ : ℝ) :
    (∃ C : ℝ, has_holder_SPR (𝕜 := 𝕜) (M ∘ T) C γ) ↔
      ∃ C : ℝ,
        has_holder_SPR_on (𝕜 := 𝕜) M C γ (LinearMap.range T : Set F) := by
  simpa only [has_holder_SPR_on_univ_iff, Set.image_univ, LinearMap.coe_range] using
    exists_has_holder_SPR_on_comp_iff T ha hb hT_lower hT_upper M γ Set.univ

/-- Norm-preserving linear maps preserve Hölder-SPR with the same constant and exponent. -/
theorem has_holder_SPR_on_comp_iff_of_norm_map (T : E →ₗ[𝕜] F)
    (hT : ∀ f : E, ‖T f‖ = ‖f‖)
    (M : F → R) (C γ : ℝ) (s : Set E) :
    has_holder_SPR_on (𝕜 := 𝕜) (M ∘ T) C γ s ↔
      has_holder_SPR_on (𝕜 := 𝕜) M C γ (T '' s) := by
  have hT_lower : ∀ f : E, 1 * ‖f‖ ≤ ‖T f‖ :=
    fun f ↦ le_of_eq ((one_mul _).trans (hT f).symm)
  have hT_upper : ∀ f : E, ‖T f‖ ≤ 1 * ‖f‖ :=
    fun f ↦ le_of_eq ((hT f).trans (one_mul _).symm)
  exact ⟨fun h ↦ by
    simpa only [mul_one, Real.one_rpow, div_one] using
      has_holder_SPR_on_image (T := T) zero_lt_one zero_lt_one hT_lower hT_upper h,
    fun h ↦ by
      simpa only [Real.one_rpow, mul_one, div_one] using
        has_holder_SPR_on_comp (T := T) zero_lt_one zero_lt_one hT_lower hT_upper h⟩

end QuasiSeminormTransfer

end PhaseRetrieval
