/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.BanachLattices.Real.Disjointness
import BanLat.Normed

/-!
# Stability of phase retrieval in real normed vector lattices

This file introduces **C-Lipschitz-stable phase retrieval**, expressed by
`min ‖f - g‖ ‖f + g‖ ≤ C * ‖|f| - |g|‖`,
and **C-Hölder-stable phase retrieval**, expressed by
`min ‖f - g‖ ‖f + g‖ ≤ C * ‖|f| - |g|‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)`,
with `C > 0` and, in the Hölder case, `0 < γ ≤ 1`. The Hölder estimate includes a norm
factor that makes it homogeneous under scaling.

We also show that, for `C > 0`, the following conditions are equivalent:
* `C`-Lipschitz-stable phase retrieval on the subspace;
* the lower bound `1 / C ≤ ‖|u| ⊓ |v|‖` for all unit vectors `u` and `v` in the subspace.
-/

namespace PhaseRetrieval.BanachLattices.Real

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [NormedVectorLattice E]

private lemma norm_abs_add_sub_abs_sub (u v : E) :
    ‖|u + v| - |u - v|‖ = 2 * ‖|u| ⊓ |v|‖ := by
  simpa [norm_abs_eq_norm, norm_smul] using
    congrArg norm (abs_abs_add_sub_abs_sub u v)

private lemma norm_inf_abs_add_sub (u v : E) :
    ‖|u + v| ⊓ |u - v|‖ = ‖|u| - |v|‖ := by
  have h := norm_abs_add_sub_abs_sub (u + v) (u - v)
  rw [add_add_sub_cancel, add_sub_sub_cancel, ← two_smul ℝ u, ← two_smul ℝ v,
    abs_smul', abs_smul', ← smul_sub, norm_smul] at h
  norm_num at h
  exact h.symm

/-- A real linear subspace has `C`-Lipschitz-stable phase retrieval if `C > 0` and the
distance up to sign is bounded by `C` times the distance between lattice moduli. -/
def has_lipschitz_stable_phase_retrieval (C : ℝ) (F : Submodule ℝ E) : Prop :=
  0 < C ∧ ∀ f ∈ F, ∀ g ∈ F,
    min ‖f - g‖ ‖f + g‖ ≤ C * ‖|f| - |g|‖

/-- A real linear subspace has γ-Hölder-stable phase retrieval with recovery constant `C`
if `C > 0`, `0 < γ ≤ 1`, and the homogeneous inverse modulus estimate holds. -/
def has_holder_stable_phase_retrieval (C γ : ℝ) (F : Submodule ℝ E) : Prop :=
  0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f ∈ F, ∀ g ∈ F,
    min ‖f - g‖ ‖f + g‖ ≤
      C * ‖|f| - |g|‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)

/-- Lipschitz-stable phase retrieval implies phase retrieval. -/
theorem does_phase_retrieval_of_has_lipschitz_stable_phase_retrieval
    {C : ℝ} {F : Submodule ℝ E}
    (h : has_lipschitz_stable_phase_retrieval C F) :
    does_phase_retrieval F := by
  rw [does_phase_retrieval_iff]
  intro f hf g hg hfg
  have hb := h.2 f hf g hg
  simpa [hfg, min_le_iff, sub_eq_zero, add_eq_zero_iff_eq_neg] using hb

/-- Hölder-stable phase retrieval implies phase retrieval. -/
theorem does_phase_retrieval_of_has_holder_stable_phase_retrieval
    {C γ : ℝ} {F : Submodule ℝ E}
    (h : has_holder_stable_phase_retrieval C γ F) :
    does_phase_retrieval F := by
  rw [does_phase_retrieval_iff]
  intro f hf g hg hfg
  have hb := h.2.2.2 f hf g hg
  simpa [hfg, Real.zero_rpow h.2.1.ne', min_le_iff, sub_eq_zero,
    add_eq_zero_iff_eq_neg] using hb

/-- Lipschitz-stable phase retrieval passes to smaller subspaces
with the same recovery constant. -/
theorem has_lipschitz_stable_phase_retrieval_of_le
    {C : ℝ} {F G : Submodule ℝ E} (hFG : F ≤ G)
    (hG : has_lipschitz_stable_phase_retrieval C G) :
    has_lipschitz_stable_phase_retrieval C F := by
  exact ⟨hG.1, fun f hf g hg ↦ hG.2 f (hFG hf) g (hFG hg)⟩

/-- Hölder-stable phase retrieval passes to smaller subspaces
with the same recovery constant and exponent. -/
theorem has_holder_stable_phase_retrieval_of_le
    {C γ : ℝ} {F G : Submodule ℝ E} (hFG : F ≤ G)
    (hG : has_holder_stable_phase_retrieval C γ G) :
    has_holder_stable_phase_retrieval C γ F := by
  exact ⟨hG.1, hG.2.1, hG.2.2.1,
    fun f hf g hg ↦ hG.2.2.2 f (hFG hf) g (hFG hg)⟩

private lemma normalized_abs_inf_le (u v : E) (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    |‖u‖⁻¹ • u| ⊓ |‖v‖⁻¹ • v| ≤
      (min ‖u‖ ‖v‖)⁻¹ • (|u| ⊓ |v|) := by
  rw [abs_smul', abs_smul', abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    nonneg_smul_inf _ _ _ (inv_nonneg.mpr (le_min (norm_nonneg u) (norm_nonneg v)))]
  exact inf_le_inf
    (smul_le_smul_of_nonneg_right
      ((inv_le_inv₀ hu (lt_min hu hv)).mpr (min_le_left _ _)) (abs_nonneg u))
    (smul_le_smul_of_nonneg_right
      ((inv_le_inv₀ hv (lt_min hu hv)).mpr (min_le_right _ _)) (abs_nonneg v))

private lemma norm_normalized_abs_inf_le (u v : E) (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖|‖u‖⁻¹ • u| ⊓ |‖v‖⁻¹ • v|‖ ≤
      (min ‖u‖ ‖v‖)⁻¹ * ‖|u| ⊓ |v|‖ := by
  calc
    ‖|‖u‖⁻¹ • u| ⊓ |‖v‖⁻¹ • v|‖ ≤
        ‖(min ‖u‖ ‖v‖)⁻¹ • (|u| ⊓ |v|)‖ := by
      apply norm_le_norm_of_abs_le_abs
      rw [abs_of_nonneg (le_inf (abs_nonneg _) (abs_nonneg _)),
        abs_of_nonneg (smul_nonneg
          (inv_nonneg.mpr (le_min (norm_nonneg u) (norm_nonneg v)))
          (le_inf (abs_nonneg u) (abs_nonneg v)))]
      exact normalized_abs_inf_le u v hu hv
    _ = (min ‖u‖ ‖v‖)⁻¹ * ‖|u| ⊓ |v|‖ := by
      rw [norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (le_min (norm_nonneg u) (norm_nonneg v)))]

private lemma min_norm_le_mul_norm_inf_abs (C : ℝ) (hC : 0 < C) (F : Submodule ℝ E)
    (h : ∀ u ∈ F, ∀ v ∈ F, ‖u‖ = 1 → ‖v‖ = 1 → 1 / C ≤ ‖|u| ⊓ |v|‖)
    {u v : E} (hu : u ∈ F) (hv : v ∈ F) :
    min ‖u‖ ‖v‖ ≤ C * ‖|u| ⊓ |v|‖ := by
  by_cases hm : min ‖u‖ ‖v‖ = 0
  · rw [hm]
    exact mul_nonneg hC.le (norm_nonneg _)
  have hmpos : 0 < min ‖u‖ ‖v‖ :=
    lt_of_le_of_ne (le_min (norm_nonneg u) (norm_nonneg v)) (Ne.symm hm)
  have hup : 0 < ‖u‖ := hmpos.trans_le (min_le_left _ _)
  have hvp : 0 < ‖v‖ := hmpos.trans_le (min_le_right _ _)
  have hb := h (‖u‖⁻¹ • u) (F.smul_mem _ hu) (‖v‖⁻¹ • v) (F.smul_mem _ hv)
    (by simp [norm_smul, hup.ne']) (by simp [norm_smul, hvp.ne'])
  have hb' : 1 / C ≤ ‖|u| ⊓ |v|‖ / min ‖u‖ ‖v‖ := by
    simpa only [div_eq_mul_inv, mul_comm] using
      hb.trans (norm_normalized_abs_inf_le u v hup hvp)
  simpa only [one_mul, mul_one, mul_comm] using (div_le_div_iff₀ hC hmpos).mp hb'

/-- A real linear subspace has `C`-Lipschitz-stable phase retrieval iff every pair of unit
vectors has modulus infimum of norm at least `1 / C`. -/
theorem has_lipschitz_stable_phase_retrieval_iff_uniform_inf_abs_bound
    (C : ℝ) (hC : 0 < C) (F : Submodule ℝ E) :
    has_lipschitz_stable_phase_retrieval C F ↔
      ∀ u ∈ F, ∀ v ∈ F,
        ‖u‖ = 1 → ‖v‖ = 1 → 1 / C ≤ ‖|u| ⊓ |v|‖ := by
  constructor
  · intro h u hu v hv hun hvn
    have hb := h.2 (u + v) (F.add_mem hu hv) (u - v) (F.sub_mem hu hv)
    rw [add_sub_sub_cancel, add_add_sub_cancel, ← two_smul ℝ v, ← two_smul ℝ u,
      norm_abs_add_sub_abs_sub] at hb
    norm_num [norm_smul, hun, hvn] at hb
    exact (div_le_iff₀ hC).mpr (by nlinarith only [hb])
  · intro h
    refine ⟨hC, ?_⟩
    intro f hf g hg
    have hb := min_norm_le_mul_norm_inf_abs C hC F h
      (F.add_mem hf hg) (F.sub_mem hf hg)
    simpa only [norm_inf_abs_add_sub, min_comm] using hb

/-- Every real linear subspace of dimension at most one has Lipschitz-stable
phase retrieval with recovery constant one. -/
theorem has_lipschitz_stable_phase_retrieval_of_rank_le_one
    (F : Submodule ℝ E) (hF : Module.rank ℝ F ≤ 1) :
    has_lipschitz_stable_phase_retrieval 1 F := by
  rw [has_lipschitz_stable_phase_retrieval_iff_uniform_inf_abs_bound 1 zero_lt_one]
  intro u hu v hv hun hvn
  obtain ⟨w, _, hw⟩ := (rank_submodule_le_one_iff F).mp hF
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hw hu)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hw hv)
  rw [norm_smul, Real.norm_eq_abs] at hun hvn
  have hab : |a| = |b| :=
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hun) (hun.trans hvn.symm)
  simpa [abs_smul', hab, norm_smul, Real.norm_eq_abs, norm_abs_eq_norm] using hvn.ge

end PhaseRetrieval.BanachLattices.Real
