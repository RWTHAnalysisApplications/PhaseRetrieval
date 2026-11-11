/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.BanachLattices.Stability
import PhaseRetrieval.Retrieval.BanachLattices.Real.Disjointness
import BanLat.Normed

/-!
# Stability of phase retrieval in real normed vector lattices

Lipschitz and Hölder-stable phase retrieval on subsets of real normed vector lattices,
from the lattice absolute value.

On linear subspaces, Lipschitz stability is characterized by a uniform lower bound on
the modulus infimum of unit vectors.
-/

namespace PhaseRetrieval.BanachLattices.Real

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [NormedVectorLattice E]

/-- Lipschitz-stable phase retrieval from the modulus on subsets of real normed vector lattices. -/
def has_lipschitz_stable_phase_retrieval (C : ℝ) (s : Set E) : Prop :=
  BanachLattices.has_lipschitz_stable_phase_retrieval (𝕜 := ℝ) (fun f : E ↦ |f|) C s

/-- Lipschitz-stable phase retrieval is a bound on phase distance by the norm of the
difference of lattice absolute values, with a positive recovery constant. -/
theorem has_lipschitz_stable_phase_retrieval_iff (C : ℝ) (s : Set E) :
    has_lipschitz_stable_phase_retrieval C s ↔
      0 < C ∧ ∀ f ∈ s, ∀ g ∈ s,
        min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f| - |g|‖ := by
  rfl

/-- Hölder-stable phase retrieval from the modulus on subsets of real normed vector lattices. -/
def has_holder_stable_phase_retrieval (C γ : ℝ) (s : Set E) : Prop :=
  BanachLattices.has_holder_stable_phase_retrieval (𝕜 := ℝ) (fun f : E ↦ |f|) C γ s

/-- Hölder-stable phase retrieval bounds phase distance using the norm of the difference
of lattice absolute values, with `C > 0` and `0 < γ ≤ 1`. -/
theorem has_holder_stable_phase_retrieval_iff (C γ : ℝ) (s : Set E) :
    has_holder_stable_phase_retrieval C γ s ↔
      0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f ∈ s, ∀ g ∈ s,
        min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ ≤ C * ‖|f| - |g|‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ) := by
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

/-- Lipschitz stability extends to the closure with the same recovery constant. -/
theorem has_lipschitz_stable_phase_retrieval_closure
    {C : ℝ} {s : Set E} (h : has_lipschitz_stable_phase_retrieval C s) :
    has_lipschitz_stable_phase_retrieval C (closure s) :=
  BanachLattices.has_lipschitz_stable_phase_retrieval_closure
    NormedVectorLattice.lipschitzWith_abs.continuous h

/-- Hölder stability extends to the closure with the same recovery constant and exponent. -/
theorem has_holder_stable_phase_retrieval_closure
    {C γ : ℝ} {s : Set E} (h : has_holder_stable_phase_retrieval C γ s) :
    has_holder_stable_phase_retrieval C γ (closure s) :=
  BanachLattices.has_holder_stable_phase_retrieval_closure
    NormedVectorLattice.lipschitzWith_abs.continuous h

/-- Lipschitz stability implies Hölder-stable phase retrieval with the same constant
for every exponent `0 < γ ≤ 1`. -/
theorem has_holder_stable_phase_retrieval_of_has_lipschitz_stable_phase_retrieval
    {C γ : ℝ} {s : Set E} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h : has_lipschitz_stable_phase_retrieval C s) :
    has_holder_stable_phase_retrieval C γ s :=
  BanachLattices.has_holder_stable_phase_retrieval_of_lipschitz_of_norm_le
    (𝕜 := ℝ) (fun f ↦ (norm_abs_eq_norm f).le) hγ hγ₁ h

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

private lemma phaseDistance_add_sub_of_unit (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    min_{‖ω : ℝ‖ = 1} ‖(u + v) - ω • (u - v)‖ = 2 := by
  obtain ⟨α, hα, heq⟩ := exists_phaseDistance_eq_norm_sub_smul (𝕜 := ℝ) (u + v) (u - v)
  rw [Real.norm_eq_abs, abs_eq (zero_le_one : (0 : ℝ) ≤ 1)] at hα
  rcases hα with rfl | rfl
  · simpa [add_sub_sub_cancel, ← two_smul ℝ v, norm_smul, hv] using heq
  · rw [neg_one_smul, sub_neg_eq_add, add_add_sub_cancel, ← two_smul ℝ u, norm_smul, hu]
      at heq
    simpa using heq

/-- A real linear subspace has `C`-Lipschitz-stable phase retrieval iff every pair of unit
vectors has modulus infimum of norm at least `1 / C`. -/
theorem has_lipschitz_stable_phase_retrieval_iff_uniform_inf_abs_bound
    (C : ℝ) (hC : 0 < C) (F : Submodule ℝ E) :
    has_lipschitz_stable_phase_retrieval C (F : Set E) ↔
      ∀ u ∈ F, ∀ v ∈ F,
        ‖u‖ = 1 → ‖v‖ = 1 → 1 / C ≤ ‖|u| ⊓ |v|‖ := by
  constructor
  · intro h u hu v hv hun hvn
    have hb := h.2 (u + v) (F.add_mem hu hv) (u - v) (F.sub_mem hu hv)
    rw [phaseDistance_add_sub_of_unit u v hun hvn, norm_abs_add_sub_abs_sub] at hb
    exact (div_le_iff₀ hC).mpr (by nlinarith only [hb])
  · intro h
    refine ⟨hC, fun f hf g hg ↦ ?_⟩
    have hb := min_norm_le_mul_norm_inf_abs C hC F h
      (F.add_mem hf hg) (F.sub_mem hf hg)
    have hp : min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ ≤ min ‖f + g‖ ‖f - g‖ :=
      le_min (by simpa only [neg_one_smul, sub_neg_eq_add] using
        phaseDistance_le_norm_sub_smul (𝕜 := ℝ) f g (α := -1) (by norm_num))
        (phaseDistance_le_norm_sub (𝕜 := ℝ) f g)
    simpa only [norm_inf_abs_add_sub] using hp.trans hb

/-- Every real linear subspace of dimension at most one has Lipschitz-stable
phase retrieval with recovery constant one. -/
theorem has_lipschitz_stable_phase_retrieval_of_rank_le_one
    (F : Submodule ℝ E) (hF : Module.rank ℝ F ≤ 1) :
    has_lipschitz_stable_phase_retrieval 1 (F : Set E) :=
  BanachLattices.has_lipschitz_stable_phase_retrieval_of_rank_le_one
    (𝕜 := ℝ) (fun f : E ↦ |f|)
    (fun a f ↦ by simpa only [Real.norm_eq_abs] using abs_smul' f a)
    norm_abs_eq_norm F hF

/-- Lipschitz stability on a set containing zero and a nonzero vector requires `1 ≤ C`. -/
theorem one_le_of_has_lipschitz_stable_phase_retrieval
    {C : ℝ} {s : Set E} (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : has_lipschitz_stable_phase_retrieval C s) : 1 ≤ C :=
  BanachLattices.one_le_of_has_lipschitz_stable_phase_retrieval norm_abs_eq_norm hzero hs h

/-- Hölder stability on a set containing zero and a nonzero vector requires `1 ≤ C`. -/
theorem one_le_of_has_holder_stable_phase_retrieval
    {C γ : ℝ} {s : Set E} (hzero : (0 : E) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : has_holder_stable_phase_retrieval C γ s) : 1 ≤ C :=
  BanachLattices.one_le_of_has_holder_stable_phase_retrieval norm_abs_eq_norm hzero hs h

end PhaseRetrieval.BanachLattices.Real
