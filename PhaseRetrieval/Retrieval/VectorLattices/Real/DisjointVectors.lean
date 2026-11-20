/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.VectorLattices.Real.Stability
import BanLat.LLexpr

/-!
# Disjoint vectors and almost-disjoint vectors characterize PR and SPR

Let `F` be a real linear subspace of a real vector lattice `E`.
Vectors `u, v ∈ E` are disjoint when `|u| ⊓ |v| = 0`.

The following are equivalent:
* `F` does PR.
* `F` contains no pair of nonzero disjoint vectors.

If `E` carries a solid homogeneous quasi-seminorm and `C > 0`, the following are equivalent:
* `F` does `C`-Lipschitz-SPR.
* Every pair of normalized vectors `u, v ∈ F` satisfies
`1 / C ≤ ‖|u| ⊓ |v|‖`.
-/

namespace PhaseRetrieval.VectorLattices.Real

/-! ## PR and disjoint vectors -/

section PR

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [VectorLattice E]

/-- For all `a, b ∈ ℝ` holds that `||a+b|-|a-b|| = 2(|a|∧|b|)`. -/
private lemma real_abs_abs_add_sub_abs_sub (a b : ℝ) :
    |(|a + b| - |a - b|)| = 2 * min |a| |b| := by
  simp only [abs, max_def, min_def]
  split_ifs <;> linarith

/-- The absolute value of the difference between the absolute values of a sum and a difference
equals twice the infimum of the absolute values of the two vectors. -/
lemma abs_abs_add_sub_abs_sub (u v : E) :
    |(|u + v| - |u - v|)| = (2 : ℝ) • (|u| ⊓ |v|) := by
  let absExpr (e : LLexpr 2) : LLexpr 2 := .sup e (.smul (-1) e)
  let lhs := absExpr (.add (absExpr (.add (.var 0) (.var 1)))
    (.smul (-1) (absExpr (.add (.var 0) (.smul (-1) (.var 1))))))
  let rhs : LLexpr 2 := .smul 2 (.inf (absExpr (.var 0)) (absExpr (.var 1)))
  have hreal : LLexpr.Vanishes ℝ (.add lhs (.smul (-1) rhs)) := by
    intro r
    simpa [lhs, rhs, absExpr, LLexpr.eval, abs, sub_eq_add_neg] using
      sub_eq_zero.mpr (real_abs_abs_add_sub_abs_sub (r 0) (r 1))
  have h := LLexpr.eval_eq_of_vanishes_real ![u, v] lhs rhs hreal
  simpa [lhs, rhs, absExpr, LLexpr.eval, abs, sub_eq_add_neg,
    add_assoc, add_comm, add_left_comm] using h

/-- In a real vector lattice, `|u+v| = |u-v|` holds if and only if the
vectors `u` and `v` are disjoint. -/
private lemma abs_add_eq_abs_sub_iff (u v : E) :
    |u + v| = |u - v| ↔ |u| ⊓ |v| = 0 := by
  rw [← sub_eq_zero, ← abs_eq_zero_iff_zero, abs_abs_add_sub_abs_sub, smul_eq_zero]
  norm_num

private lemma eq_zero_of_add_eq_sub (u v : E) (h : u + v = u - v) : v = 0 := by
  have hzero : (2 : ℝ) • v = 0 := by
    calc
      (2 : ℝ) • v = (u + v) - (u - v) := by rw [two_smul, add_sub_sub_cancel]
      _ = 0 := sub_eq_zero.mpr h
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

private lemma inf_abs_add_sub_eq_zero_of_abs_eq (u v : E) (h : |u| = |v|) :
    |u + v| ⊓ |u - v| = 0 := by
  apply (abs_add_eq_abs_sub_iff (u + v) (u - v)).mp
  rw [add_add_sub_cancel, add_sub_sub_cancel, ← two_smul ℝ u, ← two_smul ℝ v,
    abs_smul', abs_smul', h]

/-- A real linear subspace `F ⊆ E` does PR iff `F` contains no pair of
nonzero disjoint vectors. -/
theorem does_PR_iff_abs_inf_abs_ne_zero
    (F : Submodule ℝ E) :
    does_PR (F : Set E) ↔
      ∀ u ∈ F, ∀ v ∈ F,
        u ≠ 0 → v ≠ 0 → |u| ⊓ |v| ≠ 0 := by
  rw [does_PR_iff]
  constructor
  · intro h u hu v hv hu0 hv0 huv
    have heq := (abs_add_eq_abs_sub_iff u v).mpr huv
    rcases h (u + v) (F.add_mem hu hv) (u - v) (F.sub_mem hu hv) heq with hsame | hneg
    · exact hv0 (eq_zero_of_add_eq_sub u v hsame)
    · exact hu0 (eq_zero_of_add_eq_sub v u (by simpa only [add_comm, neg_sub] using hneg))
  · intro h f hf g hg hfg
    by_contra! hne
    apply h (f + g) (F.add_mem hf hg) (f - g) (F.sub_mem hf hg) ?_ ?_
      (inf_abs_add_sub_eq_zero_of_abs_eq f g hfg)
    · simpa only [ne_eq, add_eq_zero_iff_eq_neg] using hne.2
    · exact sub_ne_zero.mpr hne.1

end PR

/-! ## SPR and almost-disjoint vectors -/

section SPR

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
variable [VectorLattice E] [Norm E] [IsQuasiSeminorm E]
variable [NormSMulClass ℝ E] [HasSolidQuasiSeminorm E]

/-- Taking norms in `abs_abs_add_sub_abs_sub` expresses the measurement difference
between `u + v` and `u - v` as twice the norm of `|u| ⊓ |v|`. -/
private lemma norm_abs_add_sub_abs_sub (u v : E) :
    ‖|u + v| - |u - v|‖ = 2 * ‖|u| ⊓ |v|‖ := by
  simpa [HasSolidQuasiSeminorm.norm_abs_eq_norm, norm_smul] using
    congrArg norm (abs_abs_add_sub_abs_sub u v)

/-- Applying `norm_abs_add_sub_abs_sub` to `u + v` and `u - v` expresses the norm
of their absolute-value infimum as the measurement difference between `u` and `v`. -/
private lemma norm_inf_abs_add_sub (u v : E) :
    ‖|u + v| ⊓ |u - v|‖ = ‖|u| - |v|‖ := by
  have h := norm_abs_add_sub_abs_sub (u + v) (u - v)
  rw [add_add_sub_cancel, add_sub_sub_cancel, ← two_smul ℝ u, ← two_smul ℝ v,
    abs_smul', abs_smul', ← smul_sub, norm_smul] at h
  norm_num at h
  exact h.symm

omit [NormSMulClass ℝ E] [HasSolidQuasiSeminorm E] in
/-- For `u` and `v` with positive quasi-seminorm, the infimum of their normalized absolute
values is bounded above by `|u| ⊓ |v|` scaled by the reciprocal of the smaller quasi-seminorm. -/
private lemma normalized_abs_inf_le (u v : E) (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    |‖u‖⁻¹ • u| ⊓ |‖v‖⁻¹ • v| ≤ (min ‖u‖ ‖v‖)⁻¹ • (|u| ⊓ |v|) := by
  rw [abs_smul', abs_smul', abs_of_nonneg (inv_nonneg.mpr (IsQuasiSeminorm.norm_nonneg u)),
    abs_of_nonneg (inv_nonneg.mpr (IsQuasiSeminorm.norm_nonneg v)),
    nonneg_smul_inf _ _ _
      (inv_nonneg.mpr (le_min (IsQuasiSeminorm.norm_nonneg u) (IsQuasiSeminorm.norm_nonneg v)))]
  exact inf_le_inf
    (smul_le_smul_of_nonneg_right
      ((inv_le_inv₀ hu (lt_min hu hv)).mpr (min_le_left _ _)) (abs_nonneg u))
    (smul_le_smul_of_nonneg_right
      ((inv_le_inv₀ hv (lt_min hu hv)).mpr (min_le_right _ _)) (abs_nonneg v))

/-- Taking norms in `normalized_abs_inf_le` bounds the lattice overlap of the normalized
vectors by `‖|u| ⊓ |v|‖ / min ‖u‖ ‖v‖`. -/
private lemma norm_normalized_abs_inf_le (u v : E) (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖|‖u‖⁻¹ • u| ⊓ |‖v‖⁻¹ • v|‖ ≤ (min ‖u‖ ‖v‖)⁻¹ * ‖|u| ⊓ |v|‖ := by
  calc
    ‖|‖u‖⁻¹ • u| ⊓ |‖v‖⁻¹ • v|‖ ≤ ‖(min ‖u‖ ‖v‖)⁻¹ • (|u| ⊓ |v|)‖ := by
      apply HasSolidQuasiSeminorm.norm_le_norm_of_abs_le_abs
      rw [abs_of_nonneg (le_inf (abs_nonneg _) (abs_nonneg _)),
        abs_of_nonneg (smul_nonneg
          (inv_nonneg.mpr (le_min (IsQuasiSeminorm.norm_nonneg u) (IsQuasiSeminorm.norm_nonneg v)))
          (le_inf (abs_nonneg u) (abs_nonneg v)))]
      exact normalized_abs_inf_le u v hu hv
    _ = (min ‖u‖ ‖v‖)⁻¹ * ‖|u| ⊓ |v|‖ := by
      rw [norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (le_min (IsQuasiSeminorm.norm_nonneg u) (IsQuasiSeminorm.norm_nonneg v)))]

private lemma min_norm_le_mul_norm_inf_abs (C : ℝ) (hC : 0 < C) (F : Submodule ℝ E)
    (h : ∀ u ∈ F, ∀ v ∈ F, ‖u‖ = 1 → ‖v‖ = 1 → 1 / C ≤ ‖|u| ⊓ |v|‖)
    {u v : E} (hu : u ∈ F) (hv : v ∈ F) :
    min ‖u‖ ‖v‖ ≤ C * ‖|u| ⊓ |v|‖ := by
  by_cases hm : min ‖u‖ ‖v‖ = 0
  · rw [hm]
    exact mul_nonneg hC.le (IsQuasiSeminorm.norm_nonneg _)
  have hmpos : 0 < min ‖u‖ ‖v‖ :=
    lt_of_le_of_ne
      (le_min (IsQuasiSeminorm.norm_nonneg u) (IsQuasiSeminorm.norm_nonneg v)) (Ne.symm hm)
  have hup : 0 < ‖u‖ := hmpos.trans_le (min_le_left _ _)
  have hvp : 0 < ‖v‖ := hmpos.trans_le (min_le_right _ _)
  have hb := h (‖u‖⁻¹ • u) (F.smul_mem _ hu) (‖v‖⁻¹ • v) (F.smul_mem _ hv)
    (by simp [norm_smul, abs_of_pos hup, hup.ne']) (by simp [norm_smul, abs_of_pos hvp, hvp.ne'])
  have hb' : 1 / C ≤ ‖|u| ⊓ |v|‖ / min ‖u‖ ‖v‖ := by
    simpa only [div_eq_mul_inv, mul_comm] using
      hb.trans (norm_normalized_abs_inf_le u v hup hvp)
  simpa only [one_mul, mul_one, mul_comm] using (div_le_div_iff₀ hC hmpos).mp hb'

omit [HasSolidQuasiSeminorm E] in
/-- For unit vectors `u` and `v`, the real phase distance between `u + v` and `u - v`
equals `2`. -/
private lemma phaseDistance_add_sub_of_unit (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    min_{‖ω : ℝ‖ = 1} ‖(u + v) - ω • (u - v)‖ = 2 := by
  simpa [add_sub_sub_cancel, add_add_sub_cancel, ← two_smul ℝ u, ← two_smul ℝ v,
    norm_smul, hu, hv] using phaseDistance_real_eq_min (u + v) (u - v)

/-- For `C > 0`, a real linear subspace `F ⊆ E` does `C`-Lipschitz-SPR iff
the infimum of the absolute values of every pair of unit vectors in `F`
has norm at least `1 / C`. -/
theorem does_lipschitz_SPR_with_iff_uniform_inf_abs_bound
    (C : ℝ) (hC : 0 < C) (F : Submodule ℝ E) :
    does_lipschitz_SPR_with C (F : Set E) ↔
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

/-- A real linear subspace does Lipschitz-SPR iff the infimum of the absolute values
of every pair of unit vectors has norm bounded below by a uniform positive constant. -/
theorem does_lipschitz_SPR_iff_exists_uniform_inf_abs_bound (F : Submodule ℝ E) :
    does_lipschitz_SPR (F : Set E) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ v ∈ F,
        ‖u‖ = 1 → ‖v‖ = 1 → δ ≤ ‖|u| ⊓ |v|‖ := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨1 / C, one_div_pos.mpr hC.1,
      (does_lipschitz_SPR_with_iff_uniform_inf_abs_bound C hC.1 F).mp hC⟩
  · rintro ⟨δ, hδ, h⟩
    refine ⟨1 / δ, (does_lipschitz_SPR_with_iff_uniform_inf_abs_bound
      (1 / δ) (one_div_pos.mpr hδ) F).mpr ?_⟩
    simpa only [one_div_one_div] using h

/-- A real linear subspace fails Lipschitz-SPR iff it contains pairs of unit vectors
whose absolute-value infimum has arbitrarily small norm. -/
theorem not_does_lipschitz_SPR_iff_exists_almost_disjoint (F : Submodule ℝ E) :
    ¬ does_lipschitz_SPR (F : Set E) ↔
      ∀ ε : ℝ, 0 < ε → ∃ u ∈ F, ∃ v ∈ F,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖|u| ⊓ |v|‖ < ε := by
  rw [does_lipschitz_SPR_iff_exists_uniform_inf_abs_bound]
  simp only [not_exists, not_and, not_forall, not_le, exists_prop]

end SPR

end PhaseRetrieval.VectorLattices.Real
