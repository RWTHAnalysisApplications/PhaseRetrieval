/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Lattices in the plane lie on parallel lines

Every shifted lattice in `ℝ × ℝ` is contained in a family of equally spaced parallel lines that
are not vertical, i.e. in a set `{(x, ω) | ω - c x ∈ ω₀ + (1 / s) ℤ}`. Equivalently, the image of
the lattice under the shear `(x, ω) ↦ (x, ω - c x)` lies on horizontal lines.
-/

open scoped Pointwise

namespace PhaseRetrieval

private lemma exists_parallel_lines_of_basis {v w : ℝ × ℝ} (hv : v.1 ≠ 0)
    (hvw : LinearIndependent ℝ ![v, w]) (z₀ : ℝ × ℝ) :
    ∃ c ω₀ s : ℝ, 0 < s ∧ ∀ m n : ℤ, ∃ k : ℤ,
      (z₀ + m • v + n • w).2 - c * (z₀ + m • v + n • w).1 = ω₀ + k / s := by
  set c := v.2 / v.1
  set d := w.2 - c * w.1
  have hd : d ≠ 0 := by
    intro hd
    have hw : (w.1 / v.1) • v + (-1 : ℝ) • w = 0 := by
      ext
      · simp [field]
      · simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_add, Prod.snd_zero]
        simp only [d, c, sub_eq_zero] at hd
        rw [hd]
        field_simp
        ring
    simpa using (LinearIndependent.pair_iff.mp hvw _ _ hw).2
  refine ⟨c, z₀.2 - c * z₀.1, 1 / |d|, by positivity, fun m n ↦ ?_⟩
  have hc : v.2 - c * v.1 = 0 := by simp [c, field]
  have key : (z₀ + m • v + n • w).2 - c * (z₀ + m • v + n • w).1 =
      z₀.2 - c * z₀.1 + m * (v.2 - c * v.1) + n * d := by
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, d]
    simp only [zsmul_eq_mul]
    ring
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · exact ⟨-n, by rw [key, hc, abs_of_neg hneg]; push_cast; field_simp; ring⟩
  · exact ⟨n, by rw [key, hc, abs_of_pos hpos]; field_simp; ring⟩

private lemma exists_basis_of_isZLattice (Λ : Submodule ℤ (ℝ × ℝ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] :
    ∃ v w : ℝ × ℝ, LinearIndependent ℝ ![v, w] ∧ ∀ l ∈ Λ, ∃ m n : ℤ, l = m • v + n • w := by
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ]
    simp
  let b := (Module.Free.chooseBasis ℤ Λ).reindex (Fintype.equivFinOfCardEq hcard)
  refine ⟨b 0, b 1, ?_, fun l hl ↦ ⟨b.repr ⟨l, hl⟩ 0, b.repr ⟨l, hl⟩ 1, ?_⟩⟩
  · have hfun : ⇑(b.ofZLatticeBasis ℝ Λ) = ![(b 0 : ℝ × ℝ), b 1] := by
      ext i : 1
      fin_cases i <;> simp
    have h := (b.ofZLatticeBasis ℝ Λ).linearIndependent
    rw [hfun] at h
    exact h
  · have hl' := congrArg Subtype.val (b.sum_repr ⟨l, hl⟩)
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower] at hl'
    exact hl'.symm

/-- Every shifted lattice in `ℝ × ℝ` lies on a family of equally spaced, non-vertical parallel
lines `ω - c x ∈ ω₀ + (1 / s) ℤ`. -/
theorem exists_parallel_lines_of_isZLattice (Λ : Submodule ℤ (ℝ × ℝ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (z₀ : ℝ × ℝ) :
    ∃ c ω₀ s : ℝ, 0 < s ∧ ∀ z ∈ z₀ +ᵥ (Λ : Set (ℝ × ℝ)), ∃ k : ℤ, z.2 - c * z.1 = ω₀ + k / s := by
  obtain ⟨v, w, hvw, hmem⟩ := exists_basis_of_isZLattice Λ
  have hmem' (z) (hz : z ∈ z₀ +ᵥ (Λ : Set (ℝ × ℝ))) : ∃ m n : ℤ, z = z₀ + m • v + n • w := by
    obtain ⟨l, hl, rfl⟩ := hz
    obtain ⟨m, n, rfl⟩ := hmem l hl
    exact ⟨m, n, by simp only [vadd_eq_add, add_assoc]⟩
  by_cases hv : v.1 = 0
  · have hw : w.1 ≠ 0 := by
      intro hw
      have hdep : w.2 • v + (-v.2) • w = 0 := by ext <;> simp [hv, hw, mul_comm]
      exact hvw.ne_zero 1 (Prod.ext hw (LinearIndependent.pair_iff.mp hvw _ _ hdep).1)
    obtain ⟨c, ω₀, s, hs, H⟩ :=
      exists_parallel_lines_of_basis hw (LinearIndependent.pair_symm_iff.mp hvw) z₀
    refine ⟨c, ω₀, s, hs, fun z hz ↦ ?_⟩
    obtain ⟨m, n, rfl⟩ := hmem' z hz
    rw [add_right_comm]
    exact H n m
  · obtain ⟨c, ω₀, s, hs, H⟩ := exists_parallel_lines_of_basis hv hvw z₀
    refine ⟨c, ω₀, s, hs, fun z hz ↦ ?_⟩
    obtain ⟨m, n, rfl⟩ := hmem' z hz
    exact H m n

end PhaseRetrieval
