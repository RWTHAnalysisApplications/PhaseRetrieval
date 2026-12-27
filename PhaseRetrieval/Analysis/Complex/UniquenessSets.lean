/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.LinearAlgebra.ZLattice.Density
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sets of uniqueness for entire functions of Gaussian growth

A set `Z` is a set of uniqueness for a class of functions if two functions of the class that agree
on `Z` are equal, and a vanishing set of uniqueness if every function of the class that vanishes
on `Z` vanishes identically. The two notions agree for additive subgroups of functions. An entire
function `F` with `‖F z‖ ≤ C exp (α |z|² / 2)` that vanishes on a set `Z ⊆ ℂ` of lower density
greater than `α / π` vanishes identically. In particular, every lattice of covolume less than
`π / α` is a vanishing set of uniqueness for such functions.
-/

open Metric Real
open scoped ENNReal

namespace PhaseRetrieval

section UniquenessSets

variable {X Y : Type*}

/-- A set `Z` is a set of uniqueness for a class `𝓕` of functions if two functions in `𝓕` that
agree on `Z` are equal. -/
def IsUniquenessSet (𝓕 : Set (X → Y)) (Z : Set X) : Prop :=
  ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, Set.EqOn F G Z → F = G

/-- A set `Z` is a vanishing set of uniqueness for a class `𝓕` of functions if every function in
`𝓕` that vanishes on `Z` vanishes identically. -/
def IsVanishingUniquenessSet [Zero Y] (𝓕 : Set (X → Y)) (Z : Set X) : Prop :=
  ∀ F ∈ 𝓕, Set.EqOn F 0 Z → F = 0

/-- A set of uniqueness for a class of functions is a set of uniqueness for every subclass. -/
theorem isUniquenessSet_of_subset {𝓕 𝓖 : Set (X → Y)} {Z : Set X}
    (h𝓖 : 𝓖 ⊆ 𝓕) (hZ : IsUniquenessSet 𝓕 Z) : IsUniquenessSet 𝓖 Z :=
  fun F hF G hG ↦ hZ F (h𝓖 hF) G (h𝓖 hG)

/-- A vanishing set of uniqueness for a class of functions is one for every subclass. -/
theorem isVanishingUniquenessSet_of_subset [Zero Y] {𝓕 𝓖 : Set (X → Y)} {Z : Set X}
    (h𝓖 : 𝓖 ⊆ 𝓕) (hZ : IsVanishingUniquenessSet 𝓕 Z) : IsVanishingUniquenessSet 𝓖 Z :=
  fun F hF ↦ hZ F (h𝓖 hF)

/-- A set of uniqueness for a class containing the zero function is a vanishing set of
uniqueness. -/
theorem IsUniquenessSet.isVanishingUniquenessSet [Zero Y] {𝓕 : Set (X → Y)} {Z : Set X}
    (hZ : IsUniquenessSet 𝓕 Z) (h₀ : (0 : X → Y) ∈ 𝓕) : IsVanishingUniquenessSet 𝓕 Z :=
  fun F hF h ↦ hZ F hF 0 h₀ h

/-- For an additive subgroup of functions, the two notions of a set of uniqueness agree. -/
theorem isUniquenessSet_iff_isVanishingUniquenessSet [AddGroup Y] {S : Type*}
    [SetLike S (X → Y)] [AddSubgroupClass S (X → Y)] (s : S) {Z : Set X} :
    IsUniquenessSet (s : Set (X → Y)) Z ↔ IsVanishingUniquenessSet (s : Set (X → Y)) Z :=
  ⟨fun h ↦ h.isVanishingUniquenessSet (zero_mem s), fun h F hF G hG hFG ↦
    sub_eq_zero.mp <| h (F - G) (sub_mem hF hG) fun z hz ↦ by
      rw [Pi.sub_apply, hFG hz, sub_self, Pi.zero_apply]⟩

end UniquenessSets

/-- The entire functions of Gaussian growth `‖F z‖ ≤ C exp (α |z|² / 2)` for some constant `C`. -/
def entireGaussianGrowth (α : ℝ) : Set (ℂ → ℂ) :=
  {F | Differentiable ℂ F ∧ ∃ C, ∀ z, ‖F z‖ ≤ C * Real.exp (α / 2 * ‖z‖ ^ 2)}

private lemma one_le_analyticOrderAt {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z : ℂ}
    (hFz : F z = 0) : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt F z := by
  rw [Nat.cast_one, Order.one_le_iff_ne_zero, Ne, analyticOrderAt_eq_zero]
  push Not
  exact ⟨hF.analyticAt z, hFz⟩

private lemma le_divisor {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF₀ : F ≠ 0) {U : Set ℂ}
    {z : ℂ} (hz : z ∈ U) {k : ℕ} (hk : (k : ℕ∞) ≤ analyticOrderAt F z) :
    (k : ℤ) ≤ MeromorphicOn.divisor F U z := by
  have han : AnalyticOnNhd ℂ F U := fun w _ ↦ hF.analyticAt w
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hz]
  have htop : analyticOrderAt F z ≠ ⊤ := by
    rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z fun w ↦ hF.analyticAt w]
    exact hF₀
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn] at hk ⊢
  have : k ≤ n := by exact_mod_cast hk
  simp
  omega

private lemma one_le_divisor {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF₀ : F ≠ 0) {U : Set ℂ}
    {z : ℂ} (hz : z ∈ U) (hFz : F z = 0) : 1 ≤ MeromorphicOn.divisor F U z := by
  exact_mod_cast le_divisor hF hF₀ hz (one_le_analyticOrderAt hF hFz)

private lemma finite_zeros_inter_closedBall {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF₀ : F ≠ 0)
    (R : ℝ) : {z ∈ closedBall (0 : ℂ) R | F z = 0}.Finite :=
  ((MeromorphicOn.divisor F (closedBall 0 R)).finiteSupport (isCompact_closedBall 0 R)).subset
    fun _ ⟨hz, hFz⟩ ↦ by
      have := one_le_divisor hF hF₀ hz hFz
      rw [Function.mem_support]
      omega

private lemma log_nonneg_of_mem_closedBall {R : ℝ} {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) R) :
    0 ≤ Real.log (R * ‖u‖⁻¹) := by
  rcases eq_or_ne u 0 with rfl | hu₀
  · simp
  rw [mem_closedBall, dist_zero_right] at hu
  exact Real.log_nonneg ((le_mul_inv_iff₀ (norm_pos_iff.mpr hu₀)).mpr (by simpa using hu))

private lemma mul_sum_log_le_finsum_divisor {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF₀ : F ≠ 0)
    {R : ℝ} {k : ℕ} (T : Finset ℂ)
    (hT : ∀ γ ∈ T, γ ∈ closedBall (0 : ℂ) R ∧ (k : ℕ∞) ≤ analyticOrderAt F γ) :
    k * ∑ γ ∈ T, Real.log (R * ‖γ‖⁻¹) ≤
      ∑ᶠ u, (MeromorphicOn.divisor F (closedBall 0 R) u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
  set D := MeromorphicOn.divisor F (closedBall (0 : ℂ) R)
  have hfin := D.finiteSupport (isCompact_closedBall 0 R)
  have hnonneg (u : ℂ) : 0 ≤ (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
    by_cases hu : u ∈ closedBall (0 : ℂ) R
    · have h₀ := MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (fun w _ ↦ hF.analyticAt w : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) R)) u
      exact mul_nonneg (by exact_mod_cast h₀) (log_nonneg_of_mem_closedBall hu)
    · simp [D.apply_eq_zero_of_notMem hu]
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset ∪ T) fun u hu ↦ by
    have h : (D u : ℝ) ≠ 0 := left_ne_zero_of_mul hu
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
    exact Or.inl (by simpa [Function.mem_support] using h)]
  calc (k : ℝ) * ∑ γ ∈ T, Real.log (R * ‖γ‖⁻¹)
      ≤ ∑ γ ∈ T, (D γ : ℝ) * Real.log (R * ‖γ‖⁻¹) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun γ hγ ↦ mul_le_mul_of_nonneg_right ?_
          (log_nonneg_of_mem_closedBall (hT γ hγ).1)
        exact_mod_cast le_divisor hF hF₀ (hT γ hγ).1 (hT γ hγ).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        fun u _ _ ↦ hnonneg u

/-- Jensen's formula: the zeros of an entire function `F` with `‖F z‖ ≤ C exp (α |z|² / 2)` in the
disc of radius `R`, weighted by `log (R / |u|)`, add up to at most `log C + α R² / 2 + O(1)`. -/
private lemma finsum_divisor_mul_log_le {F : ℂ → ℂ} (hF : Differentiable ℂ F) {α C R : ℝ}
    (hC : 0 < C) (hR : 1 ≤ R) (hpos : 0 ≤ Real.log C + α / 2 * R ^ 2)
    (hbound : ∀ z, ‖F z‖ ≤ C * Real.exp (α / 2 * ‖z‖ ^ 2)) :
    ∑ᶠ u, (MeromorphicOn.divisor F (closedBall 0 R) u : ℝ) * Real.log (R * ‖u‖⁻¹) ≤
      Real.log C + α / 2 * R ^ 2 - Real.log ‖meromorphicTrailingCoeffAt F 0‖ := by
  have hR₀ : 0 < R := by linarith
  have hmero (s : Set ℂ) : MeromorphicOn F s := fun z _ ↦ (hF.analyticAt z).meromorphicAt
  have hJ := (hmero (closedBall 0 |R|)).circleAverage_log_norm hR₀.ne'
  rw [abs_of_pos hR₀] at hJ
  simp only [zero_sub, norm_neg] at hJ
  have havg : circleAverage (Real.log ‖F ·‖) 0 R ≤ Real.log C + α / 2 * R ^ 2 := by
    refine circleAverage_mono_on_of_le_circle ((hmero _).circleIntegrable_log_norm)
      fun z hz ↦ ?_
    rw [mem_sphere, dist_zero_right, abs_of_pos hR₀] at hz
    rcases eq_or_ne (F z) 0 with h | h
    · simpa [h] using hpos
    · calc Real.log ‖F z‖ ≤ Real.log (C * Real.exp (α / 2 * ‖z‖ ^ 2)) :=
            Real.log_le_log (norm_pos_iff.mpr h) (hbound z)
        _ = _ := by rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp, hz]
  have hD₀ : 0 ≤ (MeromorphicOn.divisor F (closedBall 0 R) 0 : ℝ) * Real.log R := by
    have h₀ := MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (fun w _ ↦ hF.analyticAt w : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) R)) 0
    exact mul_nonneg (by exact_mod_cast h₀) (Real.log_nonneg hR)
  linarith

private lemma mul_card_filter_le_log {R θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {γ : ℂ}
    (hγ : 0 < ‖γ‖) (hγR : ‖γ‖ ≤ R) (K : ℕ) :
    Real.log θ⁻¹ * ((Finset.range K).filter fun k ↦ ‖γ‖ ≤ R * θ ^ (k + 1)).card ≤
      Real.log (R * ‖γ‖⁻¹) := by
  have hL : 0 < Real.log θ⁻¹ := Real.log_pos ((one_lt_inv₀ hθ₀).mpr hθ₁)
  have hR : 0 < R := hγ.trans_le hγR
  have hlog : Real.log (R * ‖γ‖⁻¹) = Real.log R - Real.log ‖γ‖ := by
    rw [Real.log_mul hR.ne' (inv_ne_zero hγ.ne'), Real.log_inv]
    ring
  set x := Real.log (R * ‖γ‖⁻¹) / Real.log θ⁻¹
  have hsub : ((Finset.range K).filter fun k ↦ ‖γ‖ ≤ R * θ ^ (k + 1)) ⊆ Finset.range ⌊x⌋₊ := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have h := Real.log_le_log hγ hk.2
    rw [Real.log_mul hR.ne' (pow_pos hθ₀ _).ne', Real.log_pow, ← neg_neg (Real.log θ),
      ← Real.log_inv] at h
    have : ((k + 1 : ℕ) : ℝ) ≤ x := by
      rw [le_div_iff₀ hL, hlog]
      push_cast at h ⊢
      rw [mul_neg] at h
      linarith
    exact Finset.mem_range.mpr (Nat.lt_of_succ_le (Nat.le_floor this))
  have hx : 0 ≤ x := div_nonneg (by rw [hlog]; linarith [Real.log_le_log hγ hγR]) hL.le
  calc Real.log θ⁻¹ * ((Finset.range K).filter fun k ↦ ‖γ‖ ≤ R * θ ^ (k + 1)).card
      ≤ Real.log θ⁻¹ * x := by
        gcongr
        calc (((Finset.range K).filter fun k ↦ ‖γ‖ ≤ R * θ ^ (k + 1)).card : ℝ)
            ≤ (Finset.range ⌊x⌋₊).card := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ x := by rw [Finset.card_range]; exact Nat.floor_le hx
    _ = Real.log (R * ‖γ‖⁻¹) := mul_div_cancel₀ _ hL.ne'

/-- Splitting the disc of radius `R` into the discs of radii `R θᵏ`: every point `γ` contributes
`log (R / |γ|) ≥ log (1 / θ)` times the number of these discs that contain it. -/
private lemma mul_sum_card_le_sum_log {R θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (T : Finset ℂ)
    (hT : ∀ γ ∈ T, 0 < ‖γ‖ ∧ ‖γ‖ ≤ R) (K : ℕ) :
    Real.log θ⁻¹ * ∑ k ∈ Finset.range K, ((T.filter fun γ ↦ ‖γ‖ ≤ R * θ ^ (k + 1)).card : ℝ) ≤
      ∑ γ ∈ T, Real.log (R * ‖γ‖⁻¹) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun γ hγ ↦ ?_
  have h := mul_card_filter_le_log hθ₀ hθ₁ (hT γ hγ).1 (hT γ hγ).2 K
  rw [Finset.card_filter, Nat.cast_sum] at h
  simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h

private lemma exists_geometric_params {α ρ : ℝ} (hα : 0 ≤ α) (hρ : α < ρ) :
    ∃ θ : ℝ, ∃ K : ℕ, 0 < θ ∧ θ < 1 ∧
      α / 2 < ρ * ((1 - θ) * ∑ k ∈ Finset.range K, θ ^ (2 * (k + 1))) := by
  set g : ℝ → ℝ := fun θ ↦ ρ * θ ^ 2 / (1 + θ)
  have hcont : ContinuousAt g 1 :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).div (continuousAt_const.add continuousAt_id)
      (by norm_num)
  have hlt : (α + ρ) / 4 < g 1 := by
    simp only [g]
    linarith
  obtain ⟨θ, hθg, hθ⟩ := (((hcont.eventually (lt_mem_nhds hlt)).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  have hA : α / 2 < g θ := by linarith
  have hA₀ : 0 < g θ := by linarith
  have hθ₂ : θ ^ 2 < 1 := by nlinarith [hθ.1, hθ.2]
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hA) hA₀) hθ₂
  refine ⟨θ, K, hθ.1, hθ.2, ?_⟩
  have hsum : (1 - θ) * ∑ k ∈ Finset.range K, θ ^ (2 * (k + 1)) =
      θ ^ 2 * (1 - (θ ^ 2) ^ K) / (1 + θ) := by
    simp_rw [show ∀ k : ℕ, θ ^ (2 * (k + 1)) = θ ^ 2 * (θ ^ 2) ^ k from fun k ↦ by ring]
    rw [← Finset.mul_sum, geom_sum_eq hθ₂.ne]
    have : θ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hθ₂.ne
    have : 1 + θ ≠ 0 := by linarith [hθ.1]
    field_simp
    ring
  rw [lt_div_iff₀ hA₀] at hK
  rw [hsum, show ρ * (θ ^ 2 * (1 - (θ ^ 2) ^ K) / (1 + θ)) = g θ - g θ * (θ ^ 2) ^ K by
    simp only [g]
    ring]
  linarith

private lemma eventually_lt_ncard {Z : Set ℂ} {q : ℝ} (hq₀ : 0 ≤ q)
    (hq : ENNReal.ofReal q < lowerDensity Z) (hfin : ∀ r, (Z ∩ closedBall 0 r).Finite) :
    ∀ᶠ r in Filter.atTop, q * π * r ^ 2 < (Z ∩ closedBall 0 r).ncard := by
  rw [lowerDensity] at hq
  filter_upwards [Filter.eventually_lt_of_lt_liminf hq, Filter.eventually_gt_atTop 0] with r hr hr₀
  have hV₀ : ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr₀).ne')
      (ENNReal.coe_ne_zero.mpr NNReal.pi_pos.ne')
  have hV : ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  rw [Complex.volume_closedBall, ← (hfin r).cast_ncard_eq,
    ENNReal.lt_div_iff_mul_lt (Or.inl hV₀) (Or.inl hV)] at hr
  have hlhs : ENNReal.ofReal q * (ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞)) =
      ENNReal.ofReal (q * π * r ^ 2) := by
    rw [← ENNReal.ofReal_pow hr₀.le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hq₀]
    ring_nf
  rw [hlhs, show (((Z ∩ closedBall 0 r).ncard : ℕ∞) : ℝ≥0∞) =
    ENNReal.ofReal ((Z ∩ closedBall 0 r).ncard) by simp,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hr
  exact hr

private lemma ncard_inter_closedBall_le {Z : Set ℂ} {R ρ : ℝ} (hρ : ρ ≤ R) (T : Finset ℂ)
    (hT : ∀ γ, γ ∈ T ↔ γ ∈ Z ∧ ‖γ‖ ≤ R ∧ γ ≠ 0) :
    ((Z ∩ closedBall 0 ρ).ncard : ℝ) ≤ (T.filter fun γ ↦ ‖γ‖ ≤ ρ).card + 1 := by
  have hsub : Z ∩ closedBall 0 ρ ⊆ ↑(T.filter fun γ ↦ ‖γ‖ ≤ ρ) ∪ {0} := by
    rintro γ ⟨hγZ, hγρ⟩
    rw [mem_closedBall, dist_zero_right] at hγρ
    rcases eq_or_ne γ 0 with rfl | hγ
    · exact Or.inr rfl
    · exact Or.inl (by simp [hT, hγZ, hγρ.trans hρ, hγ, hγρ])
  have h : (Z ∩ closedBall 0 ρ).ncard ≤ (T.filter fun γ ↦ ‖γ‖ ≤ ρ).card + 1 :=
    calc (Z ∩ closedBall 0 ρ).ncard
        ≤ ((↑(T.filter fun γ ↦ ‖γ‖ ≤ ρ) : Set ℂ) ∪ {0}).ncard :=
          Set.ncard_le_ncard hsub ((Finset.finite_toSet _).union (Set.finite_singleton 0))
      _ ≤ (↑(T.filter fun γ ↦ ‖γ‖ ≤ ρ) : Set ℂ).ncard + ({0} : Set ℂ).ncard :=
          Set.ncard_union_le _ _
      _ = (T.filter fun γ ↦ ‖γ‖ ≤ ρ).card + 1 := by
          rw [Set.ncard_coe_finset, Set.ncard_singleton]
  exact_mod_cast h

private lemma eq_zero_of_lt_lowerDensity_aux {Z : Set ℂ} {α C : ℝ} (hα : 0 ≤ α) (hC : 1 ≤ C)
    {k : ℕ} (hZ : ENNReal.ofReal (α / π) < k * lowerDensity Z) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hbound : ∀ z, ‖F z‖ ≤ C * Real.exp (α / 2 * ‖z‖ ^ 2))
    (hk : ∀ z ∈ Z, (k : ℕ∞) ≤ analyticOrderAt F z) : F = 0 := by
  by_contra hF₀
  have hk₀ : k ≠ 0 := by
    rintro rfl
    simp at hZ
  have hzero (z : ℂ) (hz : z ∈ Z) : F z = 0 := by
    by_contra h
    have := hk z hz
    rw [analyticOrderAt_eq_zero.mpr (Or.inr h)] at this
    exact hk₀ (by exact_mod_cast nonpos_iff_eq_zero.mp this)
  have hfin (r : ℝ) : (Z ∩ closedBall 0 r).Finite :=
    (finite_zeros_inter_closedBall hF hF₀ r).subset fun z ⟨hz, hzr⟩ ↦ ⟨hzr, hzero z hz⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk₀
  have hZ' : ENNReal.ofReal (α / π / k) < lowerDensity Z := by
    rw [ENNReal.ofReal_div_of_pos hkR, ENNReal.ofReal_natCast,
      ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hk₀)) (Or.inl (ENNReal.natCast_ne_top k)),
      mul_comm]
    exact hZ
  obtain ⟨q, hq₀, hαq, hqZ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hZ'
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), div_div,
    div_lt_iff₀ (by positivity)] at hαq
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp (eventually_lt_ncard hq₀ hqZ hfin)
  obtain ⟨θ, K, hθ₀, hθ₁, hpar⟩ := exists_geometric_params hα (by linarith : α < k * q * π)
  set S := ∑ k ∈ Finset.range K, θ ^ (2 * (k + 1))
  set B := Real.log C - Real.log ‖meromorphicTrailingCoeffAt F 0‖
  -- For large `R`, the zeros in the disc of radius `R` violate Jensen's bound.
  have key (R : ℝ) (hR : 1 ≤ R) (hRr : r₀ ≤ R * θ ^ K) :
      k * (q * π * ((1 - θ) * S) * R ^ 2 - (1 - θ) * K) ≤ B + α / 2 * R ^ 2 := by
    set T := ((hfin R).sdiff (t := {0})).toFinset
    have hT (γ : ℂ) : γ ∈ T ↔ γ ∈ Z ∧ ‖γ‖ ≤ R ∧ γ ≠ 0 := by
      simp [T, and_assoc]
    have h₁ := mul_sum_log_le_finsum_divisor hF hF₀ T fun γ hγ ↦
      ⟨by simpa using ((hT γ).mp hγ).2.1, hk γ ((hT γ).mp hγ).1⟩
    have h₂ := finsum_divisor_mul_log_le hF (by linarith : 0 < C) hR
      (add_nonneg (Real.log_nonneg hC) (by positivity)) hbound
    have h₃ := mul_sum_card_le_sum_log hθ₀ hθ₁ T
      (fun γ hγ ↦ ⟨norm_pos_iff.mpr ((hT γ).mp hγ).2.2, ((hT γ).mp hγ).2.1⟩) K
    have h₄ : ∀ j ∈ Finset.range K, q * π * R ^ 2 * θ ^ (2 * (j + 1)) - 1 ≤
        ((T.filter fun γ ↦ ‖γ‖ ≤ R * θ ^ (j + 1)).card : ℝ) := by
      intro j hj
      have hpow : θ ^ K ≤ θ ^ (j + 1) :=
        pow_le_pow_of_le_one hθ₀.le hθ₁.le (Finset.mem_range.mp hj)
      have hR₀ : 0 ≤ R := by linarith
      have hc := hr₀ _ (hRr.trans (mul_le_mul_of_nonneg_left hpow hR₀))
      have hn := ncard_inter_closedBall_le (ρ := R * θ ^ (j + 1)) (mul_le_of_le_one_right hR₀
        (pow_le_one₀ (n := j + 1) hθ₀.le hθ₁.le)) T hT
      have : q * π * (R * θ ^ (j + 1)) ^ 2 = q * π * R ^ 2 * θ ^ (2 * (j + 1)) := by ring
      linarith
    have h₅ := Finset.sum_le_sum h₄
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at h₅
    have hlog : 1 - θ ≤ Real.log θ⁻¹ := by
      simpa using Real.one_sub_inv_le_log_of_pos (inv_pos.mpr hθ₀)
    have hcard : 0 ≤ ∑ j ∈ Finset.range K,
        ((T.filter fun γ ↦ ‖γ‖ ≤ R * θ ^ (j + 1)).card : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have h₆ : (1 - θ) * (q * π * R ^ 2 * S - K) ≤ ∑ γ ∈ T, Real.log (R * ‖γ‖⁻¹) := by
      nlinarith [mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr hθ₁.le),
        mul_le_mul_of_nonneg_right hlog hcard]
    nlinarith [mul_le_mul_of_nonneg_left h₆ hkR.le]
  -- Choose `R` large enough.
  have hgap : 0 < k * q * π * ((1 - θ) * S) - α / 2 := by linarith
  obtain ⟨R, ⟨hR₁, hR₂⟩, hR₃⟩ := ((Filter.eventually_ge_atTop 1).and
    ((Filter.eventually_ge_atTop (r₀ / θ ^ K)).mono fun R hR ↦
      (div_le_iff₀ (pow_pos hθ₀ K)).mp hR) |>.and
    (((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop hgap).eventually_gt_atTop
      (B + k * (1 - θ) * K))).exists
  nlinarith [key R hR₁ hR₂]

/-- An entire function of growth `exp (α |z|² / 2)` that vanishes to order at least `k` at every
point of a set `Z` whose lower density, multiplied by `k`, exceeds `α / π` vanishes identically. -/
theorem eq_zero_of_le_analyticOrderAt_of_lt_lowerDensity {F : ℂ → ℂ} {α : ℝ}
    (hF : F ∈ entireGaussianGrowth α) {Z : Set ℂ} {k : ℕ}
    (hk : ∀ z ∈ Z, (k : ℕ∞) ≤ analyticOrderAt F z)
    (hZ : ENNReal.ofReal (α / π) < k * lowerDensity Z) : F = 0 := by
  obtain ⟨hF, C, hbound⟩ := hF
  refine eq_zero_of_lt_lowerDensity_aux (le_max_right α 0) (le_max_right C 1) ?_ hF
    (fun z ↦ ?_) hk
  · rcases le_total α 0 with h | h
    · rw [max_eq_right h, zero_div]
      rwa [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg h Real.pi_pos.le),
        ← ENNReal.ofReal_zero] at hZ
    · rwa [max_eq_left h]
  · calc ‖F z‖ ≤ C * Real.exp (α / 2 * ‖z‖ ^ 2) := hbound z
      _ ≤ max C 1 * Real.exp (max α 0 / 2 * ‖z‖ ^ 2) := by
          refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            (zero_le_one.trans (le_max_right _ _))
          gcongr
          exact le_max_left _ _

/-- A set of lower density greater than `α / π` is a vanishing set of uniqueness for the entire
functions of growth `exp (α |z|² / 2)`. -/
theorem isVanishingUniquenessSet_entireGaussianGrowth_of_lt_lowerDensity {Z : Set ℂ} {α : ℝ}
    (hZ : ENNReal.ofReal (α / π) < lowerDensity Z) :
    IsVanishingUniquenessSet (entireGaussianGrowth α) Z :=
  fun _ hF hzero ↦ eq_zero_of_le_analyticOrderAt_of_lt_lowerDensity hF (k := 1)
    (fun _ hz ↦ one_le_analyticOrderAt hF.1 (hzero hz)) (by rwa [Nat.cast_one, one_mul])

/-- A lattice of covolume less than `π / α` is a vanishing set of uniqueness for the entire
functions of growth `exp (α |z|² / 2)`. -/
theorem isVanishingUniquenessSet_entireGaussianGrowth_zlattice (Γ : Submodule ℤ ℂ)
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] {α : ℝ} (hcovol : ZLattice.covolume Γ < π / α) :
    IsVanishingUniquenessSet (entireGaussianGrowth α) Γ := by
  refine isVanishingUniquenessSet_entireGaussianGrowth_of_lt_lowerDensity ?_
  have hcov := ZLattice.covolume_pos Γ MeasureTheory.volume
  rw [lowerDensity_zlattice, ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hcov)]
  rcases le_or_gt α 0 with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg h Real.pi_pos.le).trans_lt (inv_pos.mpr hcov)
  · rw [lt_div_iff₀ h] at hcovol
    rw [div_lt_iff₀ Real.pi_pos, inv_mul_eq_div, lt_div_iff₀ hcov]
    linarith

end PhaseRetrieval
