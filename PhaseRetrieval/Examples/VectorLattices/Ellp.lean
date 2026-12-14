/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.InnerProductMeasurements.VectorLattice

/-!
# Failure of SPR in infinite-dimensional subspaces of ℓᵖ

For `1 ≤ p < ∞`, no infinite-dimensional linear subspace of real or complex `ℓᵖ`
does Lipschitz stable phase retrieval (SPR) for coordinatewise modulus measurements.

An example transfers frame SPR to the analysis range in `ℓ²`, showing that countable
real frames in infinite-dimensional inner product spaces cannot do Lipschitz-SPR.
-/

open scoped ENNReal lp

namespace PhaseRetrieval.VectorLattices.Ellp

variable {𝕜 : Type*} [RCLike 𝕜]
variable {p : ENNReal} [Fact (1 ≤ p)]

/-- An infinite-dimensional subspace of `ℓᵖ` contains a unit vector vanishing on any
prescribed initial segment. -/
theorem exists_unit_eq_zero_on_initial_segment
    (F : Submodule 𝕜 ℓ^p(ℕ, 𝕜)) (hF : ¬ FiniteDimensional 𝕜 F) (N : ℕ) :
    ∃ v ∈ F, ‖v‖ = 1 ∧ ∀ n < N, v n = 0 := by
  let T : F →ₗ[𝕜] (Fin N → 𝕜) :=
    LinearMap.pi fun i ↦ (lp.evalₗ (𝕜 := 𝕜) (fun _ : ℕ ↦ 𝕜) p i).comp F.subtype
  have hker : LinearMap.ker T ≠ ⊥ := fun h ↦
    hF (FiniteDimensional.of_injective T (LinearMap.ker_eq_bot.mp h))
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨((‖v‖⁻¹ : 𝕜) • v : F), ((‖v‖⁻¹ : 𝕜) • v : F).property,
    norm_smul_inv_norm (𝕜 := 𝕜) (E := F) hv0, ?_⟩
  intro n hn
  have hvn : (v : ℓ^p(ℕ, 𝕜)) n = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨n, hn⟩
  change (‖v‖⁻¹ : 𝕜) * (v : ℓ^p(ℕ, 𝕜)) n = 0
  rw [hvn, mul_zero]

private lemma norm_inf_le_norm_sub_sum_single (u v : ℓ^p(ℕ, 𝕜)) (N : ℕ)
    (hv : ∀ n < N, v n = 0) :
    ‖lp.toNorm u ⊓ lp.toNorm v‖ ≤ ‖u - ∑ i ∈ Finset.range N, lp.single p i (u i)‖ := by
  apply lp.norm_mono (ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p)))
  intro i
  change ‖min ‖u i‖ ‖v i‖‖ ≤ _
  simp only [Real.norm_of_nonneg (le_min (norm_nonneg _) (norm_nonneg _)),
    lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_single, Pi.sub_apply, Finset.sum_apply,
    Finset.sum_pi_single]
  by_cases hi : i < N
  · simp [hv i hi, Finset.mem_range, hi]
  · simpa only [Finset.mem_range, hi, ite_false, sub_zero] using min_le_left ‖u i‖ ‖v i‖

/-- Given any `u ∈ ℓᵖ`, an infinite-dimensional subspace contains a unit vector
vanishing on a prescribed initial segment and having arbitrarily small overlap with `u`. -/
theorem exists_unit_norm_inf_lt (hp : p ≠ ∞)
    (F : Submodule 𝕜 ℓ^p(ℕ, 𝕜)) (hF : ¬ FiniteDimensional 𝕜 F)
    (u : ℓ^p(ℕ, 𝕜)) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ v ∈ F, ‖v‖ = 1 ∧ (∀ n < N, v n = 0) ∧
      ‖lp.toNorm u ⊓ lp.toNorm v‖ < ε := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (lp.hasSum_single hp u).tendsto_sum_nat ε hε
  obtain ⟨v, hv, hvn, hzero⟩ := exists_unit_eq_zero_on_initial_segment F hF (max N M)
  refine ⟨v, hv, hvn, fun n hn ↦ hzero n (hn.trans_le (le_max_left N M)),
    (norm_inf_le_norm_sub_sum_single u v (max N M) hzero).trans_lt ?_⟩
  simpa only [dist_eq_norm, norm_sub_rev] using hM (max N M) (le_max_right N M)

/-- Every infinite-dimensional subspace of real or complex `ℓᵖ` contains pairs of
unit vectors whose coordinatewise modulus infimum has arbitrarily small norm. -/
theorem exists_almost_disjoint (hp : p ≠ ∞)
    (F : Submodule 𝕜 ℓ^p(ℕ, 𝕜)) (hF : ¬ FiniteDimensional 𝕜 F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u ∈ F, ∃ v ∈ F,
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖lp.toNorm u ⊓ lp.toNorm v‖ < ε := by
  obtain ⟨u, hu, hun, _⟩ := exists_unit_eq_zero_on_initial_segment F hF 0
  obtain ⟨v, hv, hvn, _, huv⟩ := exists_unit_norm_inf_lt hp F hF u 0 ε hε
  exact ⟨u, hu, v, hv, hun, hvn, huv⟩

private lemma norm_toNorm_add_sub_toNorm_sub_le (u v : ℓ^p(ℕ, 𝕜)) :
    ‖lp.toNorm (u + v) - lp.toNorm (u - v)‖ ≤
      2 * ‖lp.toNorm u ⊓ lp.toNorm v‖ := by
  calc
    _ ≤ ‖(2 : ℝ) • (lp.toNorm u ⊓ lp.toNorm v)‖ := by
      apply lp.norm_mono (ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p)))
      intro i
      change ‖‖u i + v i‖ - ‖u i - v i‖‖ ≤ ‖2 * min ‖u i‖ ‖v i‖‖
      have h : ‖u i - v i‖ - ‖u i + v i‖ ≤ 2 * min ‖u i‖ ‖v i‖ := by
        simpa only [← sub_eq_add_neg, sub_neg_eq_add, norm_neg] using
          norm_add_sub_norm_sub_le_two_mul_min (u i) (-v i)
      simpa only [Real.norm_eq_abs] using
        (abs_le.mpr ⟨by linarith, norm_add_sub_norm_sub_le_two_mul_min (u i) (v i)⟩).trans
          (le_abs_self _)
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma norm_mul_le_add_overlap (a b z w : 𝕜) (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) :
    ‖a * z‖ ≤ ‖a * z + b * w‖ + 2 * min ‖z‖ ‖w‖ := by
  have ht := norm_sub_le (a * z + b * w) (b * w)
  simp only [add_sub_cancel_right, norm_mul] at ht ⊢
  rcases le_total ‖z‖ ‖w‖ with h | h
  · rw [min_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg z), norm_nonneg (a * z + b * w)]
  · rw [min_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg w)]

private lemma norm_smul_le_norm_add_smul_add_overlap (a b : 𝕜)
    (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) (u v : ℓ^p(ℕ, 𝕜)) :
    ‖a‖ * ‖u‖ ≤ ‖a • u + b • v‖ + 2 * ‖lp.toNorm u ⊓ lp.toNorm v‖ := by
  calc
    ‖a‖ * ‖u‖ = ‖lp.toNorm (a • u)‖ := by rw [lp.norm_toNorm, norm_smul]
    _ ≤ ‖lp.toNorm (a • u + b • v) + (2 : ℝ) • (lp.toNorm u ⊓ lp.toNorm v)‖ := by
      apply lp.norm_mono (ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p)))
      intro i
      change ‖‖a * u i‖‖ ≤ ‖‖a * u i + b * v i‖ + 2 * min ‖u i‖ ‖v i‖‖
      simpa only [Real.norm_eq_abs, abs_norm] using
        (norm_mul_le_add_overlap a b (u i) (v i) ha hb).trans (le_abs_self _)
    _ ≤ ‖a • u + b • v‖ + 2 * ‖lp.toNorm u ⊓ lp.toNorm v‖ := by
      simpa only [lp.norm_toNorm, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        using norm_add_le (lp.toNorm (a • u + b • v))
          ((2 : ℝ) • (lp.toNorm u ⊓ lp.toNorm v))

private lemma one_sub_two_mul_norm_inf_le_phaseDistance_add_sub
    (u v : ℓ^p(ℕ, 𝕜)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - 2 * ‖lp.toNorm u ⊓ lp.toNorm v‖ ≤
      PhaseRetrieval.phaseDistance 𝕜 (u + v) (u - v) := by
  obtain ⟨ω, hω, hphase⟩ := PhaseRetrieval.exists_phaseDistance_eq_norm_sub_smul
    (𝕜 := 𝕜) (u + v) (u - v)
  have hminus : ‖(1 : 𝕜) - ω‖ ≤ 2 := by
    simpa only [norm_one, hω, one_add_one_eq_two] using norm_sub_le (1 : 𝕜) ω
  have hplus : ‖(1 : 𝕜) + ω‖ ≤ 2 := by
    simpa only [norm_one, hω, one_add_one_eq_two] using norm_add_le (1 : 𝕜) ω
  have h₁ := norm_smul_le_norm_add_smul_add_overlap (1 - ω) (1 + ω) hminus hplus u v
  have h₂ := norm_smul_le_norm_add_smul_add_overlap (1 + ω) (1 - ω) hplus hminus v u
  have hid : (1 - ω) • u + (1 + ω) • v = (u + v) - ω • (u - v) := by module
  have hsum : 2 ≤ ‖(1 : 𝕜) - ω‖ + ‖1 + ω‖ := by
    simpa only [sub_add_add_cancel, one_add_one_eq_two, RCLike.norm_ofNat] using
      norm_add_le ((1 : 𝕜) - ω) (1 + ω)
  simp only [hu, hv, mul_one, add_comm ((1 + ω) • v), hid, inf_comm (lp.toNorm v),
    ← hphase] at h₁ h₂
  linarith

/-- Coordinatewise modulus measurements admit no Lipschitz-SPR constant on an
infinite-dimensional subspace of real or complex `ℓᵖ`. -/
theorem not_exists_hasLipschitzSPROn_toNorm_of_not_finiteDimensional (hp : p ≠ ∞)
    (F : Submodule 𝕜 ℓ^p(ℕ, 𝕜)) (hF : ¬ FiniteDimensional 𝕜 F) :
    ¬ ∃ C : ℝ, PhaseRetrieval.HasLipschitzSPROn 𝕜
      (lp.toNorm : ℓ^p(ℕ, 𝕜) → ℓ^p(ℕ, ℝ)) C (F : Set ℓ^p(ℕ, 𝕜)) := by
  rintro ⟨C, hC⟩
  obtain ⟨u, hu, v, hv, hun, hvn, huv⟩ :=
    exists_almost_disjoint hp F hF (1 / (4 * (C + 1)))
      (by have := hC.1; positivity)
  have hb := hC.2 (u + v) (F.add_mem hu hv) (u - v) (F.sub_mem hu hv)
  have hbound := (one_sub_two_mul_norm_inf_le_phaseDistance_add_sub u v hun hvn).trans
    (hb.trans (mul_le_mul_of_nonneg_left (norm_toNorm_add_sub_toNorm_sub_le u v) hC.1.le))
  have hsmall := (lt_div_iff₀ (by have := hC.1; positivity : 0 < 4 * (C + 1))).mp huv
  nlinarith [norm_nonneg (lp.toNorm u ⊓ lp.toNorm v)]

end PhaseRetrieval.VectorLattices.Ellp

namespace PhaseRetrieval.VectorLattices.Real

variable {p : ENNReal} [Fact (1 ≤ p)]

/-- No infinite-dimensional linear subspace of real `ℓᵖ` does Lipschitz-SPR. -/
theorem not_doesLipschitzSPR_ellp_of_not_finiteDimensional (hp : p ≠ ∞)
    (F : Submodule ℝ ℓ^p(ℕ, ℝ)) (hF : ¬ FiniteDimensional ℝ F) :
    ¬ DoesLipschitzSPR (F : Set ℓ^p(ℕ, ℝ)) := by
  apply (not_doesLipschitzSPR_iff_exists_almost_disjoint F).mpr
  intro ε hε
  simpa only [show (lp.toNorm : ℓ^p(ℕ, ℝ) → ℓ^p(ℕ, ℝ)) = abs from rfl] using
    Ellp.exists_almost_disjoint hp F hF ε hε

end PhaseRetrieval.VectorLattices.Real

namespace PhaseRetrieval.InnerProductMeasurements

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-!
Our next example illustrates how the bridge between frame measurements and vector lattice
measurements in `Retrieval/InnerProductMeasurements/VectorLattice` transfers the failure
of Lipschitz-SPR for lattice absolute-value measurements `M x = |x|` on
infinite-dimensional subspaces of real `ℓ²` to countable real frames in infinite-dimensional
inner product spaces. The conclusion is a special case of
`not_doesLipschitzSPR_of_not_finiteDimensional`, which needs no frame bounds.
-/

example (hH : ¬ FiniteDimensional ℝ H) {Φ : ℕ → H} {A B : ℝ}
    (hΦ : IsFrameWithBounds ℝ A B Φ) :
    ¬ DoesLipschitzSPR ℝ Φ := by
  -- The analysis operator embeds the space into an infinite-dimensional subspace of ℓ².
  let T := analysisOperator hΦ.isUpperFrameBound.summable
  have hT : Function.Injective T := by
    refine (LinearMap.ker_eq_bot).mp ((LinearMap.ker_eq_bot').mpr fun f hf ↦ ?_)
    have hb : Real.sqrt A * ‖f‖ ≤ ‖T f‖ :=
      hΦ.isLowerFrameBound.sqrt_mul_norm_le_norm_analysisOperator _ f
    simpa [hf, mul_nonpos_iff, (Real.sqrt_pos.mpr hΦ.isLowerFrameBound.pos).not_ge]
      using hb
  have hF : ¬ FiniteDimensional ℝ T.range := fun _ ↦
    hH (FiniteDimensional.of_injective T.rangeRestrict
      (T.injective_rangeRestrict_iff.mpr hT))
  -- Frame SPR transfers to lattice SPR on the analysis range.
  rintro ⟨C, hC⟩
  have hRange := range_analysisOperator_doesLipschitzSPRWith
    hΦ.isUpperFrameBound hC
  -- The ℓᵖ obstruction at p = 2 rules out this lattice SPR.
  refine VectorLattices.Real.not_doesLipschitzSPR_ellp_of_not_finiteDimensional
    (by norm_num) T.range hF ⟨C * Real.sqrt B, ?_⟩
  simpa only [LinearMap.coe_range] using hRange

end PhaseRetrieval.InnerProductMeasurements
