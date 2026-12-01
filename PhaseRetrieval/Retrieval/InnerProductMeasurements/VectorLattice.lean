/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.InnerProductMeasurements.ComplementProperty.Real
import PhaseRetrieval.Retrieval.InnerProductMeasurements.Stability.Basic
import PhaseRetrieval.Retrieval.VectorLattices.Real.DisjointVectors
import BanLat.Examples.Ellp.Sum

/-!
# Real inner product measurements as lattice absolute values

Over the real scalar field, the magnitude measurements of a family `Φ` are the lattice absolute
values of its analysis coefficients in `ℓ²`: `𝓐 f = |𝓣 f|`. Hence `Φ` does phase retrieval (PR)
exactly when the range of `𝓣` does PR in the vector lattice `ℓ²`, and stable phase retrieval (SPR)
transfers between the two settings with constants rescaled by the frame bounds. As a consequence,
the characterizations of PR and SPR by disjoint and almost-disjoint vectors carry over to
families of vectors in real Hilbert spaces.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {H : Type*}
variable [NormedAddCommGroup H]
variable [InnerProductSpace ℝ H]
variable {I : Type*}

/-! ## Magnitudes as lattice absolute values -/

/-- Over the reals, the magnitude analysis operator is the lattice absolute value of the analysis
operator. -/
theorem magnitudeAnalysisOperator_eq_abs_analysisOperator {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := ℝ) Φ) (f : H) :
    𝓐 hΦ f = |𝓣 hΦ f| := by
  ext n
  simp [lp.coeFn_abs, real_inner_comm]

private lemma magnitudeAnalysisOperator_eq_comp {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := ℝ) Φ) :
    𝓐 hΦ = (fun u : lp (fun _ : I ↦ ℝ) 2 ↦ |u|) ∘ 𝓣 hΦ :=
  funext (magnitudeAnalysisOperator_eq_abs_analysisOperator hΦ)

/-! ## Transfer of PR and SPR -/

/-- If the analysis operator is injective, `Φ` does PR exactly when the range of `𝓣` does PR in
`ℓ²`. -/
theorem does_PR_iff_does_PR_range_analysisOperator {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := ℝ) Φ) (hT : Function.Injective (𝓣 hΦ)) :
    does_PR (𝕜 := ℝ) Φ ↔ VectorLattices.Real.does_PR (Set.range (𝓣 hΦ)) := by
  rw [does_PR_iff_is_phase_retrievable_magnitudeAnalysisOperator hΦ,
    magnitudeAnalysisOperator_eq_comp]
  exact is_phase_retrievable_comp_iff hT _

/-- If the range of `𝓣` does `C`-Lipschitz-SPR in `ℓ²` and `A` is a lower frame bound, then `Φ`
does `(C / √A)`-Lipschitz-SPR. -/
theorem does_lipschitz_SPR_with_of_range_analysisOperator {Φ : I → H} {A C : ℝ}
    (hΦ : has_square_summable_coefficients (𝕜 := ℝ) Φ) (hA : is_lower_frame_bound (𝕜 := ℝ) A Φ)
    (h : VectorLattices.Real.does_lipschitz_SPR_with C (Set.range (𝓣 hΦ))) :
    does_lipschitz_SPR_with (𝕜 := ℝ) Φ (C / Real.sqrt A) := by
  refine ⟨hΦ, (has_lipschitz_SPR_on_univ_iff _ _).1 ?_⟩
  rw [magnitudeAnalysisOperator_eq_comp]
  exact has_lipschitz_SPR_on_comp (Real.sqrt_pos.2 hA.pos)
    (hA.sqrt_mul_norm_le_norm_analysisOperator hΦ) (by rwa [Set.image_univ])

/-- If `Φ` does `C`-Lipschitz-SPR and `B` is an upper frame bound, then the range of `𝓣` does
`(C * √B)`-Lipschitz-SPR in `ℓ²`. -/
theorem range_analysisOperator_does_lipschitz_SPR_with {Φ : I → H} {B C : ℝ}
    (hB : is_upper_frame_bound (𝕜 := ℝ) B Φ) (h : does_lipschitz_SPR_with (𝕜 := ℝ) Φ C) :
    VectorLattices.Real.does_lipschitz_SPR_with (C * Real.sqrt B) (Set.range (𝓣 hB.summable)) := by
  obtain ⟨hΦ, h⟩ := h
  rw [← has_lipschitz_SPR_on_univ_iff, magnitudeAnalysisOperator_eq_comp] at h
  rw [← Set.image_univ]
  exact has_lipschitz_SPR_on_image (Real.sqrt_pos.2 hB.pos) hB.norm_analysisOperator_le h

/-- For a frame with bounds `A ≤ B`, `(C, γ)`-Hölder-SPR of the range of `𝓣` in `ℓ²` gives
`(C * √B ^ (1 - γ) / √A, γ)`-Hölder-SPR of `Φ`. -/
theorem does_holder_SPR_with_of_range_analysisOperator {Φ : I → H} {A B C γ : ℝ}
    (hΦ : is_frame_with_bounds (𝕜 := ℝ) A B Φ)
    (h : VectorLattices.Real.does_holder_SPR_with C γ
      (Set.range (𝓣 hΦ.upper_frame_bound.summable))) :
    does_holder_SPR_with (𝕜 := ℝ) Φ (C * Real.sqrt B ^ (1 - γ) / Real.sqrt A) γ := by
  have hs : has_square_summable_coefficients (𝕜 := ℝ) Φ := hΦ.upper_frame_bound.summable
  refine ⟨hs, (has_holder_SPR_on_univ_iff _ _ _).1 ?_⟩
  rw [magnitudeAnalysisOperator_eq_comp]
  exact has_holder_SPR_on_comp (Real.sqrt_pos.2 hΦ.lower_frame_bound.pos)
    (Real.sqrt_pos.2 hΦ.upper_frame_bound.pos)
    (hΦ.lower_frame_bound.sqrt_mul_norm_le_norm_analysisOperator _)
    hΦ.upper_frame_bound.norm_analysisOperator_le (by rwa [Set.image_univ])

/-- For a frame with bounds `A ≤ B`, `(C, γ)`-Hölder-SPR of `Φ` gives
`(C * √B / √A ^ (1 - γ), γ)`-Hölder-SPR of the range of `𝓣` in `ℓ²`. -/
theorem range_analysisOperator_does_holder_SPR_with {Φ : I → H} {A B C γ : ℝ}
    (hΦ : is_frame_with_bounds (𝕜 := ℝ) A B Φ) (h : does_holder_SPR_with (𝕜 := ℝ) Φ C γ) :
    VectorLattices.Real.does_holder_SPR_with (C * Real.sqrt B / Real.sqrt A ^ (1 - γ)) γ
      (Set.range (𝓣 hΦ.upper_frame_bound.summable)) := by
  obtain ⟨hs, h⟩ := h
  rw [← has_holder_SPR_on_univ_iff, magnitudeAnalysisOperator_eq_comp] at h
  rw [← Set.image_univ]
  exact has_holder_SPR_on_image (Real.sqrt_pos.2 hΦ.lower_frame_bound.pos)
    (Real.sqrt_pos.2 hΦ.upper_frame_bound.pos)
    (hΦ.lower_frame_bound.sqrt_mul_norm_le_norm_analysisOperator _)
    hΦ.upper_frame_bound.norm_analysisOperator_le h

/-! ## Disjointness characterizations -/

private lemma min_abs_abs_eq_zero_iff (a b : ℝ) : min |a| |b| = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    rcases min_choice |a| |b| with hm | hm <;> rw [hm, abs_eq_zero] at h <;> simp [h]
  · rintro (rfl | rfl) <;> simp

/-- The analysis coefficients of `f` and `g` are disjoint in `ℓ²` exactly when at every index
one of the two coefficients vanishes. -/
theorem abs_inf_abs_analysisOperator_eq_zero_iff {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := ℝ) Φ) (f g : H) :
    |𝓣 hΦ f| ⊓ |𝓣 hΦ g| = 0 ↔ ∀ n : I, ⟪f, Φ n⟫_ℝ = 0 ∨ ⟪g, Φ n⟫_ℝ = 0 := by
  simp only [lp.ext_iff, funext_iff, lp.coeFn_inf, lp.coeFn_abs, analysisOperator_apply,
    lp.coeFn_zero, Pi.zero_apply, real_inner_comm, min_abs_abs_eq_zero_iff]

/-- A family with square summable coefficients does PR exactly when the analysis coefficients of
any two nonzero vectors are not disjoint in `ℓ²`. -/
theorem does_PR_iff_abs_inf_abs_analysisOperator_ne_zero {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := ℝ) Φ) :
    does_PR (𝕜 := ℝ) Φ ↔ ∀ f g : H, f ≠ 0 → g ≠ 0 → |𝓣 hΦ f| ⊓ |𝓣 hΦ g| ≠ 0 := by
  simp only [does_PR_iff_forall_exists_inner_ne_zero, ne_eq,
    abs_inf_abs_analysisOperator_eq_zero_iff hΦ, not_forall, not_or]

private lemma does_lipschitz_SPR_iff_range_analysisOperator {Φ : I → H} {A B : ℝ}
    (hs : has_square_summable_coefficients (𝕜 := ℝ) Φ)
    (hΦ : is_frame_with_bounds (𝕜 := ℝ) A B Φ) :
    does_lipschitz_SPR (𝕜 := ℝ) Φ ↔ VectorLattices.Real.does_lipschitz_SPR (Set.range (𝓣 hs)) :=
  ⟨fun ⟨C, h⟩ ↦ ⟨C * Real.sqrt B, range_analysisOperator_does_lipschitz_SPR_with
      hΦ.upper_frame_bound h⟩,
    fun ⟨C, h⟩ ↦ ⟨C / Real.sqrt A, does_lipschitz_SPR_with_of_range_analysisOperator hs
      hΦ.lower_frame_bound h⟩⟩

private lemma norm_abs_inf_abs_analysisOperator_sq {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := ℝ) Φ) (f g : H) :
    ‖|𝓣 hΦ f| ⊓ |𝓣 hΦ g|‖ ^ 2 = ∑' n : I, (min |⟪f, Φ n⟫_ℝ| |⟪g, Φ n⟫_ℝ|) ^ 2 := by
  simpa [lp.coeFn_inf, lp.coeFn_abs, real_inner_comm, Real.norm_eq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (|𝓣 hΦ f| ⊓ |𝓣 hΦ g|)

private lemma mul_norm_abs_inf_abs_le {x y : lp (fun _ : I ↦ ℝ) 2} {c s t : ℝ} (hc : 0 ≤ c)
    (hs : c ≤ s) (ht : c ≤ t) : c * ‖|x| ⊓ |y|‖ ≤ ‖|s • x| ⊓ |t • y|‖ := by
  rw [← Real.norm_of_nonneg hc, ← norm_smul]
  refine norm_le_norm_of_abs_le_abs (lp.le_def.2 fun i ↦ ?_)
  simp only [lp.coeFn_abs, lp.coeFn_inf, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg hc, abs_of_nonneg (hc.trans hs), abs_of_nonneg (hc.trans ht),
    abs_of_nonneg (le_inf (abs_nonneg _) (abs_nonneg _))]
  rw [mul_min_of_nonneg _ _ hc]
  exact min_le_min (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    (mul_le_mul_of_nonneg_right ht (abs_nonneg _))

private lemma mul_le_norm_abs_inf_abs_analysisOperator {Φ : I → H} {c a b δ : ℝ}
    (hs : has_square_summable_coefficients (𝕜 := ℝ) Φ) (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b)
    {f g : H} (h : δ ≤ ‖|𝓣 hs (a⁻¹ • f)| ⊓ |𝓣 hs (b⁻¹ • g)|‖) :
    c * δ ≤ ‖|𝓣 hs f| ⊓ |𝓣 hs g|‖ :=
  calc
    _ ≤ c * ‖|𝓣 hs (a⁻¹ • f)| ⊓ |𝓣 hs (b⁻¹ • g)|‖ := mul_le_mul_of_nonneg_left h hc.le
    _ ≤ ‖|a • 𝓣 hs (a⁻¹ • f)| ⊓ |b • 𝓣 hs (b⁻¹ • g)|‖ := mul_norm_abs_inf_abs_le hc.le ha hb
    _ = ‖|𝓣 hs f| ⊓ |𝓣 hs g|‖ := by
      rw [← map_smul, ← map_smul, smul_inv_smul₀ (hc.trans_le ha).ne',
        smul_inv_smul₀ (hc.trans_le hb).ne']

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}
    (ha : 0 < a) {x : E} (hx : ‖x‖ = a) : ‖a⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, hx, inv_mul_cancel₀ ha.ne']

private lemma sqrt_mul_le_norm_abs_inf_abs {Φ : I → H} {A δ : ℝ}
    (hs : has_square_summable_coefficients (𝕜 := ℝ) Φ) (hA : is_lower_frame_bound (𝕜 := ℝ) A Φ)
    (h : ∀ f g : H, ‖𝓣 hs f‖ = 1 → ‖𝓣 hs g‖ = 1 → δ ≤ ‖|𝓣 hs f| ⊓ |𝓣 hs g|‖)
    {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    Real.sqrt A * δ ≤ ‖|𝓣 hs f| ⊓ |𝓣 hs g|‖ := by
  have hA' : 0 < Real.sqrt A := Real.sqrt_pos.2 hA.pos
  have hfA : Real.sqrt A ≤ ‖𝓣 hs f‖ := by
    simpa [hf] using hA.sqrt_mul_norm_le_norm_analysisOperator hs f
  have hgA : Real.sqrt A ≤ ‖𝓣 hs g‖ := by
    simpa [hg] using hA.sqrt_mul_norm_le_norm_analysisOperator hs g
  exact mul_le_norm_abs_inf_abs_analysisOperator hs hA' hfA hgA
    (h _ _ (by rw [map_smul]; exact norm_inv_smul_eq_one (hA'.trans_le hfA) rfl)
      (by rw [map_smul]; exact norm_inv_smul_eq_one (hA'.trans_le hgA) rfl))

private lemma inv_sqrt_mul_le_norm_abs_inf_abs {Φ : I → H} {B δ : ℝ}
    (hs : has_square_summable_coefficients (𝕜 := ℝ) Φ) (hB : is_upper_frame_bound (𝕜 := ℝ) B Φ)
    (h : ∀ f g : H, ‖f‖ = 1 → ‖g‖ = 1 → δ ≤ ‖|𝓣 hs f| ⊓ |𝓣 hs g|‖)
    {f g : H} (hf : ‖𝓣 hs f‖ = 1) (hg : ‖𝓣 hs g‖ = 1) :
    (Real.sqrt B)⁻¹ * δ ≤ ‖|𝓣 hs f| ⊓ |𝓣 hs g|‖ := by
  have hB' : 0 < Real.sqrt B := Real.sqrt_pos.2 hB.pos
  have hfB : (Real.sqrt B)⁻¹ ≤ ‖f‖ :=
    (inv_le_iff_one_le_mul₀' hB').2 (hf.symm.trans_le (hB.norm_analysisOperator_le f))
  have hgB : (Real.sqrt B)⁻¹ ≤ ‖g‖ :=
    (inv_le_iff_one_le_mul₀' hB').2 (hg.symm.trans_le (hB.norm_analysisOperator_le g))
  exact mul_le_norm_abs_inf_abs_analysisOperator hs (inv_pos.2 hB') hfB hgB
    (h _ _ (norm_inv_smul_eq_one ((inv_pos.2 hB').trans_le hfB) rfl)
      (norm_inv_smul_eq_one ((inv_pos.2 hB').trans_le hgB) rfl))

/-- A frame does Lipschitz-SPR exactly when the overlap `∑ n, (min |⟪f, Φ n⟫| |⟪g, Φ n⟫|) ^ 2`
is bounded below uniformly over unit vectors `f, g`. -/
theorem does_lipschitz_SPR_iff_exists_uniform_inf_abs_bound {Φ : I → H}
    (hΦ : is_frame (𝕜 := ℝ) Φ) :
    does_lipschitz_SPR (𝕜 := ℝ) Φ ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ f g : H, ‖f‖ = 1 → ‖g‖ = 1 →
        δ ≤ ∑' n : I, (min |⟪f, Φ n⟫_ℝ| |⟪g, Φ n⟫_ℝ|) ^ 2 := by
  obtain ⟨A, B, hAB⟩ := hΦ
  have hs : has_square_summable_coefficients (𝕜 := ℝ) Φ := hAB.upper_frame_bound.summable
  have hA : 0 < Real.sqrt A := Real.sqrt_pos.2 hAB.lower_frame_bound.pos
  have hB : 0 < Real.sqrt B := Real.sqrt_pos.2 hAB.upper_frame_bound.pos
  rw [does_lipschitz_SPR_iff_range_analysisOperator hs hAB, ← LinearMap.coe_range,
    VectorLattices.Real.does_lipschitz_SPR_iff_exists_uniform_inf_abs_bound]
  simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    ← norm_abs_inf_abs_analysisOperator_sq hs]
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨(Real.sqrt A * δ) ^ 2, pow_pos (mul_pos hA hδ) 2, fun f g hf hg ↦
      pow_le_pow_left₀ (mul_pos hA hδ).le
        (sqrt_mul_le_norm_abs_inf_abs hs hAB.lower_frame_bound h hf hg) 2⟩
  · rintro ⟨δ, hδ, h⟩
    refine ⟨(Real.sqrt B)⁻¹ * Real.sqrt δ, mul_pos (inv_pos.2 hB) (Real.sqrt_pos.2 hδ),
      fun f g hf hg ↦ inv_sqrt_mul_le_norm_abs_inf_abs hs hAB.upper_frame_bound
        (fun f g hf hg ↦ ?_) hf hg⟩
    exact (Real.sqrt_le_sqrt (h f g hf hg)).trans_eq (Real.sqrt_sq (norm_nonneg _))

end PhaseRetrieval.InnerProductMeasurements
