/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.Stability
import PhaseRetrieval.Analysis.NormedSpace.EuclideanRenorming

/-!
# Separated pairs and orthogonal reduction

For a measurement map `M` that ignores global phases and whose discrepancy `‖M f - M g‖` does not
increase under the mixing `(f, g) ↦ (f - r • (f + g), g - r • (f + g))` with `0 ≤ r ≤ 1 / 2`,
every pair `(f, g)` in a subspace can be replaced by a separated pair `(u, v)` with
`inf_{‖ω‖ = 1} ‖f - ω • g‖ ≤ A * inf_{‖ω‖ = 1} ‖u - ω • v‖` and `‖M u - M v‖ ≤ ‖M f - M g‖`.
Stable phase retrieval (SPR) estimates therefore only need to be tested on separated pairs.

In inner product spaces the replacement can be chosen orthogonal with `A = 1`, so Lipschitz-SPR
reduces to orthogonal pairs. In real quasi-normed spaces almost-orthogonal pairs suffice and the
recovery constant is preserved. In complex quasi-normed spaces the reduction assumes a constant
`D` such that the span of any two linearly independent vectors of the subspace admits a linear
equivalence `e` onto the Euclidean plane `ℂ²` with `‖x‖ ≤ ‖e x‖ ≤ D * ‖x‖`; the recovery constant
is then multiplied by `D`. In normed spaces this assumption always holds with `D = √2`.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval

section ScalarMixing

/-!
## The scalar mixing inequality
-/

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma abs_sub_le_of_sq_sub_eq {u v a b t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hsum : t * (a + b) ≤ u + v)
    (hsq : u ^ 2 - v ^ 2 = t * (a ^ 2 - b ^ 2)) :
    |u - v| ≤ |a - b| := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · rw [show u - v = 0 by linarith, abs_zero]
    exact abs_nonneg _
  · refine le_of_mul_le_mul_right ?_ h
    calc |u - v| * (u + v) = |(u - v) * (u + v)| := by rw [abs_mul, abs_of_pos h]
      _ = |a - b| * (t * (a + b)) := by
        rw [show (u - v) * (u + v) = (a - b) * (t * (a + b)) by linear_combination hsq,
          abs_mul, abs_of_nonneg (mul_nonneg ht (add_nonneg ha hb))]
      _ ≤ |a - b| * (u + v) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

private lemma mul_norm_le_of_mixing (a b : 𝕜) {r : ℝ} (hr : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    (1 - 2 * r) * ‖a‖ ≤
      (1 - r) * ‖a - (r : 𝕜) * (a + b)‖ + r * ‖b - (r : 𝕜) * (a + b)‖ := by
  have heq : ((1 - 2 * r : ℝ) : 𝕜) * a = ((1 - r : ℝ) : 𝕜) * (a - (r : 𝕜) * (a + b)) +
      (r : 𝕜) * (b - (r : 𝕜) * (a + b)) := by
    push_cast
    ring
  simpa only [← heq, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hr,
    abs_of_nonneg (show 0 ≤ 1 - r by linarith), abs_of_nonneg (show 0 ≤ 1 - 2 * r by linarith)]
    using norm_add_le (((1 - r : ℝ) : 𝕜) * (a - (r : 𝕜) * (a + b)))
      ((r : 𝕜) * (b - (r : 𝕜) * (a + b)))

/-- For scalars `a`, `b` and `0 ≤ r ≤ 1 / 2`, replacing `(a, b)` by
`(a - r * (a + b), b - r * (a + b))` does not increase the distance between the moduli. -/
theorem abs_norm_sub_norm_le_of_mixing (a b : 𝕜) {r : ℝ} (hr : 0 ≤ r)
    (hr_half : r ≤ 1 / 2) :
    |‖a - (r : 𝕜) * (a + b)‖ - ‖b - (r : 𝕜) * (a + b)‖| ≤ |‖a‖ - ‖b‖| := by
  refine abs_sub_le_of_sq_sub_eq (t := 1 - 2 * r) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (by linarith) ?_ ?_
  · have ha := mul_norm_le_of_mixing a b hr hr_half
    have hb := mul_norm_le_of_mixing b a hr hr_half
    rw [add_comm b a] at hb
    linarith
  · simp only [RCLike.norm_sq_eq_def, map_sub, map_add, RCLike.re_ofReal_mul,
      RCLike.im_ofReal_mul]
    ring

end ScalarMixing

section InnerProduct

/-!
## Orthogonal reduction in real/complex inner product spaces
-/

variable {𝕜 H : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Given `f, g ∈ H` and a unimodular scalar `ω` such that `⟪f, ω • g⟫` is real
and nonnegative, the phase distance between `f` and `g` equals `‖f - ω • g‖`. -/
private lemma phaseDistance_eq_norm_sub_of_aligned_phase (f g : H) (ω : 𝕜)
    (hω : ‖ω‖ = 1) (hinner : ⟪f, ω • g⟫_𝕜 = (‖⟪f, g⟫_𝕜‖ : 𝕜)) :
    min_{‖α : 𝕜‖ = 1} ‖f - α • g‖ = ‖f - ω • g‖ := by
  apply le_antisymm (phaseDistance_le_norm_sub_smul f g hω)
  obtain ⟨α, hα, hd⟩ := exists_phaseDistance_eq_norm_sub_smul (𝕜 := 𝕜) f g
  have hre : RCLike.re ⟪f, α • g⟫_𝕜 ≤ ‖⟪f, g⟫_𝕜‖ := by
    simpa only [inner_smul_right, norm_mul, hα, one_mul] using
      RCLike.re_le_norm ⟪f, α • g⟫_𝕜
  rw [hd, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [norm_sub_sq (𝕜 := 𝕜), norm_smul, hω, hα, one_mul, hinner, RCLike.ofReal_re]
  linarith

/-- For a pair `f`, `g` such that `⟪f, g⟫ ∈ ℝ` and `‖f - g‖ ≤ ‖f + g‖`, there
exists `0 ≤ r ≤ 1 / 2` such that `f - r • (f + g)` and `g - r • (f + g)` are orthogonal
and the phase distance between them equals `‖f - g‖`. -/
private lemma exists_orthogonal_mixing_of_inner_im_eq_zero (f g : H)
    (hfg : ‖f - g‖ ≤ ‖f + g‖) (him : RCLike.im ⟪f, g⟫_𝕜 = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 / 2 ∧
      ⟪f - (r : 𝕜) • (f + g), g - (r : 𝕜) • (f + g)⟫_𝕜 = 0 ∧
      min_{‖ω : 𝕜‖ = 1}
        ‖(f - (r : 𝕜) • (f + g)) - ω • (g - (r : 𝕜) • (f + g))‖ = ‖f - g‖ := by
  by_cases hs : f + g = 0
  · have hd : f = g := sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by simpa only [hs, norm_zero] using hfg) (norm_nonneg _)))
    have hm : ((1 / 2 : ℝ) : 𝕜) • (g + g) = g := by module
    refine ⟨1 / 2, by norm_num, le_rfl, ?_⟩
    simp only [hd, hm, sub_self, inner_zero_left, phaseDistance_self, norm_zero, and_self]
  · have hspos : 0 < ‖f + g‖ := norm_pos_iff.mpr hs
    let t := ‖f - g‖ / ‖f + g‖
    have ht_nonneg : 0 ≤ t := div_nonneg (norm_nonneg _) hspos.le
    have ht_le_one : t ≤ 1 := (div_le_one hspos).mpr hfg
    let r := (1 - t) / 2
    refine ⟨r, by dsimp [r]; linarith, by dsimp [r]; linarith, ?_⟩
    have hsub : (f - (r : 𝕜) • (f + g)) - (g - (r : 𝕜) • (f + g)) = f - g := by
      abel
    have hadd : (f - (r : 𝕜) • (f + g)) + (g - (r : 𝕜) • (f + g)) = (t : 𝕜) • (f + g) := by
      dsimp [r]
      module
    have hn : ‖(f - (r : 𝕜) • (f + g)) + (g - (r : 𝕜) • (f + g))‖ =
        ‖(f - (r : 𝕜) • (f + g)) - (g - (r : 𝕜) • (f + g))‖ := by
      simpa only [hadd, hsub, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht_nonneg] using
        div_mul_cancel₀ ‖f - g‖ hspos.ne'
    have him_symm : RCLike.im ⟪g, f⟫_𝕜 = 0 := by
      rw [inner_im_symm, him, neg_zero]
    have him_mix : RCLike.im
        ⟪f - (r : 𝕜) • (f + g), g - (r : 𝕜) • (f + g)⟫_𝕜 = 0 := by
      simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_right, RCLike.mul_im, him, him_symm]
    have huv : ⟪f - (r : 𝕜) • (f + g), g - (r : 𝕜) • (f + g)⟫_𝕜 = 0 := by
      apply RCLike.ext
      · simp only [map_zero]
        nlinarith [norm_add_sq (𝕜 := 𝕜) (f - (r : 𝕜) • (f + g))
            (g - (r : 𝕜) • (f + g)),
          norm_sub_sq (𝕜 := 𝕜) (f - (r : 𝕜) • (f + g)) (g - (r : 𝕜) • (f + g)),
          congrArg (fun x : ℝ ↦ x ^ 2) hn]
      · simpa only [map_zero] using him_mix
    refine ⟨huv, ?_⟩
    rw [phaseDistance_eq_sqrt_of_inner_eq_zero huv,
      ← norm_sub_smul_eq_sqrt_of_inner_eq_zero huv (ω := 1) norm_one, one_smul, hsub]

/-- Given any pair `f, g` in a real or complex inner product space, there exist a scalar
`ω` with `‖ω‖ = 1` and a parameter `0 ≤ r ≤ 1 / 2` such that the vectors
`f - r • (f + ω • g)` and `ω • g - r • (f + ω • g)` in their span are orthogonal and have the
same phase distance as the original pair. -/
private lemma exists_orthogonal_mixing (f g : H) :
    ∃ ω : 𝕜, ‖ω‖ = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 / 2 ∧
      ⟪f - (r : 𝕜) • (f + ω • g), ω • g - (r : 𝕜) • (f + ω • g)⟫_𝕜 = 0 ∧
      min_{‖α : 𝕜‖ = 1}
        ‖(f - (r : 𝕜) • (f + ω • g)) - α • (ω • g - (r : 𝕜) • (f + ω • g))‖ =
        min_{‖α : 𝕜‖ = 1} ‖f - α • g‖ := by
  obtain ⟨ω, hω, hinner⟩ := RCLike.exists_norm_eq_mul_self ⟪f, g⟫_𝕜
  have halign : ⟪f, ω • g⟫_𝕜 = (‖⟪f, g⟫_𝕜‖ : 𝕜) := by
    rw [inner_smul_right, ← hinner]
  have hfg : ‖f - ω • g‖ ≤ ‖f + ω • g‖ := by
    rw [← phaseDistance_eq_norm_sub_of_aligned_phase f g ω hω halign]
    simpa only [neg_smul, sub_neg_eq_add] using
      phaseDistance_le_norm_sub_smul f g (α := -ω) (by simpa only [norm_neg] using hω)
  obtain ⟨r, hr_nonneg, hr_le_half, huv, hd⟩ :=
    exists_orthogonal_mixing_of_inner_im_eq_zero (𝕜 := 𝕜) f (ω • g) hfg
      (by simp only [halign, RCLike.ofReal_im])
  exact ⟨ω, hω, r, hr_nonneg, hr_le_half, huv,
    hd.trans (phaseDistance_eq_norm_sub_of_aligned_phase f g ω hω halign).symm⟩

variable {R : Type*} [AddCommGroup R] [Norm R]
variable (F : Submodule 𝕜 H) (M : H → R)
variable (hM_phase : ∀ (ω : 𝕜), ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - (r : 𝕜) • (f + g)) - M (g - (r : 𝕜) • (f + g))‖ ≤ ‖M f - M g‖)

include hM_phase hM_mix in
/-- For phase-invariant measurements whose discrepancy does not increase under simultaneous mixing,
every pair admits orthogonal replacements in its span with the same phase distance and
no greater measurement discrepancy. -/
theorem exists_orthogonal_pair
    {f g : H} (hf : f ∈ F) (hg : g ∈ F) :
    ∃ u ∈ Submodule.span 𝕜 ({f, g} : Set H),
      ∃ v ∈ Submodule.span 𝕜 ({f, g} : Set H),
        ⟪u, v⟫_𝕜 = 0 ∧
        min_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ = min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ∧
        ‖M u - M v‖ ≤ ‖M f - M g‖ := by
  obtain ⟨ω, hω, r, hr_nonneg, hr_le_half, huv, hd⟩ := exists_orthogonal_mixing (𝕜 := 𝕜) f g
  have hf' : f ∈ Submodule.span 𝕜 ({f, g} : Set H) :=
    Submodule.subset_span (by simp)
  have hg' : ω • g ∈ Submodule.span 𝕜 ({f, g} : Set H) :=
    Submodule.smul_mem _ ω (Submodule.subset_span (by simp))
  refine ⟨f - (r : 𝕜) • (f + ω • g),
    Submodule.sub_mem _ hf' (Submodule.smul_mem _ (r : 𝕜) (Submodule.add_mem _ hf' hg')),
    ω • g - (r : 𝕜) • (f + ω • g),
    Submodule.sub_mem _ hg' (Submodule.smul_mem _ (r : 𝕜) (Submodule.add_mem _ hf' hg')),
    huv, hd, ?_⟩
  simpa only [hM_phase ω hω g hg] using
    hM_mix f hf (ω • g) (F.smul_mem ω hg) r hr_nonneg hr_le_half

include hM_phase hM_mix in
/-- **Orthogonal reduction:** for phase-invariant measurements whose discrepancy does not
increase under simultaneous mixing, Lipschitz-SPR on a subspace of a real or complex inner
product space can be tested on orthogonal pairs. -/
theorem hasLipschitzSPROn_iff_orthogonal
    (C : ℝ) :
    HasLipschitzSPROn 𝕜 M C (F : Set H) ↔
      0 < C ∧ ∀ f ∈ F, ∀ g ∈ F, ⟪f, g⟫_𝕜 = 0 →
        min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖M f - M g‖ := by
  constructor
  · exact fun h ↦ ⟨h.1, fun f hf g hg _ ↦ h.2 f hf g hg⟩
  · rintro ⟨hC, horth⟩
    refine ⟨hC, fun f hf g hg ↦ ?_⟩
    obtain ⟨u, hu, v, hv, huv, hd, hM⟩ :=
      exists_orthogonal_pair F M hM_phase hM_mix hf hg
    have hspan : Submodule.span 𝕜 ({f, g} : Set H) ≤ F :=
      Submodule.span_le.mpr (by simpa only [Set.pair_subset_iff] using And.intro hf hg)
    calc
      min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ =
          min_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ := hd.symm
      _ ≤ C * ‖M u - M v‖ := horth u (hspan hu) v (hspan hv) huv
      _ ≤ C * ‖M f - M g‖ := mul_le_mul_of_nonneg_left hM hC.le

end InnerProduct

section QuasiNormed

/-!
## Quasi-normed spaces

### Pair replacements via Hilbert renormings
-/

variable {𝕜 E H R : Type*} [RCLike 𝕜]
variable [AddCommGroup E] [Norm E] [IsQuasiNorm E] [QuasiNormedSpace 𝕜 E]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [AddCommGroup R] [Norm R]

/-- If `e` satisfies `‖x‖ ≤ ‖e x‖` and `e u`, `e v` are orthogonal, the phase distance
between the `e u` and `e v` is at least `√(‖u‖ ^ 2 + ‖v‖ ^ 2)`. -/
private lemma sqrt_norm_sq_add_le_phaseDistance_of_orthogonal
    (S : Submodule 𝕜 E) (e : S ≃ₗ[𝕜] H)
    (he : ∀ x : S, ‖(x : E)‖ ≤ ‖e x‖)
    (u v : S) (huv : ⟪e u, e v⟫_𝕜 = 0) :
    Real.sqrt (‖(u : E)‖ ^ 2 + ‖(v : E)‖ ^ 2) ≤
      min_{‖ω : 𝕜‖ = 1} ‖e u - ω • e v‖ :=
  (Real.sqrt_le_sqrt (add_le_add
    ((sq_le_sq₀ (IsQuasiSeminorm.norm_nonneg _) (norm_nonneg _)).mpr (he u))
    ((sq_le_sq₀ (IsQuasiSeminorm.norm_nonneg _) (norm_nonneg _)).mpr (he v)))).trans_eq
      (phaseDistance_eq_sqrt_of_inner_eq_zero huv).symm

variable (F : Submodule 𝕜 E) (M : E → R)
variable (hM_phase : ∀ (ω : 𝕜), ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - (r : 𝕜) • (f + g)) - M (g - (r : 𝕜) • (f + g))‖ ≤ ‖M f - M g‖)

include hM_phase hM_mix in
/-- For phase-invariant measurements whose discrepancy does not increase under simultaneous mixing,
every pair in a subspace `S` admits replacements within `S` with orthogonal images under `e`,
that preserve the phase distance between the images and do not increase the
measurement discrepancy. -/
private lemma exists_orthogonal_images
    (S : Submodule 𝕜 E) (hSF : S ≤ F) (e : S ≃ₗ[𝕜] H) (f g : S) :
    ∃ u v : S, ⟪e u, e v⟫_𝕜 = 0 ∧
      min_{‖ω : 𝕜‖ = 1} ‖e u - ω • e v‖ =
        min_{‖ω : 𝕜‖ = 1} ‖e f - ω • e g‖ ∧
      ‖M (u : E) - M (v : E)‖ ≤ ‖M (f : E) - M (g : E)‖ := by
  obtain ⟨ω, hω, r, hr_nonneg, hr_le_half, huv, hd⟩ :=
    exists_orthogonal_mixing (𝕜 := 𝕜) (e f) (e g)
  refine ⟨f - (r : 𝕜) • (f + ω • g), ω • g - (r : 𝕜) • (f + ω • g), ?_, ?_, ?_⟩
  · simpa only [map_sub, map_smul, map_add] using huv
  · simpa only [map_sub, map_smul, map_add] using hd
  · simpa only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add,
      hM_phase ω hω (g : E) (hSF g.property)] using
      hM_mix (f : E) (hSF f.property) (ω • (g : E))
        (F.smul_mem ω (hSF g.property)) r hr_nonneg hr_le_half

include hM_phase hM_mix in
open scoped QuasiNormedSubmodule in
/-- If a linear equivalence `e` maps the span of `f` and `g` onto an inner product space with
`‖x‖ ≤ ‖e x‖ ≤ D * ‖x‖`, then `f` and `g` can be replaced within their span by `u`, `v` with
orthogonal images under `e`, phase distance controlled by `D`, separation
`(1 / D) * √(‖u‖ ^ 2 + ‖v‖ ^ 2)` and no greater measurement discrepancy. -/
theorem exists_orthogonal_pair_of_linearEquiv
    {f g : E} (hf : f ∈ F) (hg : g ∈ F)
    (e : (Submodule.span 𝕜 ({f, g} : Set E)) ≃ₗ[𝕜] H)
    (D : ℝ) (hD : 1 ≤ D)
    (he : ∀ x : Submodule.span 𝕜 ({f, g} : Set E),
      ‖(x : E)‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ D * ‖(x : E)‖) :
    ∃ u v : Submodule.span 𝕜 ({f, g} : Set E),
      ⟪e u, e v⟫_𝕜 = 0 ∧
      inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
        D * inf_{‖ω : 𝕜‖ = 1} ‖(u : E) - ω • (v : E)‖ ∧
      (1 / D) * Real.sqrt (‖(u : E)‖ ^ 2 + ‖(v : E)‖ ^ 2) ≤
        inf_{‖ω : 𝕜‖ = 1} ‖(u : E) - ω • (v : E)‖ ∧
      ‖M (u : E) - M (v : E)‖ ≤ ‖M f - M g‖ := by
  let S := Submodule.span 𝕜 ({f, g} : Set E)
  let fS : S := ⟨f, Submodule.subset_span (by simp)⟩
  let gS : S := ⟨g, Submodule.subset_span (by simp)⟩
  have hSF : S ≤ F := Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hf, hg⟩)
  obtain ⟨u, v, huv, hd, hM⟩ :=
    exists_orthogonal_images F M hM_phase hM_mix S hSF e fS gS
  have hstart := (one_mul _).symm.trans_le
    (mul_phaseDistance_le_phaseDistance_map (T := e.toLinearMap) zero_lt_one
      (fun x ↦ (one_mul _).trans_le (he x).1) fS gS)
  have hend := phaseDistance_map_le_mul (T := e.toLinearMap)
    (zero_lt_one.trans_le hD) (fun x ↦ (he x).2) u v
  refine ⟨u, v, huv, hstart.trans (hd.symm.le.trans hend), ?_, hM⟩
  rw [one_div, inv_mul_le_iff₀ (zero_lt_one.trans_le hD)]
  exact (sqrt_norm_sq_add_le_phaseDistance_of_orthogonal S e
    (fun x ↦ (he x).1) u v huv).trans hend

private lemma exists_norm_preserving_linearEquiv_of_not_linearIndependent
    {f g : E} (hg : g ≠ 0) (hfg : ¬ LinearIndependent 𝕜 ![f, g]) :
    ∃ e : Submodule.span 𝕜 ({f, g} : Set E) ≃ₗ[𝕜] 𝕜,
      ∀ x, ‖e x‖ = ‖(x : E)‖ := by
  obtain ⟨c, hc⟩ : ∃ c : 𝕜, c • g = f := by
    simpa [linearIndependent_fin2, hg] using hfg
  have hspan : Submodule.span 𝕜 ({f, g} : Set E) = 𝕜 ∙ g :=
    Submodule.span_insert_eq_span (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
  let e := (LinearEquiv.ofEq _ _ hspan).trans
    (LinearEquiv.toSpanNonzeroSingleton 𝕜 E g hg).symm
  refine ⟨e.trans (LinearEquiv.smulOfNeZero 𝕜 𝕜 (‖g‖ : 𝕜)
    (RCLike.ofReal_ne_zero.mpr (IsQuasiNorm.norm_ne_zero hg))), fun x ↦ ?_⟩
  have hx : e x • g = (x : E) :=
    LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul 𝕜 E g hg
      (LinearEquiv.ofEq _ _ hspan x)
  simpa [norm_smul, abs_of_nonneg (IsQuasiSeminorm.norm_nonneg g), mul_comm] using
    congrArg norm hx

include hM_phase hM_mix in
/-- For phase-invariant measurements whose discrepancy does not increase under simultaneous mixing,
every dependent pair in a real or complex quasi-normed space admits separated replacements
in its span with distortion at most `D ≥ 1` and no greater measurement discrepancy. -/
theorem exists_separated_pair_of_not_linearIndependent
    {D : ℝ} (hD : 1 ≤ D) {f g : E} (hf : f ∈ F) (hg : g ∈ F)
    (hfg : ¬ LinearIndependent 𝕜 ![f, g]) :
    ∃ u ∈ Submodule.span 𝕜 ({f, g} : Set E),
      ∃ v ∈ Submodule.span 𝕜 ({f, g} : Set E),
        inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ D * inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ ∧
        (1 / D) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ ∧
          ‖M u - M v‖ ≤ ‖M f - M g‖ := by
  by_cases hg0 : g ≠ 0
  · obtain ⟨e, he⟩ := exists_norm_preserving_linearEquiv_of_not_linearIndependent hg0 hfg
    obtain ⟨u, v, _, hd, hsep, hM⟩ :=
      exists_orthogonal_pair_of_linearEquiv F M hM_phase hM_mix hf hg e D hD
        (fun x ↦ ⟨(he x).ge, (he x).le.trans
          (le_mul_of_one_le_left (IsQuasiSeminorm.norm_nonneg _) hD)⟩)
    exact ⟨(u : E), u.property, (v : E), v.property, hd, hsep, hM⟩
  · rcases not_ne_iff.mp hg0 with rfl
    refine ⟨f, Submodule.subset_span (by simp), 0, Submodule.zero_mem _, ?_, ?_, le_rfl⟩
    all_goals
      simpa only [phaseDistance_zero_right, IsQuasiSeminorm.norm_zero, zero_pow two_ne_zero,
        add_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (IsQuasiSeminorm.norm_nonneg f),
        one_div, inv_mul_le_iff₀ (zero_lt_one.trans_le hD)] using
        le_mul_of_one_le_left (IsQuasiSeminorm.norm_nonneg f) hD

end QuasiNormed

section QuasiNormedReal

/-!
### Recovery from almost-orthogonal pairs: real case
-/

variable {E R : Type*}
variable [AddCommGroup E] [Norm E] [IsQuasiNorm E] [QuasiNormedSpace ℝ E]
variable {K : ℝ} (hK : IsQuasiTriangleConstant E K)
variable [AddCommGroup R] [Norm R]
variable (F : Submodule ℝ E) (M : E → R)
variable (hM_phase : ∀ ω : ℝ, ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - r • (f + g)) - M (g - r • (f + g))‖ ≤ ‖M f - M g‖)

/-- If `f, g ∈ E` satisfy that `‖f-g‖ ≤ ‖f+g‖`, then there exists
`r ∈ [0, 1/2]` such that `‖(f - r • (f + g)) + (g - r • (f + g))‖ = ‖f - g‖`. -/
private lemma exists_balanced_mixing_real (f g : E) (hfg : ‖f - g‖ ≤ ‖f + g‖) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 / 2 ∧
      ‖(f - r • (f + g)) + (g - r • (f + g))‖ = ‖f - g‖ := by
  by_cases hs : ‖f + g‖ = 0
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    simpa only [zero_smul, sub_zero, hs] using
      (le_antisymm (hfg.trans_eq hs) (IsQuasiSeminorm.norm_nonneg (f - g))).symm
  · have hspos : 0 < ‖f + g‖ :=
      lt_of_le_of_ne (IsQuasiSeminorm.norm_nonneg _) (Ne.symm hs)
    let t := ‖f - g‖ / ‖f + g‖
    have ht : 0 ≤ t := div_nonneg (IsQuasiSeminorm.norm_nonneg _) hspos.le
    have ht' : t ≤ 1 := (div_le_one hspos).mpr hfg
    refine ⟨(1 - t) / 2, by linarith, by linarith, ?_⟩
    rw [show (f - ((1 - t) / 2) • (f + g)) + (g - ((1 - t) / 2) • (f + g)) =
      t • (f + g) by module, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hs

include hK in
/-- If `f, g ∈ E` satisfy `‖f - g‖ = ‖f + g‖`, then their real phase distance is at least
`(1 / (√2 * K)) * √(‖f‖ ^ 2 + ‖g‖ ^ 2)`, where `K` is a quasi-triangle constant for `E`. -/
private lemma almost_orthogonal_of_balanced_real (u v : E) (hbal : ‖u + v‖ = ‖u - v‖) :
    (1 / (Real.sqrt 2 * K)) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
      inf_{‖ω : ℝ‖ = 1} ‖u - ω • v‖ := by
  rw [one_div, inv_mul_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hK.pos)]
  have hu : 2 * ‖u‖ ≤ K * (‖u - v‖ + ‖u - v‖) := by
    simpa [show (u + v) + (u - v) = (2 : ℝ) • u by module, norm_smul, hbal] using
      hK.norm_add_le (u + v) (u - v)
  have hv : 2 * ‖v‖ ≤ K * (‖u - v‖ + ‖u - v‖) := by
    simpa [show (u + v) - (u - v) = (2 : ℝ) • v by module, norm_smul, hbal] using
      hK.norm_sub_le (u + v) (u - v)
  rw [phaseDistance_real_eq_min, hbal, min_self, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hK.nonneg)
    (IsQuasiSeminorm.norm_nonneg _), ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [mul_self_le_mul_self (IsQuasiSeminorm.norm_nonneg u)
      (show ‖u‖ ≤ K * ‖u - v‖ by linarith),
    mul_self_le_mul_self (IsQuasiSeminorm.norm_nonneg v)
      (show ‖v‖ ≤ K * ‖u - v‖ by linarith)]

include hK hM_phase hM_mix in
/-- If `√2 * K ≤ D`, every pair `f, g ∈ F` admits replacements `u, v ∈ F` with the same
real phase distance and no greater measurement discrepancy, such that their phase distance
is at least `(1 / D) * √(‖u‖ ^ 2 + ‖v‖ ^ 2)`. -/
private lemma exists_almost_orthogonal_pair_real
    {D : ℝ} (hD : Real.sqrt 2 * K ≤ D)
    {f g : E} (hf : f ∈ F) (hg : g ∈ F) :
    ∃ u ∈ F, ∃ v ∈ F,
      inf_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ = inf_{‖ω : ℝ‖ = 1} ‖u - ω • v‖ ∧
      (1 / D) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
        inf_{‖ω : ℝ‖ = 1} ‖u - ω • v‖ ∧
      ‖M u - M v‖ ≤ ‖M f - M g‖ := by
  obtain ⟨ω, hω, hd⟩ := exists_phaseDistance_eq_norm_sub_smul (𝕜 := ℝ) f g
  have hfg : ‖f - ω • g‖ ≤ ‖f + ω • g‖ := by
    simpa only [hd, neg_smul, sub_neg_eq_add] using
      phaseDistance_le_norm_sub_smul f g (α := -ω) (by simpa only [norm_neg] using hω)
  obtain ⟨r, hr, hr', hsum⟩ := exists_balanced_mixing_real f (ω • g) hfg
  let u := f - r • (f + ω • g)
  let v := ω • g - r • (f + ω • g)
  have hsub : u - v = f - ω • g := by dsimp [u, v]; abel
  have hbal : ‖u + v‖ = ‖u - v‖ := hsum.trans (congrArg norm hsub).symm
  have hd' : inf_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ =
      inf_{‖ω : ℝ‖ = 1} ‖u - ω • v‖ := by
    rw [phaseDistance_real_eq_min u v, hbal, min_self, hsub, hd]
  refine ⟨u, F.sub_mem hf (F.smul_mem r (F.add_mem hf (F.smul_mem ω hg))),
    v, F.sub_mem (F.smul_mem ω hg) (F.smul_mem r (F.add_mem hf (F.smul_mem ω hg))),
    hd', (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hK.pos) hD)
      (Real.sqrt_nonneg _)).trans (almost_orthogonal_of_balanced_real (hK := hK) u v hbal), ?_⟩
  simpa only [hM_phase ω hω g hg] using
    hM_mix f hf (ω • g) (F.smul_mem ω hg) r hr hr'

include hK hM_phase hM_mix in
/-- A Lipschitz-SPR estimate on almost-orthogonal pairs in a real subspace extends with the
same recovery constant when `D` is at least `√2` times a quasi-triangle constant. -/
theorem hasLipschitzSPROn_of_almost_orthogonal_real
    {D C : ℝ} (hD : Real.sqrt 2 * K ≤ D) (hC : 0 < C)
    (horth : ∀ u ∈ F, ∀ v ∈ F,
      (1 / D) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
        inf_{‖ω : ℝ‖ = 1} ‖u - ω • v‖ →
      inf_{‖ω : ℝ‖ = 1} ‖u - ω • v‖ ≤ C * ‖M u - M v‖) :
    HasLipschitzSPROn ℝ M C (F : Set E) := by
  refine ⟨hC, fun f hf g hg ↦ ?_⟩
  obtain ⟨u, hu, v, hv, hd, hsep, hM⟩ :=
    exists_almost_orthogonal_pair_real F M (hK := hK) hM_phase hM_mix hD hf hg
  exact hd.trans_le ((horth u hu v hv hsep).trans
    (mul_le_mul_of_nonneg_left hM hC.le))

end QuasiNormedReal

section QuasiNormedComplex

/-!
### Recovery from almost-orthogonal pairs: complex case
-/

variable {E R : Type*}
variable [AddCommGroup E] [Norm E] [IsQuasiNorm E] [QuasiNormedSpace ℂ E]
variable [AddCommGroup R] [Norm R]
variable (F : Submodule ℂ E) (M : E → R)
variable (hM_phase : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - (r : ℂ) • (f + g)) - M (g - (r : ℂ) • (f + g))‖ ≤ ‖M f - M g‖)

include hM_phase hM_mix in
/-- Under phase invariance and simultaneous mixing that does not increase measurement discrepancy,
uniform Euclidean comparison with distortion `D` gives separated replacements in `F`
with phase distance controlled by `D` and no greater measurement discrepancy. -/
lemma exists_almost_orthogonal_pair_complex
    {D : ℝ} (hD : 1 ≤ D)
    (hCompare : ∀ f ∈ F, ∀ g ∈ F, LinearIndependent ℂ ![f, g] →
      ∃ e : Submodule.span ℂ ({f, g} : Set E) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2),
        ∀ x : Submodule.span ℂ ({f, g} : Set E),
          ‖(x : E)‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ D * ‖(x : E)‖)
    {f g : E} (hf : f ∈ F) (hg : g ∈ F) :
    ∃ u ∈ F, ∃ v ∈ F,
      inf_{‖ω : ℂ‖ = 1} ‖f - ω • g‖ ≤
        D * inf_{‖ω : ℂ‖ = 1} ‖u - ω • v‖ ∧
      (1 / D) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
        inf_{‖ω : ℂ‖ = 1} ‖u - ω • v‖ ∧
      ‖M u - M v‖ ≤ ‖M f - M g‖ := by
  have hspan : Submodule.span ℂ ({f, g} : Set E) ≤ F :=
    Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hf, hg⟩)
  by_cases hfg : LinearIndependent ℂ ![f, g]
  · obtain ⟨e, he⟩ := hCompare f hf g hg hfg
    obtain ⟨u, v, _, hd, hsep, hM⟩ :=
      exists_orthogonal_pair_of_linearEquiv F M hM_phase hM_mix hf hg e D hD he
    exact ⟨(u : E), hspan u.property, (v : E), hspan v.property, hd, hsep, hM⟩
  · obtain ⟨u, hu, v, hv, hd, hsep, hM⟩ :=
      exists_separated_pair_of_not_linearIndependent F M hM_phase hM_mix hD hf hg hfg
    exact ⟨u, hspan hu, v, hspan hv, hd, hsep, hM⟩

include hM_phase hM_mix in
/-- For phase-invariant measurements whose discrepancy does not increase under simultaneous mixing,
uniform Euclidean comparison with distortion `D` extends Lipschitz-SPR from separated pairs
to the whole complex subspace, multiplying the recovery constant by `D`. -/
theorem hasLipschitzSPROn_of_almost_orthogonal_complex
    {D C : ℝ} (hD : 1 ≤ D) (hC : 0 < C)
    (hCompare : ∀ f ∈ F, ∀ g ∈ F, LinearIndependent ℂ ![f, g] →
      ∃ e : Submodule.span ℂ ({f, g} : Set E) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2),
        ∀ x : Submodule.span ℂ ({f, g} : Set E),
          ‖(x : E)‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ D * ‖(x : E)‖)
    (horth : ∀ u ∈ F, ∀ v ∈ F,
      (1 / D) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
        inf_{‖ω : ℂ‖ = 1} ‖u - ω • v‖ →
      inf_{‖ω : ℂ‖ = 1} ‖u - ω • v‖ ≤ C * ‖M u - M v‖) :
    HasLipschitzSPROn ℂ M (D * C) (F : Set E) := by
  refine ⟨mul_pos (zero_lt_one.trans_le hD) hC, fun f hf g hg ↦ ?_⟩
  obtain ⟨u, hu, v, hv, hd, hsep, hM⟩ :=
    exists_almost_orthogonal_pair_complex F M hM_phase hM_mix hD hCompare hf hg
  rw [mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_left
    ((horth u hu v hv hsep).trans (mul_le_mul_of_nonneg_left hM hC.le))
    (zero_le_one.trans hD))

end QuasiNormedComplex

section Normed

/-!
## Normed spaces

Here we use `exists_euclidean_equiv_span_pair_of_linearIndependent` to equip the span of an
independent pair with a Euclidean norm satisfying `‖x‖ ≤ ‖e x‖ ≤ √2 * ‖x‖`.

### Pair replacements
-/

variable {𝕜 E R : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [AddCommGroup R] [Norm R]
variable (F : Submodule 𝕜 E) (M : E → R)
variable (hM_phase : ∀ (ω : 𝕜), ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - (r : 𝕜) • (f + g)) - M (g - (r : 𝕜) • (f + g))‖ ≤ ‖M f - M g‖)

include hM_phase hM_mix in
/-- Every independent pair in a normed space admits separated replacements in its span
with distortion at most `√2` and no greater measurement discrepancy. -/
private lemma exists_separated_pair_of_linearIndependent
    {f g : E} (hf : f ∈ F) (hg : g ∈ F)
    (hfg : LinearIndependent 𝕜 ![f, g]) :
    ∃ u ∈ Submodule.span 𝕜 ({f, g} : Set E),
      ∃ v ∈ Submodule.span 𝕜 ({f, g} : Set E),
        inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
          Real.sqrt 2 * inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ ∧
        (1 / Real.sqrt 2) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
          inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ ∧
        ‖M u - M v‖ ≤ ‖M f - M g‖ := by
  obtain ⟨e, hbounds⟩ := exists_euclidean_equiv_span_pair_of_linearIndependent hfg
  obtain ⟨u, v, _, hdist, hsize, hM⟩ :=
    exists_orthogonal_pair_of_linearEquiv F M hM_phase hM_mix hf hg e
      (Real.sqrt 2) (by norm_num) hbounds
  exact ⟨(u : E), u.property, (v : E), v.property, hdist, hsize, hM⟩

include hM_phase hM_mix in
/-- Every pair in a normed space admits separated replacements in its span
with distortion at most `√2` and no greater measurement discrepancy. -/
theorem exists_separated_pair
    {f g : E} (hf : f ∈ F) (hg : g ∈ F) :
    ∃ u ∈ Submodule.span 𝕜 ({f, g} : Set E),
      ∃ v ∈ Submodule.span 𝕜 ({f, g} : Set E),
        inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
          Real.sqrt 2 * inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ ∧
        (1 / Real.sqrt 2) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
          inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ ∧
        ‖M u - M v‖ ≤ ‖M f - M g‖ := by
  by_cases hfg : LinearIndependent 𝕜 ![f, g]
  · exact exists_separated_pair_of_linearIndependent F M hM_phase hM_mix hf hg hfg
  · exact exists_separated_pair_of_not_linearIndependent F M hM_phase hM_mix
      (by norm_num) hf hg hfg

end Normed

section NormedReal

/-!
### Recovery from almost-orthogonal pairs: real case
-/

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup R] [Norm R]
variable (F : Submodule ℝ E) (M : E → R)
variable (hM_phase : ∀ ω : ℝ, ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - r • (f + g)) - M (g - r • (f + g))‖ ≤ ‖M f - M g‖)

include hM_phase hM_mix in
/-- A Lipschitz-SPR estimate on pairs separated by `(1 / √2) * √(‖u‖ ^ 2 + ‖v‖ ^ 2)`
extends to the whole real normed subspace with the same recovery constant. -/
theorem hasLipschitzSPROn_of_almost_orthogonal_normed_real
    {C : ℝ} (hC : 0 < C)
    (horth : ∀ u ∈ F, ∀ v ∈ F,
      (1 / Real.sqrt 2) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
        inf_{‖ω : ℝ‖ = 1} ‖u - ω • v‖ →
      inf_{‖ω : ℝ‖ = 1} ‖u - ω • v‖ ≤ C * ‖M u - M v‖) :
    HasLipschitzSPROn ℝ M C (F : Set E) :=
  hasLipschitzSPROn_of_almost_orthogonal_real F M
    (hK := ⟨le_rfl, fun f g ↦ by simpa only [one_mul] using norm_add_le f g⟩)
    hM_phase hM_mix (mul_one (Real.sqrt 2)).le hC horth

end NormedReal

section NormedComplex

/-!
### Recovery from almost-orthogonal pairs: complex case
-/

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [AddCommGroup R] [Norm R]
variable (F : Submodule ℂ E) (M : E → R)
variable (hM_phase : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - (r : ℂ) • (f + g)) - M (g - (r : ℂ) • (f + g))‖ ≤ ‖M f - M g‖)

include hM_phase hM_mix in
/-- For phase-invariant measurements whose discrepancy does not increase under simultaneous mixing,
a Lipschitz-SPR estimate on pairs separated by `(1 / √2) * √(‖u‖ ^ 2 + ‖v‖ ^ 2)` extends
to the whole complex normed subspace with the recovery constant multiplied by `√2`. -/
theorem hasLipschitzSPROn_of_almost_orthogonal_normed_complex
    {C : ℝ} (hC : 0 < C)
    (horth : ∀ u ∈ F, ∀ v ∈ F,
      (1 / Real.sqrt 2) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
        inf_{‖ω : ℂ‖ = 1} ‖u - ω • v‖ →
      inf_{‖ω : ℂ‖ = 1} ‖u - ω • v‖ ≤ C * ‖M u - M v‖) :
    HasLipschitzSPROn ℂ M (Real.sqrt 2 * C) (F : Set E) := by
  apply hasLipschitzSPROn_of_almost_orthogonal_complex F M hM_phase hM_mix
    (by norm_num : (1 : ℝ) ≤ Real.sqrt 2) hC ?_ horth
  intro f _ g _ hfg
  exact exists_euclidean_equiv_span_pair_of_linearIndependent hfg

end NormedComplex

end PhaseRetrieval
