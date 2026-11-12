/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.InnerProductMeasurements.Stability.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Stability of phase retrieval in infinite dimensions

In an infinite-dimensional Hilbert space, a family with an upper frame bound whose vectors are
bounded below in norm does not have Lipschitz-stable magnitude measurements. Hölder stability
still holds on vectors that are approximated sufficiently fast by finite-dimensional subspaces.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]

private lemma exists_unit_mem_orthogonal_span_of_finite
    (hH : ¬ FiniteDimensional 𝕜 H) {s : Set H} (hs : s.Finite) :
    ∃ ψ : H, ‖ψ‖ = 1 ∧ ψ ∈ (Submodule.span 𝕜 s)ᗮ := by
  let W : Submodule 𝕜 H := Submodule.span 𝕜 s
  let : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 hs
  have hW : W ≠ ⊤ := by
    intro hWtop
    apply hH
    exact FiniteDimensional.of_surjective W.subtype fun x ↦
      ⟨⟨x, by rw [hWtop]; simp⟩, rfl⟩
  have hWorth : Wᗮ ≠ ⊥ := fun h ↦ hW (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨x, hxW, hx⟩ := (Submodule.ne_bot_iff Wᗮ).mp hWorth
  exact ⟨(‖x‖⁻¹ : 𝕜) • x, norm_smul_inv_norm hx, Wᗮ.smul_mem _ hxW⟩

private lemma sq_norm_add_sub_norm_sub_le (z w : 𝕜) :
    (‖z + w‖ - ‖z - w‖) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
  have h := abs_norm_sub_norm_le (z + w) (-(z - w))
  rw [norm_neg] at h
  have heq : z + w - -(z - w) = 2 * z := by ring
  rw [heq, norm_mul] at h
  have h' : |‖z + w‖ - ‖z - w‖| ≤ 2 * ‖z‖ := by simpa using h
  calc
    (‖z + w‖ - ‖z - w‖) ^ 2 = |‖z + w‖ - ‖z - w‖| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * ‖z‖) ^ 2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h'
    _ = 4 * ‖z‖ ^ 2 := by ring

private lemma norm_one_sub_sq_add_norm_one_add_sq (α : 𝕜) (hα : ‖α‖ = 1) :
    ‖1 - α‖ ^ 2 + ‖1 + α‖ ^ 2 = 4 := by
  have hαsq : ‖α‖ ^ 2 = 1 := by rw [hα]; norm_num
  rw [RCLike.norm_sq_eq_def] at hαsq
  rw [RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def]
  simp
  nlinarith

private lemma tsum_outside_icc_eq (a : ℕ → ℝ) (ha : Summable a) {N m : ℕ} (hNm : N < m) :
    (∑' n : {n : ℕ // n ∉ Finset.Icc (N + 1) m}, a n) =
      ∑ n ∈ Finset.range (N + 1), a n + ∑' n : {n : ℕ // m < n}, a n := by
  change (∑' n : ((↑(Finset.Icc (N + 1) m) : Set ℕ)ᶜ : Set ℕ), a n) = _
  let D : Set ℕ := (↑(Finset.Icc (N + 1) m) : Set ℕ)ᶜ
  let P : Set ℕ := ↑(Finset.range (N + 1))
  let T : Set ℕ := {n | m < n}
  calc
    _ = ∑' n : ℕ, D.indicator a n := tsum_subtype D a
    _ = ∑' n : ℕ, (P.indicator a n + T.indicator a n) := by
      congr 1
      funext n
      by_cases hn₁ : n < N + 1 <;> by_cases hn₂ : m < n <;>
        simp [D, P, T, Set.indicator, hn₁, hn₂] <;> omega
    _ = (∑' n : ℕ, P.indicator a n) + ∑' n : ℕ, T.indicator a n :=
      (ha.indicator P).tsum_add (ha.indicator T)
    _ = _ := by
      rw [← tsum_subtype P a, ← tsum_subtype T a]
      congr 1
      · simpa [P] using Finset.tsum_subtype (Finset.range (N + 1)) a

/-- For any tolerance and initial index, some frame vector in some finite
interval starting at that initial index has arbitrarily small total squared
correlation with the frame vectors indexed outside that finite interval. -/
lemma exists_frame_vector_with_small_correlation_outside_interval
    (Φ : ℕ → H) (hΦ : has_upper_frame_bound (𝕜 := 𝕜) Φ)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ k > N, ∃ m > k,
      (∑' n : {n : ℕ // n ∉ Finset.Icc (N + 1) m}, ‖⟪Φ k, Φ n⟫_𝕜‖ ^ 2) < ε := by
  classical
  obtain ⟨B, hB, h_summable, h_ltB⟩ := hΦ
  let V : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range fun i : Fin (N + 1) ↦ Φ i)
  let : FiniteDimensional 𝕜 V :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range fun i : Fin (N + 1) ↦ Φ i)
  let b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V := stdOrthonormalBasis 𝕜 V
  have h_proj_summable :
      Summable (fun n : ℕ ↦ ‖V.orthogonalProjectionOnto (Φ n)‖ ^ 2) := by
    have hs : Summable (fun n : ℕ ↦
        ∑ i : Fin (Module.finrank 𝕜 V), ‖⟪(b i : H), Φ n⟫_𝕜‖ ^ 2) := by
      apply summable_sum
      intro i hi
      exact h_summable (b i : H)
    convert hs using 1
    funext n
    rw [← b.sum_sq_norm_inner_left (V.orthogonalProjectionOnto (Φ n))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [V.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rw [← inner_conj_symm, RCLike.norm_conj]
  have h_proj_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ ‖V.orthogonalProjectionOnto (Φ n)‖ ^ 2) Filter.atTop (nhds 0) :=
    h_proj_summable.tendsto_atTop_zero
  have hsmall_eventually : ∀ᶠ n : ℕ in Filter.atTop,
      ‖V.orthogonalProjectionOnto (Φ n)‖ ^ 2 < ε / (2 * B) := by
    exact (tendsto_order.1 h_proj_tendsto).2 _ (div_pos hε (mul_pos (by norm_num) hB))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hsmall_eventually
  let k := max (N + 1) K
  have hkN : N < k := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
  have hkK : K ≤ k := le_max_right _ _
  have hk_proj : ‖V.orthogonalProjectionOnto (Φ k)‖ ^ 2 < ε / (2 * B) := hK k hkK
  have hmem (n : ℕ) (hn : n ∈ Finset.range (N + 1)) : Φ n ∈ V := by
    apply Submodule.subset_span
    exact ⟨⟨n, Finset.mem_range.mp hn⟩, rfl⟩
  let a : ℕ → ℝ := fun n ↦ ‖⟪Φ k, Φ n⟫_𝕜‖ ^ 2
  have ha : Summable a := h_summable (Φ k)
  have hprefix : ∑ n ∈ Finset.range (N + 1), a n < ε / 2 := by
    have hsum_le : ∑ n ∈ Finset.range (N + 1), a n ≤
        ∑' n : ℕ, ‖⟪(V.orthogonalProjectionOnto (Φ k) : H), Φ n⟫_𝕜‖ ^ 2 := by
      calc
        ∑ n ∈ Finset.range (N + 1), a n =
            ∑ n ∈ Finset.range (N + 1),
              ‖⟪(V.orthogonalProjectionOnto (Φ k) : H), Φ n⟫_𝕜‖ ^ 2 := by
                apply Finset.sum_congr rfl
                intro n hn
                simp only [a]
                rw [← V.inner_orthogonalProjectionOnto_eq_of_mem_right
                  ⟨Φ n, hmem n hn⟩ (Φ k)]
                rfl
        _ ≤ _ := (h_summable (V.orthogonalProjectionOnto (Φ k))).sum_le_tsum _
          (fun _ _ ↦ sq_nonneg _)
    calc
      ∑ n ∈ Finset.range (N + 1), a n ≤ _ := hsum_le
      _ ≤ B * ‖(V.orthogonalProjectionOnto (Φ k) : H)‖ ^ 2 := h_ltB _
      _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hk_proj hB
      _ = ε / 2 := by field_simp [ne_of_gt hB]
  have htail_tendsto : Filter.Tendsto
      (fun r : ℕ ↦ ∑' n : {n : ℕ // n ∉ Finset.range r}, a n) Filter.atTop (nhds 0) :=
    (tendsto_tsum_compl_atTop_zero a).comp Filter.tendsto_finset_range
  have htail_eventually : ∀ᶠ r : ℕ in Filter.atTop,
      (∑' n : {n : ℕ // n ∉ Finset.range r}, a n) < ε / 2 := by
    exact (tendsto_order.1 htail_tendsto).2 _ (half_pos hε)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 htail_eventually
  let m := max (k + 1) M
  have hkm : k < m := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
  have hMm : M ≤ m := le_max_right _ _
  have htail_range : (∑' n : {n : ℕ // n ∉ Finset.range (m + 1)}, a n) < ε / 2 :=
    hM (m + 1) (hMm.trans (Nat.le_succ m))
  have htail : (∑' n : {n : ℕ // m < n}, a n) < ε / 2 := by
    let e : {n : ℕ // m < n} ≃ {n : ℕ // n ∉ Finset.range (m + 1)} :=
      Equiv.subtypeEquivRight (fun n ↦ by simp)
    rw [← e.tsum_eq (fun n ↦ a n)] at htail_range
    exact htail_range
  refine ⟨k, hkN, m, hkm, ?_⟩
  rw [tsum_outside_icc_eq a ha (hkN.trans hkm)]
  linarith

/-- In an infinite-dimensional Hilbert space, frame magnitude measurements cannot be
uniformly stable when the frame-vector norms are uniformly bounded below. -/
theorem exists_phase_separated_vectors_with_close_measurements
    (hH : ¬ FiniteDimensional 𝕜 H) (Φ : ℕ → H) {B c : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ)
    (hc : 0 < c) (hΦ_norm : ∀ n, c ≤ ‖Φ n‖) :
    ∀ δ > 0, ∃ f g : H,
      1 ≤ min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ∧
      magnitudeMeasurementDistance Φ hΦ.summable f g < δ := by
  classical
  intro δ hδ
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hε : 0 < c ^ 2 * δ ^ 2 / 4 := by positivity
  obtain ⟨k, hk, m, hkm, hsmall⟩ :=
    exists_frame_vector_with_small_correlation_outside_interval Φ
      hΦ.has_upper_frame_bound (c ^ 2 * δ ^ 2 / 4) hε 0
  let S : Set H := Set.range fun n : {n : ℕ // n ∈ Finset.Icc 1 m} ↦ Φ n
  obtain ⟨ψ, hψ_norm, hψ_orth⟩ :=
    exists_unit_mem_orthogonal_span_of_finite (s := S) hH (by
      exact Set.finite_range _)
  have hk_mem : k ∈ Finset.Icc 1 m := by
    rw [Finset.mem_Icc]
    omega
  have hΦk0 : Φ k ≠ 0 := by
    intro hk0
    simpa [hk0] using (hc.trans_le (hΦ_norm k))
  let u : H := (‖Φ k‖⁻¹ : 𝕜) • Φ k
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hΦk0
  have hu_mem : u ∈ Submodule.span 𝕜 S := by
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨k, hk_mem⟩, rfl⟩
  have hu_orth_ψ : ⟪u, ψ⟫_𝕜 = 0 := hψ_orth u hu_mem
  let f := u + ψ
  let g := u - ψ
  refine ⟨f, g, ?_, ?_⟩
  · apply le_csInf
    · exact ⟨‖f - g‖, 1, by simp⟩
    · rintro d ⟨α, hα, rfl⟩
      have hdecomp : f - α • g = (1 - α) • u + (1 + α) • ψ := by
        simp only [f, g]
        module
      have horth : ⟪(1 - α) • u, (1 + α) • ψ⟫_𝕜 = 0 := by
        simp [inner_smul_left, inner_smul_right, hu_orth_ψ]
      have hnorm_sq : ‖f - α • g‖ ^ 2 = 4 := by
        rw [hdecomp]
        calc
          ‖(1 - α) • u + (1 + α) • ψ‖ ^ 2 =
              ‖(1 - α) • u‖ ^ 2 + ‖(1 + α) • ψ‖ ^ 2 := by
                simpa [pow_two] using
                  norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
          _ = ‖1 - α‖ ^ 2 + ‖1 + α‖ ^ 2 := by
            rw [show ‖(1 - α) • u‖ = ‖1 - α‖ * ‖u‖ from norm_smul _ _,
              show ‖(1 + α) • ψ‖ = ‖1 + α‖ * ‖ψ‖ from norm_smul _ _,
              hu_norm, hψ_norm, mul_one, mul_one]
          _ = 4 := norm_one_sub_sq_add_norm_one_add_sq α hα
      nlinarith [norm_nonneg (f - α • g)]
  · let q : ℕ → ℝ := fun n ↦
      (‖⟪f, Φ n⟫_𝕜‖ - ‖⟪g, Φ n⟫_𝕜‖) ^ 2
    let x := magnitudeAnalysisOperator Φ hΦ.summable f -
      magnitudeAnalysisOperator Φ hΦ.summable g
    have hq_summable : Summable q := by
      have hx := (lp.memℓp x).summable (by norm_num)
      exact hx.congr fun n ↦ by
        change ‖‖⟪f, Φ n⟫_𝕜‖ - ‖⟪g, Φ n⟫_𝕜‖‖ ^ 2 = q n
        simp [q, Real.norm_eq_abs, sq_abs]
    have hnorm_sq : ‖x‖ ^ 2 = ∑' n : ℕ, q n := by
      simpa [x, q, magnitudeMeasurementDistance] using
        magnitudeMeasurementDistance_sq_eq_tsum Φ hΦ.summable f g
    have hψ_inner (n : ℕ) (hn : n ∈ Finset.Icc 1 m) : ⟪ψ, Φ n⟫_𝕜 = 0 := by
      rw [inner_eq_zero_symm]
      apply hψ_orth
      apply Submodule.subset_span
      exact ⟨⟨n, hn⟩, rfl⟩
    have hq_zero (n : ℕ) (hn : n ∈ Finset.Icc 1 m) : q n = 0 := by
      simp only [q, f, g, inner_add_left, inner_sub_left, hψ_inner n hn, add_zero,
        sub_zero, sub_self]
      norm_num
    have hq_subtype :
        (∑' n : ℕ, q n) = ∑' n : {n : ℕ // n ∉ Finset.Icc 1 m}, q n := by
      let D : Set ℕ := {n : ℕ | n ∉ Finset.Icc 1 m}
      calc
        (∑' n : ℕ, q n) = ∑' n : ℕ, D.indicator q n := by
          apply tsum_congr
          intro n
          by_cases hnD : n ∈ D
          · simp [Set.indicator, hnD]
          · have hn : n ∈ Finset.Icc 1 m := by simpa [D] using hnD
            simp [Set.indicator, hnD, hq_zero n hn]
        _ = ∑' n : D, q n := (tsum_subtype D q).symm
    have hterm (n : {n : ℕ // n ∉ Finset.Icc 1 m}) :
        q n ≤ 4 * ‖Φ k‖⁻¹ ^ 2 * ‖⟪Φ k, Φ n⟫_𝕜‖ ^ 2 := by
      calc
        q n = (‖⟪u, Φ n⟫_𝕜 + ⟪ψ, Φ n⟫_𝕜‖ -
            ‖⟪u, Φ n⟫_𝕜 - ⟪ψ, Φ n⟫_𝕜‖) ^ 2 := by
              simp only [q, f, g, inner_add_left, inner_sub_left]
        _ ≤ 4 * ‖⟪u, Φ n⟫_𝕜‖ ^ 2 := sq_norm_add_sub_norm_sub_le _ _
        _ = 4 * ‖Φ k‖⁻¹ ^ 2 * ‖⟪Φ k, Φ n⟫_𝕜‖ ^ 2 := by
          simp [u, inner_smul_left, norm_mul]
          ring
    have hcorr_summable : Summable (fun n : {n : ℕ // n ∉ Finset.Icc 1 m} ↦
        ‖⟪Φ k, Φ n⟫_𝕜‖ ^ 2) :=
      (hΦ.summable (Φ k)).subtype _
    have hsum_le : (∑' n : ℕ, q n) ≤
        4 * ‖Φ k‖⁻¹ ^ 2 *
          ∑' n : {n : ℕ // n ∉ Finset.Icc 1 m}, ‖⟪Φ k, Φ n⟫_𝕜‖ ^ 2 := by
      rw [hq_subtype, ← hcorr_summable.tsum_mul_left (4 * ‖Φ k‖⁻¹ ^ 2)]
      exact Summable.tsum_le_tsum hterm (hq_summable.subtype _) (hcorr_summable.mul_left _)
    change ‖x‖ < δ
    have hk_lower : c ≤ ‖Φ k‖ := hΦ_norm k
    have hinv_le : ‖Φ k‖⁻¹ ≤ c⁻¹ :=
      (inv_le_inv₀ (hc.trans_le hk_lower) hc).2 hk_lower
    have hnorm_sq_lt : ‖x‖ ^ 2 < δ ^ 2 := by
      rw [hnorm_sq]
      calc
        (∑' n : ℕ, q n) ≤ 4 * ‖Φ k‖⁻¹ ^ 2 *
            ∑' n : {n : ℕ // n ∉ Finset.Icc 1 m}, ‖⟪Φ k, Φ n⟫_𝕜‖ ^ 2 := hsum_le
        _ < 4 * ‖Φ k‖⁻¹ ^ 2 * (c ^ 2 * δ ^ 2 / 4) := by
          gcongr
        _ ≤ 4 * c⁻¹ ^ 2 * (c ^ 2 * δ ^ 2 / 4) := by
          gcongr
        _ = δ ^ 2 := by field_simp
    nlinarith [norm_nonneg x]

/-- In an infinite-dimensional Hilbert space, a frame whose vector norms are uniformly
bounded below does not have Lipschitz-stable magnitude measurements. -/
theorem not_has_lipschitz_stability_of_infiniteDimensional
    (hH : ¬ FiniteDimensional 𝕜 H) (Φ : ℕ → H) {c : ℝ}
    (hΦ : has_upper_frame_bound (𝕜 := 𝕜) Φ)
    (hc : 0 < c) (hΦ_norm : ∀ n, c ≤ ‖Φ n‖) :
    ¬ has_lower_lipschitz_bound_for_magnitude_measurements
      Φ hΦ.summable := by
  obtain ⟨B, hB⟩ := hΦ
  rw [has_lower_lipschitz_bound_for_magnitude_measurements_iff]
  rintro ⟨C, hC, hstable⟩
  obtain ⟨f, g, hphase, hmeasure⟩ :=
    exists_phase_separated_vectors_with_close_measurements hH Φ hB hc hΦ_norm C⁻¹
      (inv_pos.mpr hC)
  have hdist : min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ < 1 := calc
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
        C * magnitudeMeasurementDistance Φ hB.summable f g := hstable f g
    _ < C * C⁻¹ := mul_lt_mul_of_pos_left hmeasure hC
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hC)
  exact (not_lt_of_ge hphase) hdist

private lemma tendsto_growth_times_negative_rpow
    (G : ℕ → ℝ) (hG_mono : Monotone G)
    (hG_tendsto : Filter.Tendsto G Filter.atTop Filter.atTop)
    {a γ : ℝ} (ha : 0 < a) (hγ : 1 < γ) :
    Filter.Tendsto (fun m ↦ (1 + G m * a) * G (m + 1) ^ (-γ))
      Filter.atTop (nhds 0) := by
  have hG_shift : Filter.Tendsto (fun m ↦ G (m + 1)) Filter.atTop Filter.atTop :=
    hG_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
  have hpow_gamma :
      Filter.Tendsto (fun m ↦ G (m + 1) ^ (-γ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (zero_lt_one.trans hγ)).comp hG_shift
  have hpow_sub :
      Filter.Tendsto (fun m ↦ G (m + 1) ^ (-(γ - 1))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp hG_shift
  have hbound : Filter.Tendsto
      (fun m ↦ G (m + 1) ^ (-γ) + a * G (m + 1) ^ (-(γ - 1)))
      Filter.atTop (nhds 0) := by
    simpa using hpow_gamma.add (hpow_sub.const_mul a)
  have hG_pos : ∀ᶠ m : ℕ in Filter.atTop, 0 < G m :=
    hG_tendsto (Filter.eventually_gt_atTop 0)
  apply squeeze_zero' (f := fun m ↦ (1 + G m * a) * G (m + 1) ^ (-γ))
    (g := fun m ↦ G (m + 1) ^ (-γ) + a * G (m + 1) ^ (-(γ - 1)))
  · filter_upwards [hG_pos] with m hm
    have hm' : 0 < G (m + 1) := hm.trans_le (hG_mono (Nat.le_succ m))
    positivity
  · filter_upwards [hG_pos] with m hm
    have hmono : G m ≤ G (m + 1) := hG_mono (Nat.le_succ m)
    have hm' : 0 < G (m + 1) := hm.trans_le hmono
    have hrpow : G (m + 1) * G (m + 1) ^ (-γ) =
        G (m + 1) ^ (-(γ - 1)) := by
      calc
        G (m + 1) * G (m + 1) ^ (-γ) =
            G (m + 1) ^ (1 : ℝ) * G (m + 1) ^ (-γ) := by rw [Real.rpow_one]
        _ = G (m + 1) ^ ((1 : ℝ) + -γ) := (Real.rpow_add hm' _ _).symm
        _ = G (m + 1) ^ (-(γ - 1)) := by ring_nf
    calc
      (1 + G m * a) * G (m + 1) ^ (-γ) =
          G (m + 1) ^ (-γ) + a * (G m * G (m + 1) ^ (-γ)) := by ring
      _ ≤ G (m + 1) ^ (-γ) + a * (G (m + 1) * G (m + 1) ^ (-γ)) := by
        gcongr
      _ = G (m + 1) ^ (-γ) + a * G (m + 1) ^ (-(γ - 1)) := by rw [hrpow]
  · exact hbound

private lemma discrete_estimates_force_zero
    (G : ℕ → ℝ) (hG_mono : Monotone G)
    (hG_tendsto : Filter.Tendsto G Filter.atTop Filter.atTop)
    {a R γ S D : ℝ} (ha : 0 < a) (_hR : 0 < R) (hγ : 1 < γ)
    (_hS : 0 ≤ S) (hD : 0 ≤ D)
    (hest : ∀ m,
      D ≤ (1 + G m * a) * (G (m + 1) ^ (-γ) * R * S)) :
    D = 0 := by
  have hlim : Filter.Tendsto
      (fun m ↦ ((1 + G m * a) * G (m + 1) ^ (-γ)) * (R * S))
      Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_growth_times_negative_rpow G hG_mono hG_tendsto ha hγ).mul_const (R * S)
  have hest' : ∀ m,
      D ≤ ((1 + G m * a) * G (m + 1) ^ (-γ)) * (R * S) := by
    intro m
    simpa [mul_assoc] using hest m
  exact le_antisymm (ge_of_tendsto' hlim hest') hD

private lemma exists_index_with_adjacent_bounds
    (G : ℕ → ℝ) (_hG_mono : Monotone G)
    (hG_tendsto : Filter.Tendsto G Filter.atTop Filter.atTop)
    {N : ℕ} {x : ℝ} (hNx : G N < x) :
    ∃ m ≥ N, G m < x ∧ x ≤ G (m + 1) := by
  obtain ⟨n, hnN, hxn⟩ :=
    Filter.exists_le_of_tendsto_atTop hG_tendsto (N + 1) x
  let p : ℕ → Prop := fun k ↦ N + 1 ≤ k ∧ x ≤ G k
  have hp : ∃ k, p k := ⟨n, hnN, hxn⟩
  let n₀ := Nat.find hp
  have hn₀ : p n₀ := Nat.find_spec hp
  let m := n₀ - 1
  refine ⟨m, by omega, ?_, ?_⟩
  · by_contra hmx
    have hxm : x ≤ G m := le_of_not_gt hmx
    by_cases hmN : m = N
    · exact (not_le_of_gt hNx) (hmN ▸ hxm)
    · have hm_satisfies : p m := ⟨by omega, hxm⟩
      have hn₀m : n₀ ≤ m := Nat.find_min' hp hm_satisfies
      omega
  · have hm_succ : m + 1 = n₀ := by
      dsimp [m]
      omega
    rw [hm_succ]
    exact hn₀.2

private lemma holder_bound_of_discrete_estimates
    (G : ℕ → ℝ) (hG_mono : Monotone G)
    (hG_tendsto : Filter.Tendsto G Filter.atTop Filter.atTop)
    {a R γ : ℝ} (ha : 0 < a) (hR : 0 < R) (hγ : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S d D : ℝ},
      0 ≤ S → 0 ≤ d → 0 ≤ D → D ≤ S →
      (∀ m, D ≤ (1 + G m * a) * (G (m + 1) ^ (-γ) * R * S) + G m * d) →
      D ≤ C * S ^ (1 / γ) * d ^ ((γ - 1) / γ) := by
  obtain ⟨N, _, hGN⟩ := Filter.exists_le_of_tendsto_atTop hG_tendsto 0 1
  let C := G N ^ (γ - 1) + R + a * R + 1
  have hGN_pos : 0 < G N := lt_of_lt_of_le zero_lt_one hGN
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro S d D hS hd hD hDS hest
  by_cases hd0 : d = 0
  · subst d
    have hD0 : D = 0 :=
      discrete_estimates_force_zero G hG_mono hG_tendsto ha hR hγ hS hD
        (by simpa using hest)
    rw [hD0]
    positivity
  by_cases hS0 : S = 0
  · have hD0 : D = 0 := le_antisymm (hS0 ▸ hDS) hD
    rw [hD0]
    positivity
  have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  have hS_pos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  let x := (S / d) ^ (1 / γ)
  have hx_pos : 0 < x := by
    dsimp [x]
    positivity
  have hx_gamma : x ^ γ = S / d := by
    dsimp [x]
    rw [← Real.rpow_mul (div_nonneg hS hd)]
    have hone : (1 / γ) * γ = 1 := by field_simp
    rw [hone, Real.rpow_one]
  have hx_neg_gamma : x ^ (-γ) * S = d := by
    rw [Real.rpow_neg hx_pos.le, hx_gamma]
    rw [inv_div]
    field_simp
  have hx_mul : x * d = S ^ (1 / γ) * d ^ ((γ - 1) / γ) := by
    dsimp [x]
    rw [Real.div_rpow hS hd]
    have hdpow : d / d ^ (1 / γ) = d ^ (1 - 1 / γ) := by
      rw [Real.rpow_sub hd_pos, Real.rpow_one]
    rw [show S ^ (1 / γ) / d ^ (1 / γ) * d =
        S ^ (1 / γ) * (d / d ^ (1 / γ)) by ring, hdpow]
    congr 1
    field_simp
  by_cases hxN : x ≤ G N
  · have hxpow_le : x ^ (γ - 1) ≤ G N ^ (γ - 1) :=
      Real.rpow_le_rpow hx_pos.le hxN (sub_nonneg.mpr hγ.le)
    have hS_eq : S = x ^ (γ - 1) * (x * d) := by
      have hx_split : x ^ γ = x ^ (γ - 1) * x := by
        calc
          x ^ γ = x ^ ((γ - 1) + 1) := by ring_nf
          _ = x ^ (γ - 1) * x ^ (1 : ℝ) := Real.rpow_add hx_pos _ _
          _ = x ^ (γ - 1) * x := by rw [Real.rpow_one]
      calc
        S = (S / d) * d := by field_simp
        _ = x ^ γ * d := by rw [hx_gamma]
        _ = x ^ (γ - 1) * (x * d) := by rw [hx_split, mul_assoc]
    calc
      D ≤ S := hDS
      _ = x ^ (γ - 1) * (x * d) := hS_eq
      _ ≤ G N ^ (γ - 1) * (x * d) := by gcongr
      _ ≤ C * (x * d) := by
        gcongr
        dsimp [C]
        nlinarith [hR, mul_pos ha hR]
      _ = C * S ^ (1 / γ) * d ^ ((γ - 1) / γ) := by rw [hx_mul, mul_assoc]
  · have hNx : G N < x := lt_of_not_ge hxN
    obtain ⟨m, hmN, hGm, hxnext⟩ :=
      exists_index_with_adjacent_bounds G hG_mono hG_tendsto hNx
    have hGm_nonneg : 0 ≤ G m :=
      zero_le_one.trans (hGN.trans (hG_mono hmN))
    have hnext_pos : 0 < G (m + 1) := hx_pos.trans_le hxnext
    have hpow_le : G (m + 1) ^ (-γ) ≤ x ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hx_pos hxnext
        (neg_nonpos.mpr (zero_lt_one.trans hγ).le)
    have hd_le_xd : d ≤ x * d := by
      have hx_one : 1 ≤ x := hGN.trans hNx.le
      nlinarith
    calc
      D ≤ (1 + G m * a) * (G (m + 1) ^ (-γ) * R * S) + G m * d := hest m
      _ ≤ (1 + x * a) * (x ^ (-γ) * R * S) + x * d := by gcongr
      _ = (1 + x * a) * (R * d) + x * d := by
        rw [show x ^ (-γ) * R * S = R * (x ^ (-γ) * S) by ring, hx_neg_gamma]
      _ ≤ (R + a * R + 1) * (x * d) := by nlinarith
      _ ≤ C * (x * d) := by
        gcongr
        dsimp [C]
        nlinarith [Real.rpow_nonneg hGN_pos.le (γ - 1)]
      _ = C * S ^ (1 / γ) * d ^ ((γ - 1) / γ) := by rw [hx_mul, mul_assoc]

private lemma stability_constant_succ_pos
    (Φ : ℕ → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ)
    (V : ℕ → Submodule 𝕜 H) [∀ m, FiniteDimensional 𝕜 (V m)]
    (hV_dim : ∀ m, Module.finrank 𝕜 (V m) < Module.finrank 𝕜 (V (m + 1)))
    (G : ℕ → ℝ)
    (hG_stable : ∀ m (f g : V m),
      min_{‖ω : 𝕜‖ = 1} ‖(f : H) - ω • (g : H)‖ ≤
        G m * magnitudeMeasurementDistance Φ hΦ (f : H) (g : H))
    (m : ℕ) : 0 < G (m + 1) := by
  have hdim : 0 < Module.finrank 𝕜 (V (m + 1)) :=
    lt_of_le_of_lt (Nat.zero_le _) (hV_dim m)
  obtain ⟨u, hu⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := 𝕜) (M := V (m + 1))).mp hdim
  have hu_norm : 0 < ‖(u : H)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hu)
  have hmeasure : 0 ≤
      magnitudeMeasurementDistance Φ hΦ (u : H) 0 := norm_nonneg _
  have hlocal : ‖(u : H)‖ ≤ G (m + 1) *
      magnitudeMeasurementDistance Φ hΦ (u : H) 0 := by
    simpa using hG_stable (m + 1) u 0
  by_contra hG
  exact (not_le_of_gt hu_norm)
    (hlocal.trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hG) hmeasure))

private lemma phaseDistance_le_projection_estimate
    (Φ : ℕ → H) {B G₀ : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ)
    (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W]
    (hG₀ : 0 ≤ G₀)
    (hstable : ∀ f g : W,
      min_{‖ω : 𝕜‖ = 1} ‖(f : H) - ω • (g : H)‖ ≤
        G₀ * magnitudeMeasurementDistance Φ hΦ.summable (f : H) (g : H))
    (f g : H) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
      (1 + G₀ * Real.sqrt B) *
          (‖f - W.orthogonalProjectionOnto f‖ + ‖g - W.orthogonalProjectionOnto g‖) +
        G₀ * magnitudeMeasurementDistance Φ hΦ.summable f g := by
  let pf : W := W.orthogonalProjectionOnto f
  let pg : W := W.orthogonalProjectionOnto g
  have hf_measure : magnitudeMeasurementDistance Φ hΦ.summable (pf : H) f ≤
      Real.sqrt B * ‖f - (pf : H)‖ := by
    calc
      magnitudeMeasurementDistance Φ hΦ.summable (pf : H) f =
          magnitudeMeasurementDistance Φ hΦ.summable f (pf : H) :=
        magnitudeMeasurementDistance_comm Φ hΦ.summable _ _
      _ ≤ Real.sqrt B * min_{‖ω : 𝕜‖ = 1} ‖f - ω • (pf : H)‖ :=
        magnitudeAnalysisOperator_upper_lipschitz_bound Φ hΦ _ _
      _ ≤ Real.sqrt B * ‖f - (pf : H)‖ := by
        gcongr
        exact phaseDistance_le_norm_sub (𝕜 := 𝕜) f (pf : H)
  have hg_measure : magnitudeMeasurementDistance Φ hΦ.summable g (pg : H) ≤
      Real.sqrt B * ‖g - (pg : H)‖ := by
    calc
      magnitudeMeasurementDistance Φ hΦ.summable g (pg : H) ≤
          Real.sqrt B * min_{‖ω : 𝕜‖ = 1} ‖g - ω • (pg : H)‖ :=
        magnitudeAnalysisOperator_upper_lipschitz_bound Φ hΦ _ _
      _ ≤ Real.sqrt B * ‖g - (pg : H)‖ := by
        gcongr
        exact phaseDistance_le_norm_sub (𝕜 := 𝕜) g (pg : H)
  have hmeasure : magnitudeMeasurementDistance Φ hΦ.summable (pf : H) (pg : H) ≤
      Real.sqrt B * ‖f - (pf : H)‖ +
        magnitudeMeasurementDistance Φ hΦ.summable f g +
          Real.sqrt B * ‖g - (pg : H)‖ := by
    calc
      magnitudeMeasurementDistance Φ hΦ.summable (pf : H) (pg : H) ≤
          magnitudeMeasurementDistance Φ hΦ.summable (pf : H) f +
            magnitudeMeasurementDistance Φ hΦ.summable f (pg : H) :=
        magnitudeMeasurementDistance_triangle Φ hΦ.summable _ _ _
      _ ≤ magnitudeMeasurementDistance Φ hΦ.summable (pf : H) f +
          (magnitudeMeasurementDistance Φ hΦ.summable f g +
            magnitudeMeasurementDistance Φ hΦ.summable g (pg : H)) := by
        gcongr
        exact magnitudeMeasurementDistance_triangle Φ hΦ.summable _ _ _
      _ ≤ _ := by linarith
  have hphase := phaseDistance_le_norm_sub_add_phaseDistance_add_norm_sub
    (𝕜 := 𝕜) f (pf : H) g (pg : H)
  have hlocal := hstable pf pg
  have hscaled := mul_le_mul_of_nonneg_left hmeasure hG₀
  dsimp [pf, pg] at hphase hlocal hscaled ⊢
  nlinarith

private lemma phaseDistance_le_shifted_discrete_estimate
    (Φ : ℕ → H) {B : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ)
    (V : ℕ → Submodule 𝕜 H) [∀ m, FiniteDimensional 𝕜 (V m)]
    (hV_dim : ∀ m, Module.finrank 𝕜 (V m) < Module.finrank 𝕜 (V (m + 1)))
    (G : ℕ → ℝ)
    (hG_stable : ∀ m (f g : V m),
      min_{‖ω : 𝕜‖ = 1} ‖(f : H) - ω • (g : H)‖ ≤
        G m * magnitudeMeasurementDistance Φ hΦ.summable (f : H) (g : H))
    {γ R : ℝ} (f g : H)
    (hf : ∀ m, ‖f - (V m).orthogonalProjectionOnto f‖ ≤
      G (m + 1) ^ (-γ) * R * ‖f‖)
    (hg : ∀ m, ‖g - (V m).orthogonalProjectionOnto g‖ ≤
      G (m + 1) ^ (-γ) * R * ‖g‖)
    (m : ℕ) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
      (1 + G (m + 1) * Real.sqrt B) *
          (G (m + 2) ^ (-γ) * R * (‖f‖ + ‖g‖)) +
        G (m + 1) * magnitudeMeasurementDistance Φ hΦ.summable f g := by
  have hG_pos := stability_constant_succ_pos Φ hΦ.summable V hV_dim G hG_stable m
  have hproj := phaseDistance_le_projection_estimate Φ hΦ (V (m + 1)) hG_pos.le
    (hG_stable (m + 1)) f g
  have herr :
      ‖f - (V (m + 1)).orthogonalProjectionOnto f‖ +
          ‖g - (V (m + 1)).orthogonalProjectionOnto g‖ ≤
        G (m + 2) ^ (-γ) * R * (‖f‖ + ‖g‖) := by
    calc
      _ ≤ G (m + 2) ^ (-γ) * R * ‖f‖ + G (m + 2) ^ (-γ) * R * ‖g‖ :=
        add_le_add (by simpa [Nat.add_assoc] using hf (m + 1))
          (by simpa [Nat.add_assoc] using hg (m + 1))
      _ = _ := by ring
  have hfactor : 0 ≤ 1 + G (m + 1) * Real.sqrt B := by positivity
  exact hproj.trans (add_le_add (mul_le_mul_of_nonneg_left herr hfactor) (le_refl _))

/-- Vectors that are approximated sufficiently rapidly by finite-dimensional subspaces
satisfy a Hölder stability estimate for magnitude measurements. -/
theorem holder_stability_on_approximable_vectors
    (hH : ¬ FiniteDimensional 𝕜 H) (Φ : ℕ → H) {B : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ)
    (V : ℕ → Submodule 𝕜 H) [∀ m, FiniteDimensional 𝕜 (V m)]
    (hV_dim : ∀ m, Module.finrank 𝕜 (V m) < Module.finrank 𝕜 (V (m + 1)))
    (G : ℕ → ℝ) (hG_mono : Monotone G)
    (hG_tendsto : Filter.Tendsto G Filter.atTop Filter.atTop)
    (hG_stable : ∀ m (f g : V m),
      min_{‖ω : 𝕜‖ = 1} ‖(f : H) - ω • (g : H)‖ ≤
        G m * magnitudeMeasurementDistance Φ hΦ.summable (f : H) (g : H))
    {γ R : ℝ} (hγ : 1 < γ) (hR : 0 < R) :
    let 𝓑 : Set H := {f | ∀ m,
      ‖f - (V m).orthogonalProjectionOnto f‖ ≤
        G (m + 1) ^ (-γ) * R * ‖f‖}
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ 𝓑, ∀ g ∈ 𝓑,
      min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
        C * (‖f‖ + ‖g‖) ^ (1 / γ) *
          magnitudeMeasurementDistance Φ hΦ.summable f g ^ ((γ - 1) / γ) := by
  by_cases hfd : FiniteDimensional 𝕜 H
  · exact (hH hfd).elim
  dsimp only
  let G' : ℕ → ℝ := fun m ↦ G (m + 1)
  have hG'_mono : Monotone G' := fun _ _ hmn ↦ hG_mono (Nat.add_le_add_right hmn 1)
  have hG'_tendsto : Filter.Tendsto G' Filter.atTop Filter.atTop :=
    hG_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
  have hsqrt : 0 < Real.sqrt B := Real.sqrt_pos.2 hΦ.pos
  obtain ⟨C, hC, hholder⟩ :=
    holder_bound_of_discrete_estimates G' hG'_mono hG'_tendsto hsqrt hR hγ
  refine ⟨C, hC, ?_⟩
  intro f hf g hg
  apply hholder (add_nonneg (norm_nonneg f) (norm_nonneg g))
  · exact norm_nonneg _
  · exact phaseDistance_nonneg f g
  · calc
      min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ ‖f - (1 : 𝕜) • g‖ :=
        phaseDistance_le_norm_sub_smul (f := f) (g := g) norm_one
      _ ≤ ‖f‖ + ‖g‖ := by simpa using norm_sub_le f g
  · intro m
    simpa [G', Nat.add_assoc] using
      phaseDistance_le_shifted_discrete_estimate Φ hΦ V hV_dim G hG_stable f g hf hg m

/-- Rapid finite-dimensional approximation gives Hölder-stable magnitude measurements
with measurement exponent `(γ - 1) / γ`. -/
theorem has_holder_stable_magnitude_measurements_on_approximable_vectors
    (hH : ¬ FiniteDimensional 𝕜 H) (Φ : ℕ → H) {B : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ)
    (V : ℕ → Submodule 𝕜 H) [∀ m, FiniteDimensional 𝕜 (V m)]
    (hV_dim : ∀ m, Module.finrank 𝕜 (V m) < Module.finrank 𝕜 (V (m + 1)))
    (G : ℕ → ℝ) (hG_mono : Monotone G)
    (hG_tendsto : Filter.Tendsto G Filter.atTop Filter.atTop)
    (hG_stable : ∀ m (f g : V m),
      min_{‖ω : 𝕜‖ = 1} ‖(f : H) - ω • (g : H)‖ ≤
        G m * magnitudeMeasurementDistance Φ hΦ.summable (f : H) (g : H))
    {γ R : ℝ} (hγ : 1 < γ) (hR : 0 < R) :
    let 𝓑 : Set H := {f | ∀ m,
      ‖f - (V m).orthogonalProjectionOnto f‖ ≤
        G (m + 1) ^ (-γ) * R * ‖f‖}
    ∃ C : ℝ, has_holder_stable_magnitude_measurements_on
      Φ hΦ.summable C ((γ - 1) / γ) 𝓑 := by
  obtain ⟨C, hC, h⟩ :=
    holder_stability_on_approximable_vectors hH Φ hΦ V hV_dim G hG_mono hG_tendsto
      hG_stable hγ hR
  have hγ₀ : 0 < γ := zero_lt_one.trans hγ
  have hexp : 1 - (γ - 1) / γ = 1 / γ := by
    field_simp
    ring
  refine ⟨C, hC, div_pos (sub_pos.mpr hγ) hγ₀,
    (div_le_one hγ₀).mpr (by linarith), ?_⟩
  intro f hf g hg
  simpa only [hexp, magnitudeMeasurementDistance, mul_assoc, mul_left_comm, mul_comm]
    using h f hf g hg

end PhaseRetrieval.InnerProductMeasurements
