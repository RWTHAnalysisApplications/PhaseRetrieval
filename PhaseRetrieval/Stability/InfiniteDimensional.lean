import PhaseRetrieval.Stability.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Infinite-dimensional stability

Auxiliary results for studying the stability of phase retrieval in infinite-dimensional spaces.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval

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
    (Φ : ℕ → H) (hΦ : is_frame (𝕜 := 𝕜) Φ)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ k > N, ∃ m > k,
      (∑' n : {n : ℕ // n ∉ Finset.Icc (N + 1) m}, ‖⟪Φ k, Φ n⟫_𝕜‖ ^ 2) < ε := by
  classical
  obtain ⟨A, B, hA, hAB, _, h_upper⟩ := hΦ
  have hB : 0 < B := hA.trans_le hAB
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
      exact h_upper.summable (b i : H)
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
  have ha : Summable a := h_upper.summable (Φ k)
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
        _ ≤ _ := (h_upper.summable (V.orthogonalProjectionOnto (Φ k))).sum_le_tsum _
          (fun _ _ ↦ sq_nonneg _)
    calc
      ∑ n ∈ Finset.range (N + 1), a n ≤ _ := hsum_le
      _ ≤ B * ‖(V.orthogonalProjectionOnto (Φ k) : H)‖ ^ 2 := h_upper.le _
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
    (hH : ¬ FiniteDimensional 𝕜 H) (Φ : ℕ → H) {A B c : ℝ}
    (hΦ : is_frame_with_bounds (𝕜 := 𝕜) A B Φ)
    (hc : 0 < c) (hΦ_norm : ∀ n, c ≤ ‖Φ n‖) :
    ∀ δ > 0, ∃ f g : H,
      1 ≤ phaseDistance (𝕜 := 𝕜) f g ∧
      ‖magnitudeAnalysisOperator Φ hΦ.upper_frame_bound f -
        magnitudeAnalysisOperator Φ hΦ.upper_frame_bound g‖ < δ := by
  classical
  intro δ hδ
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hε : 0 < c ^ 2 * δ ^ 2 / 4 := by positivity
  obtain ⟨k, hk, m, hkm, hsmall⟩ :=
    exists_frame_vector_with_small_correlation_outside_interval Φ
      ⟨A, B, hΦ⟩ (c ^ 2 * δ ^ 2 / 4) hε 0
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
    let x := magnitudeAnalysisOperator Φ hΦ.upper_frame_bound f -
      magnitudeAnalysisOperator Φ hΦ.upper_frame_bound g
    have hq_summable : Summable q := by
      have hx := (lp.memℓp x).summable (by norm_num)
      exact hx.congr fun n ↦ by
        change ‖‖⟪f, Φ n⟫_𝕜‖ - ‖⟪g, Φ n⟫_𝕜‖‖ ^ 2 = q n
        simp [q, Real.norm_eq_abs, sq_abs]
    have hnorm_sq : ‖x‖ ^ 2 = ∑' n : ℕ, q n := by
      simpa [x, q] using
        norm_magnitudeAnalysisOperator_sub_sq_eq_tsum Φ hΦ.upper_frame_bound f g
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
      (hΦ.upper_frame_bound.summable (Φ k)).subtype _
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

end PhaseRetrieval
