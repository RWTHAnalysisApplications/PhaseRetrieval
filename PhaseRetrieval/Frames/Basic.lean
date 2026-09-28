import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Basic definitions for Frames

Definitions of frame boundes, frames, tight frames and Parseval frames.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-- `A` is a lower frame bound for a family of vectors. -/
def is_lower_frame_bound (A : ℝ) (Φ : I → H) : Prop :=
  0 < A ∧
  ∀ f : H,
    A * ‖f‖ ^ 2 ≤ ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2

/-- The lower bound of a frame is positive. -/
theorem is_lower_frame_bound.pos {A : ℝ} {Φ : I → H}
    (hΦ : is_lower_frame_bound (𝕜 := 𝕜) A Φ) :
    0 < A :=
  hΦ.1

/-- The frame-coefficient sum satisfies its specified lower frame bound. -/
theorem is_lower_frame_bound.le {A : ℝ} {Φ : I → H}
    (hΦ : is_lower_frame_bound (𝕜 := 𝕜) A Φ) (f : H) :
    A * ‖f‖ ^ 2 ≤ ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 :=
  hΦ.2 f

/-- A family has a lower frame bound if it admits some specified lower frame bound. -/
def has_lower_frame_bound (Φ : I → H) : Prop :=
  ∃ A : ℝ, is_lower_frame_bound (𝕜 := 𝕜) A Φ

/-- A family with a lower frame bound densely spans the Hilbert space. -/
theorem has_lower_frame_bound.topologicalClosure_span_eq_top [CompleteSpace H]
    {Φ : I → H} (hΦ : has_lower_frame_bound (𝕜 := 𝕜) Φ) :
    Submodule.topologicalClosure (Submodule.span 𝕜 (Set.range Φ)) = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  obtain ⟨_, hA⟩ := hΦ
  have hf_inner : ∀ n : I, ⟪f, Φ n⟫_𝕜 = 0 := by
    intro n
    exact (Submodule.mem_orthogonal' _ _).mp hf _
      (Submodule.subset_span ⟨n, rfl⟩)
  have h_bound := hA.le f
  have h_sum : ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 = 0 := by
    simp [hf_inner]
  rw [h_sum] at h_bound
  have h_norm : ‖f‖ ^ 2 = 0 := by
    nlinarith [hA.pos, sq_nonneg ‖f‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm)

/-- A specified lower frame bound witnesses that the family has a lower frame bound. -/
theorem is_lower_frame_bound.has_lower_frame_bound {B : ℝ} {Φ : I → H}
    (hΦ : is_lower_frame_bound (𝕜 := 𝕜) B Φ) :
    has_lower_frame_bound (𝕜 := 𝕜) Φ := by
  exact ⟨B, hΦ⟩

/-- Every vector has square-summable analysis coefficients. -/
def has_square_summable_coefficients (Φ : I → H) : Prop :=
  ∀ f : H, Summable (fun n : I ↦ ‖⟪f, Φ n⟫_𝕜‖ ^ 2)

/-- The analysis operator of a family with square summable coefficients, taking values in `ℓ²`. -/
def analysisOperator (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) : H → lp (fun _ : I ↦ 𝕜) 2 :=
  fun f ↦ ⟨fun n ↦ ⟪f, Φ n⟫_𝕜, by
    apply memℓp_gen
    simpa using hΦ f⟩

-- Note: We explicitly need to state the summability of the frame coefficients
--       in the definition of an upper frame bound, because Lean doesnt automatically
--       infer it from the inequality.
/-- `B` is an upper frame bound for a family of vectors. -/
def is_upper_frame_bound (B : ℝ) (Φ : I → H) : Prop :=
  0 < B ∧
  (has_square_summable_coefficients (𝕜 := 𝕜) Φ) ∧
  ∀ f : H,
    ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2

/-- The upper bound of a frame is positive. -/
theorem is_upper_frame_bound.pos {B : ℝ} {Φ : I → H}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) :
    0 < B :=
  hΦ.1

/-- The squared frame coefficients are summable when an upper frame bound exists. -/
theorem is_upper_frame_bound.summable {B : ℝ} {Φ : I → H}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) (f : H) :
    Summable (fun n : I ↦ ‖⟪f, Φ n⟫_𝕜‖ ^ 2) :=
  hΦ.2.1 f

/-- The frame-coefficient sum satisfies its specified upper frame bound. -/
theorem is_upper_frame_bound.le {B : ℝ} {Φ : I → H}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) (f : H) :
    ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2 :=
  hΦ.2.2 f

/-- A family has an upper frame bound if it admits some specified upper frame bound.
Equivalently, it is a Bessel sequence. -/
def has_upper_frame_bound (Φ : I → H) : Prop :=
  ∃ B : ℝ, is_upper_frame_bound (𝕜 := 𝕜) B Φ

/-- A specified upper frame bound witnesses that the family has an upper frame bound. -/
theorem is_upper_frame_bound.has_upper_frame_bound {B : ℝ} {Φ : I → H}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) :
    has_upper_frame_bound (𝕜 := 𝕜) Φ := by
  exact ⟨B, hΦ⟩

/-- A family with an upper frame bound has square-summable analysis coefficients. -/
theorem has_upper_frame_bound.summable {Φ : I → H}
    (hΦ : has_upper_frame_bound (𝕜 := 𝕜) Φ) :
    has_square_summable_coefficients (𝕜 := 𝕜) Φ := by
  obtain ⟨B, hB⟩ := hΦ
  exact hB.2.1

/-- A family of vectors satisfies the frame inequalities with bounds `A` and `B`. -/
def is_frame_with_bounds (A B : ℝ) (Φ : I → H) : Prop :=
  A ≤ B ∧
  is_lower_frame_bound (𝕜 := 𝕜) A Φ ∧
  is_upper_frame_bound (𝕜 := 𝕜) B Φ

/-- A family with specified frame bounds has the specified upper frame bound. -/
theorem is_frame_with_bounds.upper_frame_bound {A B : ℝ} {Φ : I → H}
    (hΦ : is_frame_with_bounds (𝕜 := 𝕜) A B Φ) :
    is_upper_frame_bound (𝕜 := 𝕜) B Φ :=
  hΦ.2.2

/-- A family with specified frame bounds has the specified lower frame bound. -/
theorem is_frame_with_bounds.lower_frame_bound {A B : ℝ} {Φ : I → H}
    (hΦ : is_frame_with_bounds (𝕜 := 𝕜) A B Φ) :
    is_lower_frame_bound (𝕜 := 𝕜) A Φ :=
  hΦ.2.1

/-- A family with specified frame bounds has an upper frame bound. -/
theorem is_frame_with_bounds.has_upper_frame_bound {A B : ℝ} {Φ : I → H}
    (hΦ : is_frame_with_bounds (𝕜 := 𝕜) A B Φ) :
    has_upper_frame_bound (𝕜 := 𝕜) Φ :=
  hΦ.2.2.has_upper_frame_bound

/-- A family with specified frame bounds has a lower frame bound. -/
theorem is_frame_with_bounds.has_lower_frame_bound {A B : ℝ} {Φ : I → H}
    (hΦ : is_frame_with_bounds (𝕜 := 𝕜) A B Φ) :
    has_lower_frame_bound (𝕜 := 𝕜) Φ :=
  hΦ.2.1.has_lower_frame_bound

/-- A family of vectors is a frame if it admits positive lower and upper frame bounds. -/
def is_frame (Φ : I → H) : Prop :=
  ∃ A B : ℝ, is_frame_with_bounds (𝕜 := 𝕜) A B Φ

/-- A frame has a lower frame bound. -/
theorem is_frame.has_lower_frame_bound {Φ : I → H}
    (hΦ : is_frame (𝕜 := 𝕜) Φ) :
    has_lower_frame_bound (𝕜 := 𝕜) Φ := by
  obtain ⟨_, _, hAB⟩ := hΦ
  exact hAB.has_lower_frame_bound

/-- A frame has an upper frame bound. -/
theorem is_frame.has_upper_frame_bound {Φ : I → H}
    (hΦ : is_frame (𝕜 := 𝕜) Φ) :
    has_upper_frame_bound (𝕜 := 𝕜) Φ := by
  obtain ⟨_, _, hAB⟩ := hΦ
  exact hAB.has_upper_frame_bound

/-- The vectors of a frame densely span the Hilbert space. -/
theorem is_frame.topologicalClosure_span_eq_top [CompleteSpace H] {Φ : I → H}
    (hΦ : is_frame (𝕜 := 𝕜) Φ) :
    Submodule.topologicalClosure (Submodule.span 𝕜 (Set.range Φ)) = ⊤ := by
  exact hΦ.has_lower_frame_bound.topologicalClosure_span_eq_top

private lemma is_frame_of_injective_coefficient_map [FiniteDimensional 𝕜 H] [Fintype I]
    {Φ : I → H} (T : H →ₗ[𝕜] EuclideanSpace 𝕜 I) (hT : T.ker = ⊥)
    (h_norm : ∀ f, ‖T f‖ ^ 2 = ∑' i, ‖⟪f, Φ i⟫_𝕜‖ ^ 2) :
    is_frame (𝕜 := 𝕜) Φ := by
  obtain ⟨K, _, hK⟩ := T.exists_antilipschitzWith hT
  obtain ⟨a, ha, h_lower⟩ := antilipschitzWith_iff_exists_mul_le_norm.mp ⟨K, hK⟩
  obtain ⟨b, hb, h_upper⟩ :=
    SemilinearMapClass.bound_of_continuous T T.continuous_of_finiteDimensional
  refine ⟨a ^ 2, a ^ 2 + b ^ 2, le_add_of_nonneg_right (sq_nonneg b),
    ⟨sq_pos_of_pos ha, ?_⟩, ?_⟩
  · intro f
    simpa only [mul_pow, h_norm f] using
      (sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg f)) (norm_nonneg (T f))).mpr (h_lower f)
  · refine ⟨add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg b),
      fun f ↦ Summable.of_finite, ?_⟩
    intro f
    have h_sq := (sq_le_sq₀ (norm_nonneg (T f))
      (mul_nonneg hb.le (norm_nonneg f))).mpr (h_upper f)
    nlinarith [h_norm f, mul_nonneg (sq_nonneg a) (sq_nonneg ‖f‖)]

private lemma is_frame_of_span_eq_top [FiniteDimensional 𝕜 H] [Finite I] {Φ : I → H}
    (h_span : Submodule.span 𝕜 (Set.range Φ) = ⊤) : is_frame (𝕜 := 𝕜) Φ := by
  let := Fintype.ofFinite I
  let T : H →ₗ[𝕜] EuclideanSpace 𝕜 I :=
    (WithLp.linearEquiv 2 𝕜 (I → 𝕜)).symm.toLinearMap.comp
      (LinearMap.pi fun i ↦ innerₛₗ 𝕜 (Φ i))
  refine is_frame_of_injective_coefficient_map T ?_ ?_
  · apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    have h_le : Submodule.span 𝕜 (Set.range Φ) ≤ (innerₛₗ 𝕜 f).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact inner_eq_zero_symm.mp
        (congrArg (fun v : EuclideanSpace 𝕜 I ↦ v.ofLp i) (show T f = 0 from hf))
    exact inner_self_eq_zero.mp (h_le (h_span.symm ▸ Submodule.mem_top))
  · intro f
    simpa [T, tsum_fintype, norm_inner_symm] using EuclideanSpace.norm_sq_eq (T f)

/-- A finite family in a finite-dimensional space is a frame if and only if it spans
the space. -/
theorem is_frame_iff_span_eq_top
    [FiniteDimensional 𝕜 H] [Finite I] {Φ : I → H} :
    is_frame (𝕜 := 𝕜) Φ ↔
      Submodule.span 𝕜 (Set.range Φ) = ⊤ := by
  refine ⟨?_, is_frame_of_span_eq_top⟩
  intro hΦ
  let := FiniteDimensional.complete 𝕜 H
  simpa only [Submodule.topologicalClosure_eq_self] using
    hΦ.topologicalClosure_span_eq_top

/-- A family is a tight frame if it has equal lower and upper frame bounds. -/
def is_tight_frame (Φ : I → H) : Prop :=
  ∃ A : ℝ, is_frame_with_bounds (𝕜 := 𝕜) A A Φ

/-- A family is a Parseval frame if both of its frame bounds are one. -/
def is_parseval_frame (Φ : I → H) : Prop :=
  is_frame_with_bounds (𝕜 := 𝕜) 1 1 Φ

/-- A family in a finite-dimensional space is full spark if every subfamily containing at
most the dimension of the space is linearly independent. -/
-- Use ≤ instead of = to allow for the case where the family has fewer vectors than the
-- dimension of the space. We could also restrict the families to those which have at
-- least as many vectors as the dimension and then exchange ≤ for =.
def is_full_spark [FiniteDimensional 𝕜 H] (Φ : I → H) : Prop :=
  ∀ S : Finset I, S.card ≤ Module.finrank 𝕜 H →
    LinearIndependent 𝕜 (fun n : S ↦ Φ n)

/-- A full-spark family spans the space on every subset with at least as many indices as the
dimension. -/
theorem is_full_spark.span_image_eq_top [FiniteDimensional 𝕜 H] {Φ : I → H}
    (hΦ : is_full_spark (𝕜 := 𝕜) Φ) (s : Finset I) (h_card : Module.finrank 𝕜 H ≤ s.card) :
    Submodule.span 𝕜 (Φ '' s) = ⊤ := by
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq h_card
  have h_span := (hΦ t ht.le).span_eq_top_of_card_eq_finrank' ((Fintype.card_coe t).trans ht)
  refine top_unique (h_span ▸ Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨i, hts i.property, rfl⟩

end PhaseRetrieval
