/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Frames in inner product spaces

Lower and upper frame bounds, frames, tight frames and Parseval frames for families of vectors
in a real or complex inner product space, together with the analysis operator into `ℓ²`.
In a complete space, every family with a lower frame bound has dense linear span.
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

/-- The analysis operator of a family with square summable coefficients, as a linear map into
`ℓ²`. -/
def analysisOperator {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) : H →ₗ[𝕜] lp (fun _ : I ↦ 𝕜) 2 where
  toFun f := ⟨fun n ↦ ⟪Φ n, f⟫_𝕜, by
    apply memℓp_gen
    simpa [norm_inner_symm] using hΦ f⟩
  map_add' f g := by
    ext n
    exact inner_add_right _ _ _
  map_smul' c f := by
    ext n
    exact inner_smul_right _ _ _

/-- Scoped notation for the analysis operator. -/
scoped notation "𝓣" => analysisOperator

/-- The entries of the analysis operator are the inner products with the family. -/
@[simp] theorem analysisOperator_apply (Φ : I → H)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f : H) (n : I) :
    𝓣 hΦ f n = ⟪Φ n, f⟫_𝕜 :=
  rfl

/-- The squared norm of the analysis coefficients is the sum of their squared magnitudes. -/
theorem norm_analysisOperator_sq_eq_tsum {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f : H) :
    ‖𝓣 hΦ f‖ ^ 2 = ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 := by
  simpa [norm_inner_symm] using lp.norm_rpow_eq_tsum (by norm_num) (𝓣 hΦ f)

/-- A lower frame bound `A` bounds the analysis operator from below by `√A`. -/
theorem is_lower_frame_bound.sqrt_mul_norm_le_norm_analysisOperator {A : ℝ} {Φ : I → H}
    (hA : is_lower_frame_bound (𝕜 := 𝕜) A Φ)
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (f : H) :
    Real.sqrt A * ‖f‖ ≤ ‖𝓣 hΦ f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (𝓣 hΦ f)), ← Real.sqrt_sq (norm_nonneg f),
    ← Real.sqrt_mul hA.pos.le]
  exact Real.sqrt_le_sqrt ((hA.le f).trans_eq (norm_analysisOperator_sq_eq_tsum hΦ f).symm)

-- Note: The summability of the frame coefficients is part of the definition, because `∑'` is
--       zero for families that are not summable, so the inequality alone would also hold when
--       the sum diverges.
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

/-- An upper frame bound `B` bounds the analysis operator by `√B`. -/
theorem is_upper_frame_bound.norm_analysisOperator_le {B : ℝ} {Φ : I → H}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) (f : H) :
    ‖𝓣 hΦ.summable f‖ ≤ Real.sqrt B * ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul hΦ.pos.le]
  exact Real.sqrt_le_sqrt ((norm_analysisOperator_sq_eq_tsum hΦ.summable f).trans_le (hΦ.le f))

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

/-- A family is a tight frame if it has equal lower and upper frame bounds. -/
def is_tight_frame (Φ : I → H) : Prop :=
  ∃ A : ℝ, is_frame_with_bounds (𝕜 := 𝕜) A A Φ

/-- A family is a Parseval frame if both of its frame bounds are one. -/
def is_parseval_frame (Φ : I → H) : Prop :=
  is_frame_with_bounds (𝕜 := 𝕜) 1 1 Φ

end PhaseRetrieval
