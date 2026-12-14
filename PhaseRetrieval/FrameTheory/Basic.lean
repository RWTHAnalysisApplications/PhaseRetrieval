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

variable (𝕜) in
/-- `A` is a lower frame bound for a family of vectors. An infinite sum is zero by convention
when the family is not summable, so the inequality forces the coefficients `‖⟪f, Φ n⟫‖ ^ 2` to be
summable for every `f`: a family whose coefficient sums diverge has no lower frame bound in this
sense. -/
def IsLowerFrameBound (A : ℝ) (Φ : I → H) : Prop :=
  0 < A ∧
  ∀ f : H,
    A * ‖f‖ ^ 2 ≤ ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2

/-- A lower frame bound is positive. -/
theorem IsLowerFrameBound.pos {A : ℝ} {Φ : I → H}
    (hΦ : IsLowerFrameBound 𝕜 A Φ) :
    0 < A :=
  hΦ.1

/-- The frame-coefficient sum satisfies its specified lower frame bound. -/
theorem IsLowerFrameBound.le {A : ℝ} {Φ : I → H}
    (hΦ : IsLowerFrameBound 𝕜 A Φ) (f : H) :
    A * ‖f‖ ^ 2 ≤ ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 :=
  hΦ.2 f

variable (𝕜) in
/-- A family has a lower frame bound if it admits some specified lower frame bound. -/
def HasLowerFrameBound (Φ : I → H) : Prop :=
  ∃ A : ℝ, IsLowerFrameBound 𝕜 A Φ

/-- A family with a lower frame bound densely spans the Hilbert space. -/
theorem HasLowerFrameBound.topologicalClosure_span_eq_top [CompleteSpace H]
    {Φ : I → H} (hΦ : HasLowerFrameBound 𝕜 Φ) :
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
theorem IsLowerFrameBound.hasLowerFrameBound {B : ℝ} {Φ : I → H}
    (hΦ : IsLowerFrameBound 𝕜 B Φ) :
    HasLowerFrameBound 𝕜 Φ :=
  ⟨B, hΦ⟩

variable (𝕜) in
/-- Every vector has square-summable analysis coefficients. -/
def HasSquareSummableCoefficients (Φ : I → H) : Prop :=
  ∀ f : H, Summable (fun n : I ↦ ‖⟪f, Φ n⟫_𝕜‖ ^ 2)

/-- The analysis operator of a family with square summable coefficients, as a linear map into
`ℓ²`. -/
def analysisOperator {Φ : I → H}
    (hΦ : HasSquareSummableCoefficients 𝕜 Φ) : H →ₗ[𝕜] lp (fun _ : I ↦ 𝕜) 2 where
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
    (hΦ : HasSquareSummableCoefficients 𝕜 Φ) (f : H) (n : I) :
    𝓣 hΦ f n = ⟪Φ n, f⟫_𝕜 :=
  rfl

/-- The squared norm of the analysis coefficients is the sum of their squared magnitudes. -/
theorem norm_analysisOperator_sq_eq_tsum {Φ : I → H}
    (hΦ : HasSquareSummableCoefficients 𝕜 Φ) (f : H) :
    ‖𝓣 hΦ f‖ ^ 2 = ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 := by
  simpa [norm_inner_symm] using lp.norm_rpow_eq_tsum (by norm_num) (𝓣 hΦ f)

/-- A lower frame bound `A` bounds the analysis operator from below by `√A`. -/
theorem IsLowerFrameBound.sqrt_mul_norm_le_norm_analysisOperator {A : ℝ} {Φ : I → H}
    (hA : IsLowerFrameBound 𝕜 A Φ)
    (hΦ : HasSquareSummableCoefficients 𝕜 Φ) (f : H) :
    Real.sqrt A * ‖f‖ ≤ ‖𝓣 hΦ f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (𝓣 hΦ f)), ← Real.sqrt_sq (norm_nonneg f),
    ← Real.sqrt_mul hA.pos.le]
  exact Real.sqrt_le_sqrt ((hA.le f).trans_eq (norm_analysisOperator_sq_eq_tsum hΦ f).symm)

-- Note: The summability of the frame coefficients is part of the definition, because `∑'` is
--       zero for families that are not summable, so the inequality alone would also hold when
--       the sum diverges.
variable (𝕜) in
/-- `B` is an upper frame bound for a family of vectors. -/
def IsUpperFrameBound (B : ℝ) (Φ : I → H) : Prop :=
  0 < B ∧
  (HasSquareSummableCoefficients 𝕜 Φ) ∧
  ∀ f : H,
    ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2

/-- An upper frame bound is positive. -/
theorem IsUpperFrameBound.pos {B : ℝ} {Φ : I → H}
    (hΦ : IsUpperFrameBound 𝕜 B Φ) :
    0 < B :=
  hΦ.1

/-- The squared frame coefficients are summable when an upper frame bound exists. -/
theorem IsUpperFrameBound.summable {B : ℝ} {Φ : I → H}
    (hΦ : IsUpperFrameBound 𝕜 B Φ) (f : H) :
    Summable (fun n : I ↦ ‖⟪f, Φ n⟫_𝕜‖ ^ 2) :=
  hΦ.2.1 f

/-- The frame-coefficient sum satisfies its specified upper frame bound. -/
theorem IsUpperFrameBound.le {B : ℝ} {Φ : I → H}
    (hΦ : IsUpperFrameBound 𝕜 B Φ) (f : H) :
    ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2 :=
  hΦ.2.2 f

/-- An upper frame bound `B` bounds the analysis operator by `√B`. -/
theorem IsUpperFrameBound.norm_analysisOperator_le {B : ℝ} {Φ : I → H}
    (hΦ : IsUpperFrameBound 𝕜 B Φ) (f : H) :
    ‖𝓣 hΦ.summable f‖ ≤ Real.sqrt B * ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul hΦ.pos.le]
  exact Real.sqrt_le_sqrt ((norm_analysisOperator_sq_eq_tsum hΦ.summable f).trans_le (hΦ.le f))

variable (𝕜) in
/-- A family has an upper frame bound if it admits some specified upper frame bound.
Equivalently, it is a Bessel sequence. -/
def HasUpperFrameBound (Φ : I → H) : Prop :=
  ∃ B : ℝ, IsUpperFrameBound 𝕜 B Φ

/-- A specified upper frame bound witnesses that the family has an upper frame bound. -/
theorem IsUpperFrameBound.hasUpperFrameBound {B : ℝ} {Φ : I → H}
    (hΦ : IsUpperFrameBound 𝕜 B Φ) :
    HasUpperFrameBound 𝕜 Φ :=
  ⟨B, hΦ⟩

/-- A family with an upper frame bound has square-summable analysis coefficients. -/
theorem HasUpperFrameBound.summable {Φ : I → H}
    (hΦ : HasUpperFrameBound 𝕜 Φ) :
    HasSquareSummableCoefficients 𝕜 Φ := by
  obtain ⟨B, hB⟩ := hΦ
  exact hB.2.1

variable (𝕜) in
/-- A family of vectors satisfies the frame inequalities with bounds `A` and `B`, where `A ≤ B`. -/
def IsFrameWithBounds (A B : ℝ) (Φ : I → H) : Prop :=
  A ≤ B ∧
  IsLowerFrameBound 𝕜 A Φ ∧
  IsUpperFrameBound 𝕜 B Φ

/-- A family with specified frame bounds has the specified upper frame bound. -/
theorem IsFrameWithBounds.isUpperFrameBound {A B : ℝ} {Φ : I → H}
    (hΦ : IsFrameWithBounds 𝕜 A B Φ) :
    IsUpperFrameBound 𝕜 B Φ :=
  hΦ.2.2

/-- A family with specified frame bounds has the specified lower frame bound. -/
theorem IsFrameWithBounds.isLowerFrameBound {A B : ℝ} {Φ : I → H}
    (hΦ : IsFrameWithBounds 𝕜 A B Φ) :
    IsLowerFrameBound 𝕜 A Φ :=
  hΦ.2.1

/-- A family with specified frame bounds has an upper frame bound. -/
theorem IsFrameWithBounds.hasUpperFrameBound {A B : ℝ} {Φ : I → H}
    (hΦ : IsFrameWithBounds 𝕜 A B Φ) :
    HasUpperFrameBound 𝕜 Φ :=
  hΦ.2.2.hasUpperFrameBound

/-- A family with specified frame bounds has a lower frame bound. -/
theorem IsFrameWithBounds.hasLowerFrameBound {A B : ℝ} {Φ : I → H}
    (hΦ : IsFrameWithBounds 𝕜 A B Φ) :
    HasLowerFrameBound 𝕜 Φ :=
  hΦ.2.1.hasLowerFrameBound

variable (𝕜) in
/-- A family of vectors is a frame if it admits positive lower and upper frame bounds. -/
def IsFrame (Φ : I → H) : Prop :=
  ∃ A B : ℝ, IsFrameWithBounds 𝕜 A B Φ

/-- A frame has a lower frame bound. -/
theorem IsFrame.hasLowerFrameBound {Φ : I → H}
    (hΦ : IsFrame 𝕜 Φ) :
    HasLowerFrameBound 𝕜 Φ := by
  obtain ⟨_, _, hAB⟩ := hΦ
  exact hAB.hasLowerFrameBound

/-- A frame has an upper frame bound. -/
theorem IsFrame.hasUpperFrameBound {Φ : I → H}
    (hΦ : IsFrame 𝕜 Φ) :
    HasUpperFrameBound 𝕜 Φ := by
  obtain ⟨_, _, hAB⟩ := hΦ
  exact hAB.hasUpperFrameBound

/-- The vectors of a frame densely span the Hilbert space. -/
theorem IsFrame.topologicalClosure_span_eq_top [CompleteSpace H] {Φ : I → H}
    (hΦ : IsFrame 𝕜 Φ) :
    Submodule.topologicalClosure (Submodule.span 𝕜 (Set.range Φ)) = ⊤ :=
  hΦ.hasLowerFrameBound.topologicalClosure_span_eq_top

variable (𝕜) in
/-- A family is a tight frame if it has equal lower and upper frame bounds. -/
def IsTightFrame (Φ : I → H) : Prop :=
  ∃ A : ℝ, IsFrameWithBounds 𝕜 A A Φ

variable (𝕜) in
/-- A family is a Parseval frame if both of its frame bounds are one. -/
def IsParsevalFrame (Φ : I → H) : Prop :=
  IsFrameWithBounds 𝕜 1 1 Φ

end PhaseRetrieval
