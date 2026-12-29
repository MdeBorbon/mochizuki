module

public import Mochizuki.Parabolic.AdaptedBasis
public import Mathlib.LinearAlgebra.Span.Basic

/-!
Finite-family generalization of `DoubleGr` on a stratum: a multi-graded piece
associated to any family of flags and a weight vector. In a common adapted
basis it is identified with the span of basis vectors carrying exactly the
prescribed multiweight.
-/

@[expose] public section

namespace Mochizuki

variable {ι : Type*} {J : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Flag

/-- Intersection of all steps at the multiweight `a`. -/
def multiStep (Fs : J → Flag V) (a : J → ℝ) : Submodule ℂ V :=
  ⨅ j : J, (Fs j).step (a j)

/-- Intersection of all steps except the `j`-th. -/
def multiOtherStep (Fs : J → Flag V) (a : J → ℝ) (j : J) : Submodule ℂ V :=
  ⨅ k : {k : J // k ≠ j}, (Fs k.1).step (a k.1)

/-- The `j`-th contribution to the multi-grade denominator. -/
def multiPieceLower (Fs : J → Flag V) (a : J → ℝ) (j : J) : Submodule ℂ V :=
  (Fs j).lower (a j) ⊓ multiOtherStep Fs a j

/-- Sum of the strict lower contributions over all coordinates. -/
def multiLower (Fs : J → Flag V) (a : J → ℝ) : Submodule ℂ V :=
  ⨆ j : J, multiPieceLower Fs a j

/-- The multi-graded piece at `a`. -/
abbrev MultiGr (Fs : J → Flag V) (a : J → ℝ) :=
  (multiStep Fs a) ⧸ ((multiLower Fs a).comap (multiStep Fs a).subtype)

/-- Canonical quotient map onto `MultiGr`. -/
def multiGrMk (Fs : J → Flag V) (a : J → ℝ) :
    multiStep Fs a →ₗ[ℂ] MultiGr Fs a :=
  ((multiLower Fs a).comap (multiStep Fs a).subtype).mkQ

theorem multiStep_eq_span_of_isAdaptedBasis (Fs : J → Flag V) (b : Module.Basis ι ℂ V)
    (φ : J → ι → ℝ) (h : ∀ j, (Fs j).IsAdaptedBasis b (φ j)) (a : J → ℝ) :
    multiStep Fs a = Submodule.span ℂ (b '' {i | ∀ j : J, φ j i ≤ a j}) := by
  apply le_antisymm
  · intro x hx
    rw [multiStep, Submodule.mem_iInf] at hx
    apply (Module.Basis.mem_span_image b).mpr
    intro i hi j
    have hxj : x ∈ Submodule.span ℂ (b '' {i | φ j i ≤ a j}) := by
      have := hx j
      rwa [h j] at this
    exact (Module.Basis.mem_span_image b).mp hxj hi
  · apply le_iInf
    intro j
    rw [h j]
    apply Submodule.span_mono
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hi j, rfl⟩

theorem multiOtherStep_eq_span_of_isAdaptedBasis (Fs : J → Flag V) (b : Module.Basis ι ℂ V)
    (φ : J → ι → ℝ) (h : ∀ j, (Fs j).IsAdaptedBasis b (φ j)) (a : J → ℝ) (j : J) :
    multiOtherStep Fs a j =
      Submodule.span ℂ (b '' {i | ∀ k : {k : J // k ≠ j}, φ k.1 i ≤ a k.1}) := by
  apply le_antisymm
  · intro x hx
    rw [multiOtherStep, Submodule.mem_iInf] at hx
    apply (Module.Basis.mem_span_image b).mpr
    intro i hi k
    have hxk : x ∈ Submodule.span ℂ (b '' {i | φ k.1 i ≤ a k.1}) := by
      have := hx k
      rwa [h k.1] at this
    exact (Module.Basis.mem_span_image b).mp hxk hi
  · apply le_iInf
    intro k
    rw [h k.1]
    apply Submodule.span_mono
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hi k, rfl⟩

theorem multiPieceLower_eq_span_of_isAdaptedBasis (Fs : J → Flag V)
    (b : Module.Basis ι ℂ V) (φ : J → ι → ℝ)
    (h : ∀ j, (Fs j).IsAdaptedBasis b (φ j)) (a : J → ℝ) (j : J) :
    multiPieceLower Fs a j =
      Submodule.span ℂ (b '' {i | φ j i < a j ∧
        ∀ k : {k : J // k ≠ j}, φ k.1 i ≤ a k.1}) := by
  rw [multiPieceLower, Flag.lower_eq_span_of_isAdaptedBasis (Fs j) b (φ j) (h j) (a j),
    multiOtherStep_eq_span_of_isAdaptedBasis Fs b φ h a j, basis_span_image_inter]
  congr 1

theorem multiLower_eq_span_of_isAdaptedBasis (Fs : J → Flag V) (b : Module.Basis ι ℂ V)
    (φ : J → ι → ℝ) (h : ∀ j, (Fs j).IsAdaptedBasis b (φ j)) (a : J → ℝ) :
    multiLower Fs a =
      Submodule.span ℂ (b '' ⋃ j : J,
        {i | φ j i < a j ∧ ∀ k : {k : J // k ≠ j}, φ k.1 i ≤ a k.1}) := by
  unfold multiLower
  simp_rw [multiPieceLower_eq_span_of_isAdaptedBasis Fs b φ h a]
  rw [Submodule.iSup_span, Set.image_iUnion]

/-- In a common adapted basis, the multi-graded piece is the span of basis
vectors whose multiweight equals `a` exactly. -/
noncomputable def multiGrEquivSpanExact (Fs : J → Flag V) (b : Module.Basis ι ℂ V)
    (φ : J → ι → ℝ) (h : ∀ j, (Fs j).IsAdaptedBasis b (φ j)) (a : J → ℝ) :
    MultiGr Fs a ≃ₗ[ℂ] Submodule.span ℂ (b '' {i | ∀ j : J, φ j i = a j}) := by
  classical
  let S : Set ι := {i | ∀ j : J, φ j i ≤ a j}
  let T : Set ι := ⋃ j : J,
    {i | φ j i < a j ∧ ∀ k : {k : J // k ≠ j}, φ k.1 i ≤ a k.1}
  have hS := multiStep_eq_span_of_isAdaptedBasis Fs b φ h a
  have hT := multiLower_eq_span_of_isAdaptedBasis Fs b φ h a
  have hset : S \ T = {i | ∀ j : J, φ j i = a j} := by
    ext i
    constructor
    · rintro ⟨hiS, hiT⟩ j
      have hle : φ j i ≤ a j := hiS j
      have hother : ∀ k : {k : J // k ≠ j}, φ k.1 i ≤ a k.1 :=
        fun k => hiS k.1
      have hnot : ¬ (φ j i < a j ∧ ∀ k : {k : J // k ≠ j}, φ k.1 i ≤ a k.1) := by
        intro hj
        exact hiT (Set.mem_iUnion.mpr ⟨j, hj⟩)
      exact le_antisymm hle (le_of_not_gt (fun hlt => hnot ⟨hlt, hother⟩))
    · intro hi
      have hiS : i ∈ S := fun j => le_of_eq (hi j)
      have hiT : i ∉ T := by
        intro hmem
        rcases Set.mem_iUnion.mp hmem with ⟨j, hjlt, -⟩
        have hEq := hi j
        exact (lt_irrefl (a j)) (by simp [hEq] at hjlt)
      exact ⟨hiS, hiT⟩
  let e₁ : MultiGr Fs a ≃ₗ[ℂ]
      ((Submodule.span ℂ (b '' S)) ⧸
        ((Submodule.span ℂ (b '' T)).comap (Submodule.span ℂ (b '' S)).subtype)) :=
    quotEquivOfEqSubmodule hS hT
  let e₂ : Submodule.span ℂ (b '' (S \ T)) ≃ₗ[ℂ]
      Submodule.span ℂ (b '' {i | ∀ j : J, φ j i = a j}) :=
    LinearEquiv.ofEq _ _ (by rw [hset])
  exact e₁.trans ((basis_quotientSpanEquiv_spanDiff b S T).trans e₂)

/-- The multi-graded rank in a common adapted basis. -/
theorem multiRank_eq_finrank_adapted (Fs : J → Flag V) (b : Module.Basis ι ℂ V)
    (φ : J → ι → ℝ) (h : ∀ j, (Fs j).IsAdaptedBasis b (φ j)) (a : J → ℝ) :
    Module.finrank ℂ (MultiGr Fs a) =
      Module.finrank ℂ (Submodule.span ℂ (b '' {i | ∀ j : J, φ j i = a j})) :=
  LinearEquiv.finrank_eq (multiGrEquivSpanExact Fs b φ h a)

end Flag

end Mochizuki
