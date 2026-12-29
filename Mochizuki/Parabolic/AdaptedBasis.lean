module

public import Mochizuki.Parabolic.DoubleGrade
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Abel

/-!
Common adapted bases for two flags and the identification of `DoubleGr` with
the span of basis vectors carrying the prescribed pair of weights. This is
the fibre-level content of local abelianness (M06 §3.12, MY 4.8, 4.13, 4.15).
-/

@[expose] public section

namespace Mochizuki

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For a basis, the intersection of the spans of two subsets of basis
vectors is the span of the intersection of the index subsets. -/
theorem basis_span_image_inter (b : Module.Basis ι ℂ V) (s t : Set ι) :
    Submodule.span ℂ (b '' s) ⊓ Submodule.span ℂ (b '' t) =
      Submodule.span ℂ (b '' (s ∩ t)) := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_inf] at hx
    have hs : ↑(b.repr x).support ⊆ s := (Module.Basis.mem_span_image b).mp hx.1
    have ht : ↑(b.repr x).support ⊆ t := (Module.Basis.mem_span_image b).mp hx.2
    exact (Module.Basis.mem_span_image b).mpr fun i hi => ⟨hs hi, ht hi⟩
  · exact le_inf (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right))

/-- Coordinate filtering on finitely supported functions is linear. -/
noncomputable def finsuppFilterLinear (p : ι → Prop) [DecidablePred p] :
    (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ) where
  toFun := Finsupp.filter p
  map_add' := by intro f g; exact Finsupp.filter_add
  map_smul' := by intro c f; exact Finsupp.filter_smul

/-- Projection onto the span of the basis vectors indexed by `p`, in basis
coordinates. -/
noncomputable def basisProj (b : Module.Basis ι ℂ V) (p : ι → Prop) [DecidablePred p] :
    V →ₗ[ℂ] V :=
  (b.repr.symm.toLinearMap).comp ((finsuppFilterLinear p).comp b.repr.toLinearMap)

@[simp] theorem basisProj_repr (b : Module.Basis ι ℂ V) (p : ι → Prop) [DecidablePred p] (x : V) :
    b.repr (basisProj b p x) = Finsupp.filter p (b.repr x) := by
  simp [basisProj, finsuppFilterLinear]

theorem basisProj_mem_span (b : Module.Basis ι ℂ V) (p : ι → Prop) [DecidablePred p] (x : V) :
    basisProj b p x ∈ Submodule.span ℂ (b '' {i | p i}) := by
  apply (Module.Basis.mem_span_image b).mpr
  rw [basisProj_repr, Finsupp.support_filter]
  intro i hi
  exact (Finset.mem_filter.mp hi).2

theorem filter_add_filter_not (p : ι → Prop) [DecidablePred p] (f : ι →₀ ℂ) :
    Finsupp.filter p f + Finsupp.filter (fun i => ¬ p i) f = f := by
  ext i
  by_cases h : p i <;> simp

theorem basisProj_add_filter_not (b : Module.Basis ι ℂ V) (p : ι → Prop) [DecidablePred p] (x : V) :
    basisProj b p x + basisProj b (fun i => ¬ p i) x = x := by
  apply b.repr.injective
  simp only [map_add, basisProj_repr]
  exact filter_add_filter_not p (b.repr x)

theorem basisProj_eq_of_mem_span (b : Module.Basis ι ℂ V) (p : ι → Prop) [DecidablePred p]
    {x : V} (hx : x ∈ Submodule.span ℂ (b '' {i | p i})) :
    basisProj b p x = x := by
  apply b.repr.injective
  rw [basisProj_repr]
  have hsupp : ↑(b.repr x).support ⊆ {i | p i} := (Module.Basis.mem_span_image b).mp hx
  ext i
  simp only [Finsupp.filter_apply]
  by_cases hp : p i
  · simp [hp]
  · have : b.repr x i = 0 := by
      by_contra hne
      exact hp (hsupp (Finsupp.mem_support_iff.mpr hne))
    simp [hp, this]

theorem mem_span_image_of_repr_support_subset (b : Module.Basis ι ℂ V) {x : V} {s : Set ι}
    (h : ↑(b.repr x).support ⊆ s) : x ∈ Submodule.span ℂ (b '' s) :=
  (Module.Basis.mem_span_image b).mpr h

/-- For a basis and two index sets `S`, `T`, the quotient of the span of `S`
by the part of the span of `T` is linearly equivalent to the span of `S \ T`. -/
noncomputable def basis_quotientSpanEquiv_spanDiff
    (b : Module.Basis ι ℂ V) (S T : Set ι) :
    ((Submodule.span ℂ (b '' S)) ⧸
      ((Submodule.span ℂ (b '' T)).comap (Submodule.span ℂ (b '' S)).subtype))
      ≃ₗ[ℂ] Submodule.span ℂ (b '' (S \ T)) := by
  classical
  let N : Submodule ℂ V := Submodule.span ℂ (b '' S)
  let D0 : Submodule ℂ V := Submodule.span ℂ (b '' T)
  let D : Submodule ℂ N := D0.comap N.subtype
  let M : Submodule ℂ V := Submodule.span ℂ (b '' (S \ T))
  let p : ι → Prop := fun i => i ∈ S \ T
  let φV : V →ₗ[ℂ] V := basisProj b p
  have hφmem : ∀ x : N, φV x.1 ∈ M := fun x => basisProj_mem_span b p x.1
  let φ : N →ₗ[ℂ] M := (φV.domRestrict N).codRestrict M hφmem
  have hker : D ≤ LinearMap.ker φ := by
    intro x hx
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change φV x.1 = 0
    apply b.repr.injective
    rw [basisProj_repr]
    have hsupp : ↑(b.repr x.1).support ⊆ T :=
      (Module.Basis.mem_span_image b).mp hx
    ext i
    simp only [Finsupp.filter_apply]
    by_cases hp : p i
    · have hiT : i ∉ T := by
        intro hiT
        exact hp.2 hiT
      have hzero : b.repr x.1 i = 0 := by
        by_contra hne
        exact hiT (hsupp (Finsupp.mem_support_iff.mpr hne))
      simp [hp, hzero]
    · simp [hp]
  let F : (N ⧸ D) →ₗ[ℂ] M := D.liftQ φ hker
  have hMN : M ≤ N := by
    apply Submodule.span_mono
    exact Set.image_mono Set.sdiff_subset
  let G : M →ₗ[ℂ] (N ⧸ D) := D.mkQ.comp (Submodule.inclusion hMN)
  refine
    { toFun := F
      invFun := G
      map_add' := F.map_add
      map_smul' := F.map_smul
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    refine Submodule.Quotient.induction_on D z ?_
    intro x
    change G (φ x) = D.mkQ x
    change D.mkQ (Submodule.inclusion hMN (φ x)) = D.mkQ x
    change Submodule.Quotient.mk (Submodule.inclusion hMN (φ x)) =
      Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    change (φ x : V) - x.1 ∈ D0
    have hxsupp : ↑(b.repr x.1).support ⊆ S :=
      (Module.Basis.mem_span_image b).mp x.2
    have hdecomp : (φ x : V) - x.1 = -(basisProj b (fun i => ¬ p i) x.1) := by
      have hsum := basisProj_add_filter_not b p x.1
      change φV x.1 - x.1 = -basisProj b (fun i => ¬ p i) x.1
      have hA : φV x.1 = x.1 - basisProj b (fun i => ¬ p i) x.1 := by
        rw [eq_sub_iff_add_eq]
        exact hsum
      rw [hA]
      abel
    rw [hdecomp]
    apply D0.neg_mem
    apply mem_span_image_of_repr_support_subset b
    rw [basisProj_repr, Finsupp.support_filter]
    intro i hi
    have hif := Finset.mem_filter.mp hi
    have hiS : i ∈ S := hxsupp hif.1
    have hnp : ¬ p i := hif.2
    have hiT : i ∈ T := by
      by_contra hiT
      exact hnp ⟨hiS, hiT⟩
    exact hiT
  · intro y
    have hGy : G y = D.mkQ (Submodule.inclusion hMN y) := rfl
    rw [hGy]
    change φ (Submodule.inclusion hMN y) = y
    apply Subtype.ext
    change φV (y : V) = (y : V)
    apply basisProj_eq_of_mem_span
    exact y.2

namespace Flag

/-- A basis `b` with weight function `w` is adapted to `F` if every step is
the span of the basis vectors whose weight is at most the level. -/
def IsAdaptedBasis (F : Flag V) (b : Module.Basis ι ℂ V) (w : ι → ℝ) : Prop :=
  ∀ t : ℝ, F.step t = Submodule.span ℂ (b '' {i | w i ≤ t})

theorem lower_eq_span_of_isAdaptedBasis (F : Flag V) (b : Module.Basis ι ℂ V) (w : ι → ℝ)
    (h : F.IsAdaptedBasis b w) (t : ℝ) :
    F.lower t = Submodule.span ℂ (b '' {i | w i < t}) := by
  refine le_antisymm ?_ ?_
  · rw [Flag.lower]
    refine iSup_le fun u => iSup_le fun hu => ?_
    rw [h u]
    exact Submodule.span_mono (Set.image_mono fun i hi => lt_of_le_of_lt hi hu)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hmem : b i ∈ F.step (w i) := by
      rw [h (w i)]
      exact (Module.Basis.self_mem_span_image b).mpr (by simp)
    exact F.le_lower hi hmem

/-- A two-step flag with jump from `⊥` to `span s` at `0` and to `⊤` at
`a > 0` is adapted to any basis, with weights `0` on `s` and `a` outside `s`. -/
theorem twoStep_isAdaptedBasis (b : Module.Basis ι ℂ V) (s : Set ι) [DecidablePred (· ∈ s)]
    {a : ℝ} (ha : 0 < a) :
    (Flag.twoStep (Submodule.span ℂ (b '' s)) a ha).IsAdaptedBasis b
      (fun i => if i ∈ s then 0 else a) := by
  intro t
  by_cases ht0 : t < 0
  · have hstep : (Flag.twoStep (Submodule.span ℂ (b '' s)) a ha).step t = ⊥ := by
      simp [Flag.twoStep, ht0]
    rw [hstep]
    have hnot0 : ¬ (0 : ℝ) ≤ t := by linarith
    have hnota : ¬ a ≤ t := by linarith
    have hset : {i | (if i ∈ s then (0 : ℝ) else a) ≤ t} = ∅ := by
      ext i
      by_cases hi : i ∈ s <;> simp [hi, hnot0, hnota]
    rw [hset, Set.image_empty, Submodule.span_empty]
  · by_cases hta : t < a
    · have hstep : (Flag.twoStep (Submodule.span ℂ (b '' s)) a ha).step t =
          Submodule.span ℂ (b '' s) := by
        simp [Flag.twoStep, ht0, hta]
      rw [hstep]
      have h0 : (0 : ℝ) ≤ t := by linarith
      have hna : ¬ a ≤ t := by linarith
      have hset : {i | (if i ∈ s then (0 : ℝ) else a) ≤ t} = s := by
        ext i
        by_cases hi : i ∈ s <;> simp [hi, h0, hna]
      rw [hset]
    · have hstep : (Flag.twoStep (Submodule.span ℂ (b '' s)) a ha).step t = ⊤ := by
        simp [Flag.twoStep, ht0, hta]
      rw [hstep]
      have h0 : (0 : ℝ) ≤ t := by linarith
      have hta' : a ≤ t := by linarith
      have hset : {i | (if i ∈ s then (0 : ℝ) else a) ≤ t} = Set.univ := by
        ext i
        by_cases hi : i ∈ s <;> simp [hi, h0, hta']
      rw [hset, Set.image_univ, Module.Basis.span_eq]

theorem doubleStep_eq_span_of_isAdaptedBasis (F G : Flag V) (b : Module.Basis ι ℂ V)
    (w₁ w₂ : ι → ℝ) (hF : F.IsAdaptedBasis b w₁) (hG : G.IsAdaptedBasis b w₂)
    (a c : ℝ) :
    F.doubleStep G a c =
      Submodule.span ℂ (b '' {i | w₁ i ≤ a ∧ w₂ i ≤ c}) := by
  rw [doubleStep, hF a, hG c, basis_span_image_inter]
  have hset : ({i | w₁ i ≤ a} ∩ {i | w₂ i ≤ c}) =
      {i | w₁ i ≤ a ∧ w₂ i ≤ c} := by
    ext i
    simp
  rw [hset]

theorem doubleLower_eq_span_of_isAdaptedBasis (F G : Flag V) (b : Module.Basis ι ℂ V)
    (w₁ w₂ : ι → ℝ) (hF : F.IsAdaptedBasis b w₁) (hG : G.IsAdaptedBasis b w₂)
    (a c : ℝ) :
    F.doubleLower G a c =
      Submodule.span ℂ (b '' {i |
        (w₁ i < a ∧ w₂ i ≤ c) ∨ (w₁ i ≤ a ∧ w₂ i < c)}) := by
  rw [doubleLower, Flag.lower_eq_span_of_isAdaptedBasis F b w₁ hF a,
    hF a, Flag.lower_eq_span_of_isAdaptedBasis G b w₂ hG c, hG c]
  rw [basis_span_image_inter, basis_span_image_inter, ← Submodule.span_union]
  congr 1
  rw [← Set.image_union]
  congr 1

/-- The double graded piece at the pair `(a,c)` of a common adapted basis is
identified with the span of basis vectors whose two weights are exactly
`(a,c)`. -/
noncomputable def doubleGrEquivSpanExact (F G : Flag V) (b : Module.Basis ι ℂ V)
    (w₁ w₂ : ι → ℝ) (hF : F.IsAdaptedBasis b w₁) (hG : G.IsAdaptedBasis b w₂)
    (a c : ℝ) :
    F.DoubleGr G a c ≃ₗ[ℂ]
      Submodule.span ℂ (b '' {i | w₁ i = a ∧ w₂ i = c}) := by
  let S : Set ι := {i | w₁ i ≤ a ∧ w₂ i ≤ c}
  let T : Set ι := {i | (w₁ i < a ∧ w₂ i ≤ c) ∨ (w₁ i ≤ a ∧ w₂ i < c)}
  have hS := F.doubleStep_eq_span_of_isAdaptedBasis G b w₁ w₂ hF hG a c
  have hT := F.doubleLower_eq_span_of_isAdaptedBasis G b w₁ w₂ hF hG a c
  have hset : S \ T = {i | w₁ i = a ∧ w₂ i = c} := by
    ext i
    constructor
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      constructor
      · by_contra hne
        have : w₁ i < a := lt_of_le_of_ne h1 hne
        exact hnot (Or.inl ⟨this, h2⟩)
      · by_contra hne
        have : w₂ i < c := lt_of_le_of_ne h2 hne
        exact hnot (Or.inr ⟨h1, this⟩)
    · rintro ⟨h1, h2⟩
      refine ⟨⟨le_of_eq h1, le_of_eq h2⟩, ?_⟩
      rintro (⟨hlt, _⟩ | ⟨_, hlt⟩)
      · rw [h1] at hlt
        exact (lt_irrefl a hlt)
      · rw [h2] at hlt
        exact (lt_irrefl c hlt)
  -- Transport the general basis quotient lemma across the two identifications.
  let e₁ : F.DoubleGr G a c ≃ₗ[ℂ]
      ((Submodule.span ℂ (b '' S)) ⧸
        ((Submodule.span ℂ (b '' T)).comap (Submodule.span ℂ (b '' S)).subtype)) :=
    quotEquivOfEqSubmodule hS hT
  let e₂ : Submodule.span ℂ (b '' (S \ T)) ≃ₗ[ℂ]
      Submodule.span ℂ (b '' {i | w₁ i = a ∧ w₂ i = c}) :=
    LinearEquiv.ofEq _ _ (by rw [hset])
  exact e₁.trans ((basis_quotientSpanEquiv_spanDiff b S T).trans e₂)

/-- In a common adapted basis, the double-rank is the dimension of the span
of the basis vectors with the exact pair of weights. -/
theorem doubleRank_eq_finrank_adapted (F G : Flag V) (b : Module.Basis ι ℂ V)
    (w₁ w₂ : ι → ℝ) (hF : F.IsAdaptedBasis b w₁) (hG : G.IsAdaptedBasis b w₂)
    (a c : ℝ) :
    Module.finrank ℂ (F.DoubleGr G a c) =
      Module.finrank ℂ
        (Submodule.span ℂ (b '' {i | w₁ i = a ∧ w₂ i = c})) :=
  LinearEquiv.finrank_eq (doubleGrEquivSpanExact F G b w₁ w₂ hF hG a c)

end Flag

end Mochizuki
