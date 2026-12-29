module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
Local sheaf model for holomorphic sections of a trivial vector bundle on an
open subset of a complex normed space: sections are functions on the open set
that have a holomorphic extension to an ambient neighbourhood, restrictions
are linear, and sections glue across two open sets with the cocycle condition.
This supplies the local Plan B foundation before introducing holomorphic
transition matrices and nontrivial bundles.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A function on `U` admits a holomorphic extension to an ambient
neighbourhood of `U`. -/
def IsHolomorphicFunction (U : Set E) (f : U → F) : Prop :=
  ∃ Fext : E → F, DifferentiableOn ℂ Fext U ∧ ∀ x : U, Fext x.1 = f x

/-- Holomorphic sections of the trivial `F`-bundle over `U`, as a complex
submodule of functions `U → F`. -/
def holomorphicSections (U : Set E) : Submodule ℂ (U → F) where
  carrier := {f | IsHolomorphicFunction U f}
  add_mem' := by
    rintro f g ⟨F, hF, hFe⟩ ⟨G, hG, hGe⟩
    refine ⟨F + G, hF.add hG, ?_⟩
    intro x
    simp [hFe x, hGe x]
  zero_mem' := by
    refine ⟨0, differentiableOn_const 0, ?_⟩
    intro x
    rfl
  smul_mem' := by
    rintro c f ⟨F, hF, hFe⟩
    refine ⟨c • F, hF.const_smul c, ?_⟩
    intro x
    simp [hFe x]

/-- Restriction of holomorphic sections to a subset. -/
def holomorphicRestrict {U V : Set E} (hVU : V ⊆ U) :
    holomorphicSections (F := F) U →ₗ[ℂ] holomorphicSections (F := F) V where
  toFun f :=
    ⟨fun x : V => f.1 ⟨x.1, hVU x.2⟩,
      by
        rcases f.2 with ⟨Fext, hF, hFe⟩
        exact ⟨Fext, hF.mono hVU, fun x => hFe ⟨x.1, hVU x.2⟩⟩⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    funext x
    rfl
  map_smul' := by
    intro c f
    apply Subtype.ext
    funext x
    rfl

@[simp] theorem holomorphicRestrict_apply {U V : Set E} (hVU : V ⊆ U)
    (f : holomorphicSections (F := F) U) (x : V) :
    (holomorphicRestrict hVU f).1 x = f.1 ⟨x.1, hVU x.2⟩ := rfl

/-- A chosen ambient extension of a local holomorphic section. -/
noncomputable def holomorphicExtension (U : Set E)
    (s : holomorphicSections (F := F) U) : E → F :=
  Classical.choose s.2

theorem holomorphicExtension_spec (U : Set E) (s : holomorphicSections (F := F) U) :
    DifferentiableOn ℂ (holomorphicExtension U s) U ∧
      ∀ x : U, holomorphicExtension U s x.1 = s.1 x :=
  Classical.choose_spec s.2

/-- Glue two holomorphic sections on open sets when they agree on the overlap. -/
noncomputable def holomorphicGlue {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (s : holomorphicSections (F := F) U) (t : holomorphicSections (F := F) V)
    (hst : ∀ x : (U ∩ V : Set E), s.1 ⟨x.1, x.2.1⟩ = t.1 ⟨x.1, x.2.2⟩) :
    holomorphicSections (F := F) (U ∪ V) := by
  classical
  let Sext := holomorphicExtension U s
  let Text := holomorphicExtension V t
  have hS : DifferentiableOn ℂ Sext U := (holomorphicExtension_spec U s).1
  have hT : DifferentiableOn ℂ Text V := (holomorphicExtension_spec V t).1
  have hSe : ∀ x : U, Sext x.1 = s.1 x := (holomorphicExtension_spec U s).2
  have hTe : ∀ x : V, Text x.1 = t.1 x := (holomorphicExtension_spec V t).2
  let H : E → F := fun x => if x ∈ U then Sext x else Text x
  have hdiff : DifferentiableOn ℂ H (U ∪ V) := by
    intro x hx
    have hx_at : DifferentiableAt ℂ H x := by
      by_cases hxU : x ∈ U
      · have hseq : H =ᶠ[𝓝 x] Sext := by
          filter_upwards [hU.mem_nhds hxU] with y hy
          simp [H, hy]
        have hSx : DifferentiableAt ℂ Sext x :=
          (hS x hxU).differentiableAt (hU.mem_nhds hxU)
        exact hSx.congr_of_eventuallyEq hseq
      · have hxV : x ∈ V := by
          rcases hx with hxU' | hxV
          · exact (hxU hxU').elim
          · exact hxV
        have hseq : H =ᶠ[𝓝 x] Text := by
          filter_upwards [hV.mem_nhds hxV] with y hy
          by_cases hyU : y ∈ U
          · have hmem : y ∈ U ∩ V := ⟨hyU, hy⟩
            have hsy : s.1 ⟨y, hyU⟩ = t.1 ⟨y, hy⟩ := hst ⟨y, hmem⟩
            have heq : Sext y = Text y := by
              rw [hSe ⟨y, hyU⟩, hTe ⟨y, hy⟩]
              exact hsy
            simp [H, hyU, heq]
          · simp [H, hyU]
        have hTx : DifferentiableAt ℂ Text x :=
          (hT x hxV).differentiableAt (hV.mem_nhds hxV)
        exact hTx.congr_of_eventuallyEq hseq
    exact hx_at.differentiableWithinAt
  exact ⟨fun z : (U ∪ V : Set E) => H z.1, ⟨H, hdiff, fun z => rfl⟩⟩

theorem holomorphicGlue_apply_of_mem_left {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (s : holomorphicSections (F := F) U) (t : holomorphicSections (F := F) V)
    (hst : ∀ x : (U ∩ V : Set E), s.1 ⟨x.1, x.2.1⟩ = t.1 ⟨x.1, x.2.2⟩)
    {x : E} (hx : x ∈ U) :
    (holomorphicGlue hU hV s t hst).1 ⟨x, Set.mem_union_left V hx⟩ = s.1 ⟨x, hx⟩ := by
  classical
  change (if x ∈ U then holomorphicExtension U s x else holomorphicExtension V t x) = s.1 ⟨x, hx⟩
  simp [hx]
  exact (holomorphicExtension_spec U s).2 ⟨x, hx⟩

theorem holomorphicGlue_apply_of_mem_right {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (s : holomorphicSections (F := F) U) (t : holomorphicSections (F := F) V)
    (hst : ∀ x : (U ∩ V : Set E), s.1 ⟨x.1, x.2.1⟩ = t.1 ⟨x.1, x.2.2⟩)
    {x : E} (hx : x ∈ V) :
    (holomorphicGlue hU hV s t hst).1 ⟨x, Set.mem_union_right U hx⟩ = t.1 ⟨x, hx⟩ := by
  classical
  change (if x ∈ U then holomorphicExtension U s x else holomorphicExtension V t x) = t.1 ⟨x, hx⟩
  by_cases hxU : x ∈ U
  · simp [hxU]
    have hmem : x ∈ U ∩ V := ⟨hxU, hx⟩
    have hsy : s.1 ⟨x, hxU⟩ = t.1 ⟨x, hx⟩ := hst ⟨x, hmem⟩
    rw [← hsy]
    exact (holomorphicExtension_spec U s).2 ⟨x, hxU⟩
  · simp [hxU]
    exact (holomorphicExtension_spec V t).2 ⟨x, hx⟩

/-- Uniqueness part of the sheaf gluing property on an open cover. -/
theorem eq_holomorphicGlue_on {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (s : holomorphicSections (F := F) U) (t : holomorphicSections (F := F) V)
    (hst : ∀ x : (U ∩ V : Set E), s.1 ⟨x.1, x.2.1⟩ = t.1 ⟨x.1, x.2.2⟩)
    (w : holomorphicSections (F := F) (U ∪ V))
    (hwU : ∀ x : U, w.1 ⟨x.1, Set.mem_union_left V x.2⟩ = s.1 x)
    (hwV : ∀ x : V, w.1 ⟨x.1, Set.mem_union_right U x.2⟩ = t.1 x) :
    ∀ z : (U ∪ V : Set E),
      w.1 z = (holomorphicGlue hU hV s t hst).1 z := by
  intro z
  rcases z.2 with hzU | hzV
  · rw [hwU ⟨z.1, hzU⟩]
    exact (holomorphicGlue_apply_of_mem_left hU hV s t hst hzU).symm
  · rw [hwV ⟨z.1, hzV⟩]
    exact (holomorphicGlue_apply_of_mem_right hU hV s t hst hzV).symm

/-- Multiplication by a holomorphic nowhere-zero function `g` on `U` defines a
linear automorphism of the holomorphic sections of a trivial holomorphic line.
This is the local change-of-frame action on sections. -/
noncomputable def lineFrameChange {U : Set E} (g : E → ℂ)
    (hg : DifferentiableOn ℂ g U) (hunit : ∀ x ∈ U, g x ≠ 0) :
    holomorphicSections (F := ℂ) U ≃ₗ[ℂ] holomorphicSections (F := ℂ) U := by
  let gInv : E → ℂ := fun x => (g x)⁻¹
  have hginv : DifferentiableOn ℂ gInv U := hg.inv hunit
  have hunitInv : ∀ x ∈ U, gInv x ≠ 0 := by
    intro x hx
    exact inv_ne_zero (hunit x hx)
  let fwd : holomorphicSections (F := ℂ) U →ₗ[ℂ] holomorphicSections (F := ℂ) U :=
    { toFun := fun f =>
        ⟨fun z : U => g z.1 * f.1 z,
          by
            rcases f.2 with ⟨Fext, hF, hFe⟩
            refine ⟨fun x => g x * Fext x, hg.mul hF, ?_⟩
            intro z
            simp [hFe z]⟩
      map_add' := by
        intro f₁ f₂
        apply Subtype.ext
        funext z
        simp [mul_add]
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext z
        simp [mul_left_comm] }
  let bwd : holomorphicSections (F := ℂ) U →ₗ[ℂ] holomorphicSections (F := ℂ) U :=
    { toFun := fun f =>
        ⟨fun z : U => gInv z.1 * f.1 z,
          by
            rcases f.2 with ⟨Fext, hF, hFe⟩
            refine ⟨fun x => gInv x * Fext x, hginv.mul hF, ?_⟩
            intro z
            simp [hFe z]⟩
      map_add' := by
        intro f₁ f₂
        apply Subtype.ext
        funext z
        simp [mul_add]
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext z
        simp [mul_left_comm] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext z
    simp only [LinearMap.comp_apply, fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_assoc]
    have hz : g z.1 * gInv z.1 = 1 := by
      simp [gInv, mul_inv_cancel₀ (hunit z.1 z.2)]
    rw [hz, one_mul]
    rfl
  · apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext z
    simp only [LinearMap.comp_apply, fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_assoc]
    have hz : gInv z.1 * g z.1 = 1 := by
      simp [gInv, inv_mul_cancel₀ (hunit z.1 z.2)]
    rw [hz, one_mul]
    rfl

@[simp] theorem lineFrameChange_apply {U : Set E} (g : E → ℂ)
    (hg : DifferentiableOn ℂ g U) (hunit : ∀ x ∈ U, g x ≠ 0)
    (f : holomorphicSections (F := ℂ) U) (z : U) :
    (lineFrameChange g hg hunit f).1 z = g z.1 * f.1 z := rfl

@[simp] theorem lineFrameChange_symm_apply {U : Set E} (g : E → ℂ)
    (hg : DifferentiableOn ℂ g U) (hunit : ∀ x ∈ U, g x ≠ 0)
    (f : holomorphicSections (F := ℂ) U) (z : U) :
    ((lineFrameChange g hg hunit).symm f).1 z = (g z.1)⁻¹ * f.1 z := rfl

/-- The cocycle law for composing two rank-one frame changes. -/
theorem lineFrameChange_trans {U : Set E} {g k : E → ℂ}
    (hg : DifferentiableOn ℂ g U) (hk : DifferentiableOn ℂ k U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) (hk0 : ∀ x ∈ U, k x ≠ 0) :
    (lineFrameChange g hg hg0).trans (lineFrameChange k hk hk0) =
      lineFrameChange (fun x => k x * g x) (hk.mul hg) (fun x hx => mul_ne_zero (hk0 x hx) (hg0 x hx)) := by
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  funext z
  simp [LinearEquiv.trans_apply, mul_assoc]


end Mochizuki
