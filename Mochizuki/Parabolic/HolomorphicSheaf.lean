module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
Local sheaf model for holomorphic sections of a trivial vector bundle on an
open subset of a complex normed space: the carrier is a submodule of all
functions, restrictions are linear, and sections glue across two open sets
with the cocycle condition. This supplies the local Plan B foundation before
introducing holomorphic transition matrices and nontrivial bundles.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Holomorphic sections of the trivial `F`-bundle over `U`, as a complex
submodule of all functions `E → F`. -/
def holomorphicSections (U : Set E) : Submodule ℂ (E → F) where
  carrier := {f | DifferentiableOn ℂ f U}
  add_mem' := by
    intro f g hf hg
    exact hf.add hg
  zero_mem' := differentiableOn_const 0
  smul_mem' := by
    intro c f hf
    exact hf.const_smul c

/-- Restriction of holomorphic sections to a subset. -/
def holomorphicRestrict {U V : Set E} (hVU : V ⊆ U) :
    holomorphicSections (F := F) U →ₗ[ℂ] holomorphicSections (F := F) V where
  toFun f := ⟨f.1, f.2.mono hVU⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    rfl
  map_smul' := by
    intro c f
    apply Subtype.ext
    rfl

@[simp] theorem holomorphicRestrict_apply {U V : Set E} (hVU : V ⊆ U)
    (f : holomorphicSections (F := F) U) (x : E) :
    (holomorphicRestrict hVU f).1 x = f.1 x := rfl

/-- Glue two holomorphic sections on open sets when they agree on the overlap. -/
noncomputable def holomorphicGlue {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (s : holomorphicSections (F := F) U) (t : holomorphicSections (F := F) V)
    (hst : ∀ x ∈ U ∩ V, s.1 x = t.1 x) :
    holomorphicSections (F := F) (U ∪ V) := by
  classical
  refine ⟨fun x => if x ∈ U then s.1 x else t.1 x, ?_⟩
  intro x hx
  have hdiff : DifferentiableAt ℂ (fun y : E => if y ∈ U then s.1 y else t.1 y) x := by
    by_cases hxU : x ∈ U
    · have hseq : (fun y : E => if y ∈ U then s.1 y else t.1 y) =ᶠ[𝓝 x] s.1 := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        simp [hy]
      have hs : DifferentiableAt ℂ s.1 x :=
        (s.2 x hxU).differentiableAt (hU.mem_nhds hxU)
      exact hs.congr_of_eventuallyEq hseq
    · have hxV : x ∈ V := by
        rcases hx with hxU' | hxV
        · exact (hxU hxU').elim
        · exact hxV
      have hseq : (fun y : E => if y ∈ U then s.1 y else t.1 y) =ᶠ[𝓝 x] t.1 := by
        filter_upwards [hV.mem_nhds hxV] with y hy
        by_cases hyU : y ∈ U
        · simp [hyU, hst y ⟨hyU, hy⟩]
        · simp [hyU]
      have ht : DifferentiableAt ℂ t.1 x :=
        (t.2 x hxV).differentiableAt (hV.mem_nhds hxV)
      exact ht.congr_of_eventuallyEq hseq
  exact hdiff.differentiableWithinAt

theorem holomorphicGlue_eq_left_on {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (s : holomorphicSections (F := F) U) (t : holomorphicSections (F := F) V)
    (hst : ∀ x ∈ U ∩ V, s.1 x = t.1 x) :
    ∀ x ∈ U, (holomorphicGlue hU hV s t hst).1 x = s.1 x := by
  intro x hx
  simp [holomorphicGlue, hx]

theorem holomorphicGlue_eq_right_on {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (s : holomorphicSections (F := F) U) (t : holomorphicSections (F := F) V)
    (hst : ∀ x ∈ U ∩ V, s.1 x = t.1 x) :
    ∀ x ∈ V, (holomorphicGlue hU hV s t hst).1 x = t.1 x := by
  intro x hx
  by_cases hxU : x ∈ U
  · simp [holomorphicGlue, hxU, hst x ⟨hxU, hx⟩]
  · simp [holomorphicGlue, hxU]

/-- Uniqueness part of the sheaf gluing property on an open cover. -/
theorem eq_holomorphicGlue_on {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (s : holomorphicSections (F := F) U) (t : holomorphicSections (F := F) V)
    (hst : ∀ x ∈ U ∩ V, s.1 x = t.1 x)
    (w : holomorphicSections (F := F) (U ∪ V))
    (hwU : ∀ x ∈ U, w.1 x = s.1 x)
    (hwV : ∀ x ∈ V, w.1 x = t.1 x) :
    ∀ x ∈ U ∪ V, w.1 x = (holomorphicGlue hU hV s t hst).1 x := by
  intro x hx
  rcases hx with hxU | hxV
  · rw [holomorphicGlue_eq_left_on hU hV s t hst x hxU]
    exact hwU x hxU
  · rw [holomorphicGlue_eq_right_on hU hV s t hst x hxV]
    exact hwV x hxV

end Mochizuki
