module

import Mochizuki

open Mochizuki

example : latticeOrder 0 1 = -1 := by
  rw [show (1 : ℝ) = 0 + 1 from (zero_add _).symm, latticeOrder_period 0 0, (latticeOrder_zero_iff 0 0).mpr (by constructor <;> norm_num)]
  norm_num

example : max 0 (latticeOrder 0 1) = 0 := by
  rw [fixedOrder zero_lt_one zero_le_one, ite_eq_left zero_le_one]

#print axioms Mochizuki.TwoStepResidue.hyperplane
#print axioms Mochizuki.TwoStepResidue.quadratic
#print axioms Mochizuki.shiftedResidue_mem
#print axioms Mochizuki.fixedOrder
#print axioms Mochizuki.Flag.hyperplane_residue

/-! Matrix tests for the graded-map API (Plan A). -/

abbrev V2 := ℂ × ℂ

abbrev initLine : Submodule ℂ V2 := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)

def matMap (u a : ℂ) : V2 →ₗ[ℂ] V2 where
  toFun z := (u * z.2, a * z.2)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' c z := by
    ext
    · simp [mul_left_comm]
    · simp [mul_left_comm]

def matMapBad (u a : ℂ) : V2 →ₗ[ℂ] V2 where
  toFun z := (z.1 + u * z.2, a * z.2)
  map_add' x y := by ext <;> simp [mul_add, add_assoc, add_left_comm]
  map_smul' c z := by
    ext
    · simp [mul_add, mul_left_comm]
    · simp [mul_left_comm]

lemma initLine_finrank_quotient : Module.finrank ℂ (V2 ⧸ initLine) = 1 := by
  have hrange : (LinearMap.snd ℂ ℂ ℂ).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    exact ⟨(0, y), rfl⟩
  let e : (V2 ⧸ initLine) ≃ₗ[ℂ] ℂ :=
    (LinearMap.quotKerEquivRange (LinearMap.snd ℂ ℂ ℂ)).trans
      (LinearEquiv.ofTop _ hrange)
  calc
    Module.finrank ℂ (V2 ⧸ initLine) = Module.finrank ℂ ℂ := LinearEquiv.finrank_eq e
    _ = 1 := Module.finrank_self ℂ

lemma matMap_twoStepResidue (u : ℂ) (a : ℝ) :
    TwoStepResidue initLine (a : ℂ) (matMap u (a : ℂ)) where
  zero_on_initial := by
    intro x hx
    have hx2 : x.2 = 0 := by
      simpa [initLine, LinearMap.mem_ker] using hx
    ext <;> simp [matMap, hx2]
  scalar_mod_initial := by
    intro x
    change (matMap u (a : ℂ)) x - (a : ℂ) • x ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
    rw [LinearMap.mem_ker]
    simp [matMap]

example (u : ℂ) {a : ℝ} (ha : 0 < a) :
    (Flag.twoStep initLine a ha).GradedAction (matMap u (a : ℂ)) :=
  (Flag.twoStep_gradedAction_iff ha).mpr (matMap_twoStepResidue u a)

example (u : ℂ) {a : ℝ} (ha : 0 < a) :
    LinearMap.ker (matMap u (a : ℂ)) = initLine ∧
      LinearMap.trace ℂ V2 (matMap u (a : ℂ)) = (a : ℂ) :=
  (matMap_twoStepResidue u a).hyperplane (Complex.ofReal_ne_zero.mpr ha.ne')
    initLine_finrank_quotient

example {a : ℝ} (ha : 0 < a) (u : ℂ) :
    ¬ (Flag.twoStep initLine a ha).GradedAction (matMapBad u (a : ℂ)) := by
  intro h
  have hstep : ((1, 0) : V2) ∈ (Flag.twoStep initLine a ha).step 0 := by
    have : ((1, 0) : V2) ∈ initLine := by
      change (LinearMap.snd ℂ ℂ ℂ) (1, 0) = 0
      rfl
    simp [Flag.twoStep, ha]
  have hlow := h 0 ((1, 0) : V2) hstep
  rw [Flag.twoStep_lower_zero initLine ha, Submodule.mem_bot] at hlow
  have hfst := congrArg Prod.fst hlow
  simp [matMapBad] at hfst

#print axioms Mochizuki.Flag.gradedAction_iff_gradedMap
#print axioms Mochizuki.Flag.twoStep_gradedAction_iff
