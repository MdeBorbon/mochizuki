module

public import Mochizuki.Parabolic.Residue
public import Mathlib.Basic.Complex.Basic

/-!
Increasing filtrations on one complex fibre. All test indices are real.
The finite set of levels may include redundant steps. Only nonzero
graded quotients should contribute to sums of characteristic classes.
-/

@[expose] public section

namespace Mochizuki

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A finite increasing exhaustive flag, with the step at a jump included.
We store generation by finitely many levels, allowing different cuts. -/
structure Flag (V : Type*) [AddCommGroup V] [Module ℂ V] where
  step : ℝ → Submodule ℂ V
  mono : Monotone step
  levels : Finset ℝ
  exhaustive : ∃ t, step t = ⊤
  attained : ∀ t x, x ∈ step t → x ≠ 0 → ∃ w ∈ levels, w ≤ t ∧ x ∈ step w

namespace Flag

noncomputable section

def lower (F : Flag V) (t : ℝ) : Submodule ℂ V := ⨆ u < t, F.step u

theorem lower_le (F : Flag V) (t : ℝ) : F.lower t ≤ F.step t :=
  iSup_le fun _ => iSup_le fun hu => F.mono (le_of_lt hu)

theorem le_lower (F : Flag V) {u t : ℝ} (hu : u < t) : F.step u ≤ F.lower t :=
  le_iSup₂ (f := fun v (_ : v < t) => F.step v) u hu

theorem lower_eq_of_not_mem (F : Flag V) {t : ℝ} (ht : t ∉ F.levels) :
    F.lower t = F.step t := by
  refine le_antisymm (F.lower_le t) ?_
  intro x hx
  by_cases h : x = 0
  · rw [h]
    exact Submodule.zero_mem _
  obtain ⟨w, hw, hwt, hxw⟩ := F.attained t x hx h
  exact F.le_lower (lt_of_le_of_ne hwt (fun e => ht (e ▸ hw))) hxw

/-- The ordinary graded quotient of the fibre filtration. -/
abbrev Gr (F : Flag V) (t : ℝ) :=
  (F.step t) ⧸ ((F.lower t).comap (F.step t).subtype)

/-- On the step at t, the difference from t times the identity lies
in the strictly lower step. We include the initial weight, even at zero. -/
def GradedAction (F : Flag V) (A : V →ₗ[ℂ] V) : Prop :=
  ∀ (t : ℝ) (x : V), x ∈ F.step t → A x - (t : ℂ) • x ∈ F.lower t

theorem GradedAction.preserves {F : Flag V} {A : V →ₗ[ℂ] V} (h : F.GradedAction A)
    (t : ℝ) {x : V} (hx : x ∈ F.step t) : A x ∈ F.step t := by
  have hd := F.lower_le t (h t x hx)
  simpa only [sub_add_cancel] using
    (F.step t).add_mem hd ((F.step t).smul_mem (t : ℂ) hx)

/-- Fibre version of PK (5.5), with the initial piece explicitly at zero. -/
def twoStep (T : Submodule ℂ V) (a : ℝ) (ha : 0 < a) : Flag V where
  step t := if t < 0 then ⊥ else if t < a then T else ⊤
  mono := by
    intro s t h
    dsimp only
    by_cases hs : s < 0
    · rw [ite_eq_left hs]
      exact bot_le
    have ht := (not_lt.mp hs).trans h
    rw [ite_eq_right hs, ite_eq_right (not_lt.mpr ht)]
    by_cases hta : t < a
    · rw [ite_eq_left hta, ite_eq_left (lt_of_le_of_lt h hta)]
    · rw [ite_eq_right hta]
      exact le_top
  levels := {0, a}
  exhaustive := ⟨a, by simp [ha.not_gt]⟩
  attained := by
    intro t x hx hne
    by_cases ht : t < 0
    · rw [ite_eq_left ht, Submodule.mem_bot] at hx
      exact (hne hx).elim
    rw [ite_eq_right ht] at hx
    by_cases hta : t < a
    · rw [ite_eq_left hta] at hx
      exact ⟨0, by simp, not_lt.mp ht, by simpa [ha] using hx⟩
    · exact ⟨a, by simp, not_lt.mp hta, by simp [ha.not_gt]⟩

theorem twoStep_lower_zero (T : Submodule ℂ V) {a : ℝ} (ha : 0 < a) :
    (twoStep T a ha).lower 0 = ⊥ := by
  apply le_bot_iff.mp
  exact iSup_le fun t => iSup_le fun ht => by simp [twoStep, ht]

theorem twoStep_lower_jump (T : Submodule ℂ V) {a : ℝ} (ha : 0 < a) :
    (twoStep T a ha).lower a = T := by
  refine le_antisymm (iSup_le fun t => iSup_le fun ht => ?_) ?_
  · by_cases h : t < 0 <;> simp [twoStep, h, ht]
  · simpa [twoStep, ha] using (twoStep T a ha).le_lower ha

theorem twoStep_residue {T : Submodule ℂ V} {a : ℝ} {ha : 0 < a} {A : V →ₗ[ℂ] V}
    (h : (twoStep T a ha).GradedAction A) : TwoStepResidue T (a : ℂ) A where
  zero_on_initial := by
    intro x hx
    have hz := h 0 x (by simpa [twoStep, ha] using hx)
    rw [twoStep_lower_zero] at hz
    simpa [LinearMap.mem_ker] using hz
  scalar_mod_initial := by
    intro x
    have hx := h a x (by simp [twoStep, ha.not_gt])
    rwa [twoStep_lower_jump] at hx

theorem hyperplane_residue [FiniteDimensional ℂ V]
    {T : Submodule ℂ V} {a : ℝ} {ha : 0 < a} {A : V →ₗ[ℂ] V}
    (h : (twoStep T a ha).GradedAction A) (hc : Module.finrank ℂ (V ⧸ T) = 1) :
    LinearMap.ker A = T ∧ LinearMap.trace ℂ V A = (a : ℂ) :=
  (twoStep_residue h).hyperplane (Complex.ofReal_ne_zero.mpr ha.ne') hc

end
end Flag
end Mochizuki
