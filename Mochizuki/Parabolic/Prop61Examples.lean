module

public import Mochizuki.Parabolic.Prop61Parameters
public import Mochizuki.Parabolic.ChernRankAdapter
public import Mathlib.Tactic.NormNum

/-!
Concrete rank-one checks for `Prop61Parameters`.  The positive-weight flag has
no initial subspace and its first nonzero graded step is at `1/4`.  The
zero-weight flag is already full at level zero; its later redundant level does
not create another graded piece.  These examples test the definitions, not
geometric stability or analytic existence.
-/

@[expose] public section

namespace Mochizuki.Prop61

open Set Finset

noncomputable section

/-- A rank-one flag with a positive jump at `1/4` and zero initial step. -/
def positiveFlag : Mochizuki.Flag ℂ :=
  Mochizuki.Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 / 4) (by norm_num)

/-- A rank-one flag which is full at weight zero.  The level `1/4` is redundant
and has zero graded quotient. -/
def zeroWeightFlag : Mochizuki.Flag ℂ :=
  Mochizuki.Flag.twoStep (⊤ : Submodule ℂ ℂ) (1 / 4) (by norm_num)

/-- The stability parameter used only to instantiate the abstract interface in
these rank-one tests.  It records the actual rank-one condition; it is not a
claim that rank one alone implies geometric stability in general. -/
def RankOneTestPredicate : Prop := Module.finrank ℂ ℂ = 1

theorem rankOneTestPredicate : RankOneTestPredicate := by
  simp [RankOneTestPredicate]

/-- For a rank-one two-step flag with zero initial step, the positive jump is
the only active level. -/
theorem activeLevels_twoStep_bot_of_pos {a : ℝ} (ha : 0 < a) :
    (Mochizuki.Flag.twoStep (⊥ : Submodule ℂ ℂ) a ha).activeLevels = {a} := by
  let F : Mochizuki.Flag ℂ := Mochizuki.Flag.twoStep (⊥ : Submodule ℂ ℂ) a ha
  have hrank0 : Mochizuki.Flag.gradedRank F 0 = 0 := by
    dsimp [F]
    rw [Mochizuki.Flag.twoStep_gradedRank_zero]
    simp
  have hrankA : Mochizuki.Flag.gradedRank F a = 1 := by
    dsimp [F]
    rw [Mochizuki.Flag.twoStep_bot_gradedRank_jump ha]
    simp
  change F.activeLevels = {a}
  ext t
  rw [Mochizuki.Flag.mem_activeLevels_iff]
  simp only [Finset.mem_singleton]
  constructor
  · intro ht
    have htlevels : t ∈ F.levels := by
      by_contra hnot
      exact ht (Mochizuki.Flag.gradedRank_eq_zero_of_not_mem_levels F hnot)
    have hta : t = 0 ∨ t = a := by
      simpa [F, Mochizuki.Flag.twoStep] using htlevels
    rcases hta with rfl | rfl
    · exact (ht (by rw [hrank0])).elim
    · rfl
  · intro ht
    have hta : t = a := ht
    subst t
    rw [hrankA]
    norm_num

/-- For a rank-one two-step flag with full initial step, zero is the only
active level and the later positive level is redundant. -/
theorem activeLevels_twoStep_top_of_pos {a : ℝ} (ha : 0 < a) :
    (Mochizuki.Flag.twoStep (⊤ : Submodule ℂ ℂ) a ha).activeLevels = {0} := by
  let F : Mochizuki.Flag ℂ := Mochizuki.Flag.twoStep (⊤ : Submodule ℂ ℂ) a ha
  have hrank0 : Mochizuki.Flag.gradedRank F 0 = 1 := by
    dsimp [F]
    rw [Mochizuki.Flag.twoStep_gradedRank_zero]
    simp
  have hrankA : Mochizuki.Flag.gradedRank F a = 0 := by
    dsimp [F]
    exact Mochizuki.Flag.twoStep_top_gradedRank_jump ha
  change F.activeLevels = {0}
  ext t
  rw [Mochizuki.Flag.mem_activeLevels_iff]
  simp only [Finset.mem_singleton]
  constructor
  · intro ht
    have htlevels : t ∈ F.levels := by
      by_contra hnot
      exact ht (Mochizuki.Flag.gradedRank_eq_zero_of_not_mem_levels F hnot)
    have hta : t = 0 ∨ t = a := by
      simpa [F, Mochizuki.Flag.twoStep] using htlevels
    rcases hta with rfl | rfl
    · rfl
    · exact (ht (by rw [hrankA])).elim
  · intro ht
    have ht0 : t = 0 := ht
    subst t
    rw [hrank0]
    norm_num

theorem positiveFlag_activeLevels : positiveFlag.activeLevels = {1 / 4} := by
  unfold positiveFlag
  exact activeLevels_twoStep_bot_of_pos (by norm_num)

theorem zeroWeightFlag_activeLevels : zeroWeightFlag.activeLevels = {0} := by
  unfold zeroWeightFlag
  exact activeLevels_twoStep_top_of_pos (by norm_num)

/-- Non-vacuous positive-weight data in the cut `c = 1/2`. -/
def positiveData : ZeroHiggsProp61Data Unit ℂ RankOneTestPredicate where
  flags := fun _ => positiveFlag
  weights := fun _ => {1 / 4}
  cuts := fun _ => 1 / 2
  weights_eq_activeLevels := by
    intro i
    exact positiveFlag_activeLevels.symm
  weights_mem_cut := by
    intro i w hw
    simp only [Finset.mem_singleton] at hw
    subst w
    norm_num
  stable := rankOneTestPredicate

/-- Non-vacuous zero-weight data in the same cut. -/
def zeroWeightData : ZeroHiggsProp61Data Unit ℂ RankOneTestPredicate where
  flags := fun _ => zeroWeightFlag
  weights := fun _ => {0}
  cuts := fun _ => 1 / 2
  weights_eq_activeLevels := by
    intro i
    exact zeroWeightFlag_activeLevels.symm
  weights_mem_cut := by
    intro i w hw
    simp only [Finset.mem_singleton] at hw
    subst w
    norm_num
  stable := rankOneTestPredicate

/-- Direct numerical evaluation of the positive-weight augmented spectrum
`{-1/2, 1/4, 1/2}`: its least distinct-pair distance is `1/4`. -/
theorem extendedGap_positive_example :
    extendedGap ({1 / 4} : Finset ℝ) (1 / 2) = 1 / 4 := by
  rw [extendedGap, Finset.min'_eq_iff]
  constructor
  · apply mem_distinctDistances.mpr
    refine ⟨1 / 4, by simp [extendedSpectrum], 1 / 2, by simp [extendedSpectrum],
      by norm_num, by norm_num⟩
  · intro d hd
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_distinctDistances.mp hd
    simp only [extendedSpectrum, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num at *

/-- Direct numerical evaluation for the zero-weight augmented spectrum
`{-1/2, 0, 1/2}`: its least distinct-pair distance is `1/2`. -/
theorem extendedGap_zero_example :
    extendedGap ({0} : Finset ℝ) (1 / 2) = 1 / 2 := by
  rw [extendedGap, Finset.min'_eq_iff]
  constructor
  · apply mem_distinctDistances.mpr
    refine ⟨0, by simp [extendedSpectrum], 1 / 2, by simp [extendedSpectrum],
      by norm_num, by norm_num⟩
  · intro d hd
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_distinctDistances.mp hd
    simp only [extendedSpectrum, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num at *

/-- With no weights, the two cut endpoints alone give gap one. -/
theorem extendedGap_empty_example :
    extendedGap (∅ : Finset ℝ) (1 / 2) = 1 := by
  rw [extendedGap, Finset.min'_eq_iff]
  constructor
  · apply mem_distinctDistances.mpr
    refine ⟨1 / 2, by simp [extendedSpectrum], -1 / 2, by norm_num [extendedSpectrum],
      by norm_num, by norm_num⟩
  · intro d hd
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_distinctDistances.mp hd
    simp [extendedSpectrum] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at *

theorem positiveData_gap : positiveData.gap () = 1 / 4 := by
  change extendedGap ({1 / 4} : Finset ℝ) (1 / 2) = 1 / 4
  exact extendedGap_positive_example

theorem zeroWeightData_gap : zeroWeightData.gap () = 1 / 2 := by
  change extendedGap ({0} : Finset ℝ) (1 / 2) = 1 / 2
  exact extendedGap_zero_example

/-- An explicit reciprocal integer satisfying the Proposition 6.1 gap bound in
the positive-weight example. -/
theorem positiveData_gapCondition : positiveData.GapCondition (1 / 64 : ℝ) := by
  intro i
  change 10 * (1 / 64 : ℝ) < extendedGap ({1 / 4} : Finset ℝ) (1 / 2)
  rw [extendedGap_positive_example]
  norm_num

/-- The same explicit epsilon also works for the zero-weight example. -/
theorem zeroWeightData_gapCondition : zeroWeightData.GapCondition (1 / 64 : ℝ) := by
  intro i
  change 10 * (1 / 64 : ℝ) < extendedGap ({0} : Finset ℝ) (1 / 2)
  rw [extendedGap_zero_example]
  norm_num

/-- The zero-Higgs graded-semisimplicity proof instantiates on the positive
flag, rather than being a vacuous abstract assumption. -/
theorem positiveFlag_gradedSemisimple :
    GradedSemisimple positiveFlag (0 : ℂ →ₗ[ℂ] ℂ) positiveFlag.preserves_zero :=
  gradedSemisimple_zero positiveFlag

/-- The abstract non-analytic package has a concrete inhabitant. -/
theorem positiveData_nonAnalyticWitness :
    RankOneTestPredicate ∧ (∀ i, GradedSemisimple (positiveData.flags i)
      (0 : ℂ →ₗ[ℂ] ℂ) (positiveData.flags i).preserves_zero) ∧
    ∃ m : ℕ, 0 < m ∧ 0 < (m : ℝ)⁻¹ ∧ (m : ℝ)⁻¹ < 1 / 2 ∧
      positiveData.GapCondition (m : ℝ)⁻¹ :=
  positiveData.nonAnalytic_hypotheses


end

end Mochizuki.Prop61
