module

public import Mochizuki.Parabolic.ChernData

/-!
Elementary slope arithmetic at vanishing parabolic first Chern class: for a
test object of positive rank, the strict slope inequality against the ambient
bundle is equivalent to the test object having negative parabolic degree.
-/

@[expose] public section

namespace Mochizuki.Parabolic

/-- Parabolic slope: degree divided by rank. -/
noncomputable def parabolicSlope (deg : ℝ) (rank : ℕ) : ℝ :=
  deg / (rank : ℝ)

theorem parabolicSlope_lt_zero_iff {deg : ℝ} {rank : ℕ} (hr : 0 < rank) :
    parabolicSlope deg rank < 0 ↔ deg < 0 := by
  unfold parabolicSlope
  have hr' : (0 : ℝ) < (rank : ℝ) := by exact_mod_cast hr
  constructor
  · intro h
    rcases div_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (False.elim (by linarith))
    · exact h1
  · intro h
    exact div_neg_iff.mpr (Or.inr ⟨h, hr'⟩)

/-- In a `CohomologyArithmeticInterface`, if the parabolic first Chern class
vanishes, then the total parabolic degree vanishes. -/
theorem CohomologyArithmeticInterface.parabolicDegree_eq_zero_of_C_eq_zero
    {I : Type*} [Fintype I] [DecidableEq I]
    {W : I → Finset ℝ}
    {Z : I → I → Type*} [∀ i j, Fintype (Z i j)]
    {swapZ : ∀ i j, Z i j ≃ Z j i}
    {H2 H4 : Type*} [AddCommGroup H2] [Module ℝ H2]
    [AddCommGroup H4] [Module ℝ H4]
    (X : CohomologyArithmeticInterface W swapZ H2 H4) (p : H2)
    (hC : X.C = 0) :
    X.parabolicDegree p = 0 := by
  simp [CohomologyArithmeticInterface.parabolicDegree, hC]

/-- At `C = 0`, the strict slope inequality for a positive-rank test object is
equivalent to its negative parabolic degree. -/
theorem strictSlopeInequality_iff_degree_neg_at_C_zero
    {degTotal : ℝ} {rankTotal rankTest : ℕ}
    (hTest : 0 < rankTest)
    (hZero : parabolicSlope degTotal rankTotal = 0) (degTest : ℝ) :
    parabolicSlope degTest rankTest < parabolicSlope degTotal rankTotal ↔
      degTest < 0 := by
  rw [hZero, parabolicSlope_lt_zero_iff hTest]

end Mochizuki.Parabolic
