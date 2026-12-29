module

public import Mochizuki.Parabolic.ChernData
public import Mochizuki.Parabolic.ChernRankAdapter
public import Mochizuki.Parabolic.RankCombinatorics

/-!
Bridge from actual fibre flags to the finite parabolic Chern datum.

For a finite family of flags `F i` on one finite-dimensional complex fibre
`V`, the graded ranks `(F i).gradedRank a` and double-graded ranks
`(F i).doubleRank (F j) a b` satisfy the rank and symmetry fields of
`ChernDatum`.  Pair intersections are indexed by the one-point type `Unit`
here; the geometric classes `c1E`, `ch2E`, `d`, `gysin`, and `pairClass` are
supplied as parameters.

This module supplies the compatibility between the finite arithmetic of
`ChernData.lean` and the actual flag algebra required by Plan C item 1.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Mochizuki

namespace Parabolic

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {H2 H4 : Type*} [AddCommGroup H2] [Module ℝ H2]
  [AddCommGroup H4] [Module ℝ H4]

/-- The finite set of jumps of each flag in a family on a common fibre. -/
def flagLevels (F : I → Flag V) : I → Finset ℝ := fun i => (F i).levels

/-- Parabolic Chern datum whose graded and double-graded ranks are extracted
from a family of actual flags on one fibre.  Pair strata are the single
connected type `Unit`; all geometric classes are explicit parameters. -/
noncomputable def flagChernDatum (F : I → Flag V)
    (c1E : H2) (ch2E : H4) (d : I → H2)
    (gysin : I → ℝ → H4)
    (pairClass : I → I → Unit → H4)
    (pairClass_swap : ∀ i j z, pairClass j i z = pairClass i j z) :
    ChernDatum (flagLevels F) (fun _ _ => Equiv.refl Unit) H2 H4 where
  r := fun i a => (F i).gradedRank a
  r2 := fun i j _ a b => Flag.doubleRank (F i) (F j) a b
  r2_swap := by
    intro i j z a b
    exact (Flag.doubleRank_comm (F i) (F j) a b).symm
  c1E := c1E
  ch2E := ch2E
  d := d
  gysin := gysin
  pairClass := pairClass
  pairClass_swap := by
    intro i j z
    exact (pairClass_swap j i z).symm

@[simp] theorem flagChernDatum_r (F : I → Flag V)
    (c1E : H2) (ch2E : H4) (d : I → H2)
    (gysin : I → ℝ → H4)
    (pairClass : I → I → Unit → H4)
    (pairClass_swap : ∀ i j z, pairClass j i z = pairClass i j z)
    (i : I) (a : ℝ) :
    (flagChernDatum F c1E ch2E d gysin pairClass pairClass_swap).r i a =
      (F i).gradedRank a := rfl

@[simp] theorem flagChernDatum_r2 (F : I → Flag V)
    (c1E : H2) (ch2E : H4) (d : I → H2)
    (gysin : I → ℝ → H4)
    (pairClass : I → I → Unit → H4)
    (pairClass_swap : ∀ i j z, pairClass j i z = pairClass i j z)
    (i j : I) (z : Unit) (a b : ℝ) :
    (flagChernDatum F c1E ch2E d gysin pairClass pairClass_swap).r2 i j z a b =
      Flag.doubleRank (F i) (F j) a b := rfl

/-- The graded ranks extracted from the flag family telescope to the fibre
dimension on each component. -/
theorem flagChernDatum_sum_r (F : I → Flag V)
    (c1E : H2) (ch2E : H4) (d : I → H2)
    (gysin : I → ℝ → H4)
    (pairClass : I → I → Unit → H4)
    (pairClass_swap : ∀ i j z, pairClass j i z = pairClass i j z)
    (i : I) :
    ∑ a ∈ flagLevels F i,
        (flagChernDatum F c1E ch2E d gysin pairClass pairClass_swap).r i a =
      Module.finrank ℂ V := by
  change ∑ a ∈ (F i).levels, (F i).gradedRank a = Module.finrank ℂ V
  exact Flag.sum_gradedRank_levels (F i)

/-- The double-graded ranks extracted from two flags of the family sum to the
fibre dimension. -/
theorem flagChernDatum_sum_r2 (F : I → Flag V)
    (c1E : H2) (ch2E : H4) (d : I → H2)
    (gysin : I → ℝ → H4)
    (pairClass : I → I → Unit → H4)
    (pairClass_swap : ∀ i j z, pairClass j i z = pairClass i j z)
    (i j : I) :
    ∑ a ∈ flagLevels F i, ∑ b ∈ flagLevels F j,
        (flagChernDatum F c1E ch2E d gysin pairClass pairClass_swap).r2 i j () a b =
      Module.finrank ℂ V := by
  change ∑ a ∈ (F i).levels, ∑ b ∈ (F j).levels,
      Flag.doubleRank (F i) (F j) a b = Module.finrank ℂ V
  exact Flag.sum_doubleRank_total (F i) (F j)

/-- The row sums of the extracted double ranks recover the graded ranks. -/
theorem flagChernDatum_sum_r2_right (F : I → Flag V)
    (c1E : H2) (ch2E : H4) (d : I → H2)
    (gysin : I → ℝ → H4)
    (pairClass : I → I → Unit → H4)
    (pairClass_swap : ∀ i j z, pairClass j i z = pairClass i j z)
    (i j : I) (a : ℝ) :
    ∑ b ∈ flagLevels F j,
        (flagChernDatum F c1E ch2E d gysin pairClass pairClass_swap).r2 i j () a b =
      (F i).gradedRank a := by
  change ∑ b ∈ (F j).levels, Flag.doubleRank (F i) (F j) a b = (F i).gradedRank a
  exact Flag.sum_doubleRank_right (F i) (F j) a

/-- The first parabolic Chern class of the flag-extracted datum is the
ordinary class minus the componentwise `weightedRankSum` of the flag family. -/
theorem flagChernDatum_C (F : I → Flag V)
    (c1E : H2) (ch2E : H4) (d : I → H2)
    (gysin : I → ℝ → H4)
    (pairClass : I → I → Unit → H4)
    (pairClass_swap : ∀ i j z, pairClass j i z = pairClass i j z) :
    (flagChernDatum F c1E ch2E d gysin pairClass pairClass_swap).C =
      c1E - ∑ i, (F i).weightedRankSum (fun _ => d i) := by
  unfold ChernDatum.C
  change c1E - ∑ i, ∑ a ∈ (F i).levels,
      (a * ((F i).gradedRank a : ℝ)) • d i =
    c1E - ∑ i, (F i).weightedRankSum (fun _ => d i)
  rfl

/-- The diagonal quadratic contribution to `B` is the componentwise
`weightedSqRankSum` of the flag family. -/
theorem flagChernDatum_diagTerm (F : I → Flag V)
    (c1E : H2) (ch2E : H4) (d : I → H2)
    (gysin : I → ℝ → H4)
    (pairClass : I → I → Unit → H4)
    (pairClass_swap : ∀ i j z, pairClass j i z = pairClass i j z)
    (cup : Cup H2 H4) :
    (∑ i, ∑ a ∈ flagLevels F i,
        (a * a * ((flagChernDatum F c1E ch2E d gysin pairClass pairClass_swap).r i a : ℝ)) •
          cup.cup (d i) (d i)) =
      ∑ i, (F i).weightedSqRankSum (fun _ => cup.cup (d i) (d i)) := by
  change ∑ i, ∑ a ∈ (F i).levels,
      (a * a * ((F i).gradedRank a : ℝ)) • cup.cup (d i) (d i) =
    ∑ i, (F i).weightedSqRankSum (fun _ => cup.cup (d i) (d i))
  unfold Flag.weightedSqRankSum
  simp only [pow_two]

/-- Expanded form of the second parabolic Chern character for flag-extracted
ranks. -/
theorem flagChernDatum_B (F : I → Flag V)
    (c1E : H2) (ch2E : H4) (d : I → H2)
    (gysin : I → ℝ → H4)
    (pairClass : I → I → Unit → H4)
    (pairClass_swap : ∀ i j z, pairClass j i z = pairClass i j z)
    (cup : Cup H2 H4) :
    (flagChernDatum F c1E ch2E d gysin pairClass pairClass_swap).B cup =
      ch2E - ∑ i, ∑ a ∈ flagLevels F i, a • gysin i a
        + (1 / 2 : ℝ) •
            (∑ i, (F i).weightedSqRankSum (fun _ => cup.cup (d i) (d i)))
        + (1 / 2 : ℝ) •
            (flagChernDatum F c1E ch2E d gysin pairClass pairClass_swap).orderedPairClassSum := by
  unfold ChernDatum.B
  change ch2E - ∑ i, ∑ a ∈ (F i).levels, a • gysin i a
      + (1 / 2 : ℝ) • (∑ i, ∑ a ∈ (F i).levels,
          (a * a * ((F i).gradedRank a : ℝ)) • cup.cup (d i) (d i))
      + (1 / 2 : ℝ) •
          (flagChernDatum F c1E ch2E d gysin pairClass pairClass_swap).orderedPairClassSum =
    ch2E - ∑ i, ∑ a ∈ (F i).levels, a • gysin i a
      + (1 / 2 : ℝ) • (∑ i, (F i).weightedSqRankSum (fun _ => cup.cup (d i) (d i)))
      + (1 / 2 : ℝ) •
          (flagChernDatum F c1E ch2E d gysin pairClass pairClass_swap).orderedPairClassSum
  unfold Flag.weightedSqRankSum
  simp only [pow_two]

end Parabolic

end Mochizuki
