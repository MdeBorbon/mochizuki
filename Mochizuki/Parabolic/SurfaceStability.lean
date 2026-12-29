module

public import Mochizuki.Parabolic.FlagSubquotient
public import Mochizuki.Parabolic.StabilityArithmetic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Stability and degree comparison on a filtered fibre

This is the finite algebraic part of Plan E, Step 3.  A `FilteredFibreModel`
records actual flags on a finite-dimensional complex fibre and the real
numbers obtained by pairing the divisor classes with the polarization.  Its
parabolic degree is the ordinary degree minus the weighted rank correction.
For a submodule `S`, the induced and quotient models use
`Flag.comapSubmodule` and `Flag.quotient`, respectively.

The main results are:

* additivity of parabolic degree in the exact sequence
  `0 → S → V → V/S → 0`, assuming the corresponding ordinary-degree law;
* the positive-rank and proper-rank estimates for a nonzero proper submodule;
* the cross-multiplied form of a strict slope inequality;
* at total parabolic degree zero, strict stability gives negative degree on
  `S` and positive degree on `V/S`;
* conditionally on the finite Chern--Weil degree formula from M06 Proposition
  2.3 and the degree identification in M06 Lemma 4.20, negative parabolic
  degree forces positive projection energy when the trace term is
  nonnegative.

No analytic extension theorem or analytic existence theorem is asserted.  In
the last theorem, `hchernWeil` is the explicit missing geometric input.  The
infinite-energy/`EReal` case is not treated here.
-/

@[expose] public section

namespace Mochizuki.Parabolic

open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Finite fibre data behind the parabolic-degree correction.  On a surface,
`divisorDegree i` is the evaluation of `[D_i]` against the polarization. -/
structure FilteredFibreModel (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (I : Type*) [Fintype I] [DecidableEq I] where
  flag : I → Flag V
  divisorDegree : I → ℝ

namespace FilteredFibreModel

/-- The weighted-rank part of parabolic degree, summed over divisor
components. -/
noncomputable def parabolicCorrection (P : FilteredFibreModel V I) : ℝ :=
  ∑ i, (P.flag i).weightedRankSum (fun _ => P.divisorDegree i)

/-- Expanded scalar form of `parabolicCorrection`. -/
theorem parabolicCorrection_eq_sum (P : FilteredFibreModel V I) :
    P.parabolicCorrection =
      ∑ i, ∑ a ∈ (P.flag i).levels,
        a * ((P.flag i).gradedRank a : ℝ) * P.divisorDegree i := by
  simp [parabolicCorrection, Flag.weightedRankSum, smul_eq_mul]

/-- Parabolic degree with the ordinary degree supplied separately. -/
noncomputable def parabolicDegree (P : FilteredFibreModel V I)
    (ordinaryDegree : ℝ) : ℝ :=
  ordinaryDegree - P.parabolicCorrection

/-- The induced filtered fibre model on a submodule. -/
noncomputable def induced (P : FilteredFibreModel V I)
    (S : Submodule ℂ V) : FilteredFibreModel S I where
  flag i := (P.flag i).comapSubmodule S
  divisorDegree := P.divisorDegree

/-- The quotient filtered fibre model on `V ⧸ S`. -/
noncomputable def quotient (P : FilteredFibreModel V I)
    (S : Submodule ℂ V) : FilteredFibreModel (V ⧸ S) I where
  flag i := (P.flag i).quotient S
  divisorDegree := P.divisorDegree

@[simp] theorem induced_parabolicCorrection (P : FilteredFibreModel V I)
    (S : Submodule ℂ V) :
    (P.induced S).parabolicCorrection =
      ∑ i, ((P.flag i).comapSubmodule S).weightedRankSum
        (fun _ => P.divisorDegree i) := rfl

@[simp] theorem quotient_parabolicCorrection (P : FilteredFibreModel V I)
    (S : Submodule ℂ V) :
    (P.quotient S).parabolicCorrection =
      ∑ i, ((P.flag i).quotient S).weightedRankSum
        (fun _ => P.divisorDegree i) := rfl

/-- Weighted corrections are additive in the submodule/quotient exact
sequence.  This is the scalar specialization of the existing flag theorem. -/
theorem parabolicCorrection_induced_add_quotient (P : FilteredFibreModel V I)
    (S : Submodule ℂ V) :
    (P.induced S).parabolicCorrection + (P.quotient S).parabolicCorrection =
      P.parabolicCorrection := by
  simp only [parabolicCorrection]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Mochizuki.weightedRankSum_comapSubmodule_add_quotient
    (P.flag i) S (fun _ => P.divisorDegree i)

/-- **Parabolic-degree additivity.**  The sole geometric input is the
ordinary-degree law for the same exact sequence. -/
theorem parabolicDegree_induced_add_quotient (P : FilteredFibreModel V I)
    (S : Submodule ℂ V) {degS degQ degV : ℝ}
    (hordinary : degS + degQ = degV) :
    (P.induced S).parabolicDegree degS +
        (P.quotient S).parabolicDegree degQ = P.parabolicDegree degV := by
  have hcorrection := P.parabolicCorrection_induced_add_quotient S
  simp only [parabolicDegree]
  rw [← hordinary]
  linarith

end FilteredFibreModel

/-- A submodule used as a strict-stability test object. -/
def ProperNonzeroSubmodule (S : Submodule ℂ V) : Prop :=
  S ≠ ⊥ ∧ S ≠ ⊤

namespace ProperNonzeroSubmodule

theorem finrank_pos {S : Submodule ℂ V} (hS : ProperNonzeroSubmodule S) :
    0 < Module.finrank ℂ S := by
  exact Module.finrank_pos_iff.mpr
    (Submodule.nontrivial_iff_ne_bot.mpr hS.1)

theorem finrank_lt_ambient {S : Submodule ℂ V} (hS : ProperNonzeroSubmodule S) :
    Module.finrank ℂ S < Module.finrank ℂ V := by
  have hlt : S < (⊤ : Submodule ℂ V) := lt_top_iff_ne_top.mpr hS.2
  simpa using Submodule.finrank_lt_finrank_of_lt hlt

theorem finrank_quotient_add (S : Submodule ℂ V) :
    Module.finrank ℂ S + Module.finrank ℂ (V ⧸ S) = Module.finrank ℂ V := by
  rw [add_comm]
  exact Submodule.finrank_quotient_add_finrank S

theorem finrank_quotient_pos {S : Submodule ℂ V} (hS : ProperNonzeroSubmodule S) :
    0 < Module.finrank ℂ (V ⧸ S) := by
  have hadd := finrank_quotient_add S
  have hlt := hS.finrank_lt_ambient
  omega

end ProperNonzeroSubmodule

/-- Cross-multiplied strict slope comparison; both ranks are explicitly
positive. -/
theorem parabolicSlope_lt_iff_mul_lt {degTest degTotal : ℝ}
    {rankTest rankTotal : ℕ} (hTest : 0 < rankTest) (hTotal : 0 < rankTotal) :
    parabolicSlope degTest rankTest < parabolicSlope degTotal rankTotal ↔
      degTest * (rankTotal : ℝ) < degTotal * (rankTest : ℝ) := by
  unfold parabolicSlope
  exact div_lt_div_iff₀ (by exact_mod_cast hTest) (by exact_mod_cast hTotal)

namespace FilteredFibreModel

/-- Strict stability of the numerical filtered-fibre model.  The function
`subordinaryDegree` supplies the ordinary degree of each saturated test
object; the parabolic correction itself is computed from the induced flags. -/
def StrictlyStable (P : FilteredFibreModel V I) (ordinaryDegree : ℝ)
    (subordinaryDegree : Submodule ℂ V → ℝ) : Prop :=
  0 < Module.finrank ℂ V ∧
    ∀ S : Submodule ℂ V, ProperNonzeroSubmodule S →
      parabolicSlope ((P.induced S).parabolicDegree (subordinaryDegree S))
          (Module.finrank ℂ S) <
        parabolicSlope (P.parabolicDegree ordinaryDegree) (Module.finrank ℂ V)

/-- At total parabolic degree zero, every proper nonzero stability test object
has strictly negative induced parabolic degree. -/
theorem induced_parabolicDegree_neg_of_strictlyStable
    (P : FilteredFibreModel V I) {ordinaryDegree : ℝ}
    {subordinaryDegree : Submodule ℂ V → ℝ}
    (hstable : P.StrictlyStable ordinaryDegree subordinaryDegree)
    (hzero : P.parabolicDegree ordinaryDegree = 0)
    {S : Submodule ℂ V} (hS : ProperNonzeroSubmodule S) :
    (P.induced S).parabolicDegree (subordinaryDegree S) < 0 := by
  have hs := hstable.2 S hS
  rw [hzero] at hs
  have hz : parabolicSlope (0 : ℝ) (Module.finrank ℂ V) = 0 := by
    simp [parabolicSlope]
  rw [hz] at hs
  exact (parabolicSlope_lt_zero_iff hS.finrank_pos).mp hs

/-- The quotient has strictly positive parabolic degree when the submodule
has negative degree and both ordinary and total parabolic degrees are
additive. -/
theorem quotient_parabolicDegree_pos_of_strictlyStable
    (P : FilteredFibreModel V I) {ordinaryDegree : ℝ}
    {subordinaryDegree : Submodule ℂ V → ℝ}
    (hstable : P.StrictlyStable ordinaryDegree subordinaryDegree)
    (hzero : P.parabolicDegree ordinaryDegree = 0)
    {S : Submodule ℂ V} (hS : ProperNonzeroSubmodule S)
    {degQ : ℝ} (hordinary : subordinaryDegree S + degQ = ordinaryDegree) :
    0 < (P.quotient S).parabolicDegree degQ := by
  have hneg := P.induced_parabolicDegree_neg_of_strictlyStable
    hstable hzero hS
  have hadd := P.parabolicDegree_induced_add_quotient S hordinary
  rw [hzero] at hadd
  linarith

end FilteredFibreModel

/-- Finite Chern--Weil comparison: if degree is a nonnegative trace term
minus a positive multiple of projection energy, negative degree forces the
energy to be strictly positive. -/
theorem projectionEnergy_pos_of_degree_neg_of_chernWeil
    {degree traceTerm energy c : ℝ} (hdegree : degree < 0)
    (hchernWeil : degree = traceTerm - c * energy)
    (hc : 0 < c) (htrace : 0 ≤ traceTerm) : 0 < energy := by
  have hpos : 0 < c * energy := by linarith
  exact (mul_pos_iff_of_pos_left hc).mp hpos

/-- Under the same degree formula, the trace term is strictly smaller than
the positive energy term. -/
theorem traceTerm_lt_mul_projectionEnergy_of_degree_neg_of_chernWeil
    {degree traceTerm energy c : ℝ} (hdegree : degree < 0)
    (hchernWeil : degree = traceTerm - c * energy) :
    traceTerm < c * energy := by
  linarith

/-- **Conditional stability-to-energy comparison.**  The hypothesis
`hchernWeil` combines the analytic Chern--Weil formula with M06 Lemma 4.20's
identification of analytic and induced parabolic degrees. -/
theorem FilteredFibreModel.projectionEnergy_pos_of_strictlyStable_of_chernWeil
    (P : FilteredFibreModel V I) {ordinaryDegree : ℝ}
    {subordinaryDegree : Submodule ℂ V → ℝ}
    (hstable : P.StrictlyStable ordinaryDegree subordinaryDegree)
    (hzero : P.parabolicDegree ordinaryDegree = 0)
    {S : Submodule ℂ V} (hS : ProperNonzeroSubmodule S)
    {traceTerm energy c : ℝ}
    (hchernWeil : (P.induced S).parabolicDegree (subordinaryDegree S) =
      traceTerm - c * energy)
    (hc : 0 < c) (htrace : 0 ≤ traceTerm) : 0 < energy := by
  apply projectionEnergy_pos_of_degree_neg_of_chernWeil
    (P.induced_parabolicDegree_neg_of_strictlyStable hstable hzero hS)
    hchernWeil hc htrace

/-! ### Concrete arithmetic regressions -/

namespace FilteredFibreModel

/-- Restricting a bottom-initial two-step flag to `S` gives the same weighted
rank formula as a bottom-initial two-step flag on `S`. -/
theorem twoStep_bot_comap_weightedRankSum {M : Type*}
    [AddCommGroup M] [Module ℝ M] (S : Submodule ℂ V) {a : ℝ} (ha : 0 < a)
    (x : ℝ → M) :
    ((Flag.twoStep (⊥ : Submodule ℂ V) a ha).comapSubmodule S).weightedRankSum x =
      (a * (Module.finrank ℂ S : ℝ)) • x a := by
  classical
  have hstepZero : (Flag.twoStep (⊥ : Submodule ℂ V) a ha).step 0 = ⊥ := by
    simp [Flag.twoStep, ha]
  have hstepJump : (Flag.twoStep (⊥ : Submodule ℂ V) a ha).step a = ⊤ := by
    simp [Flag.twoStep, ha.not_gt]
  have hlowerZero : (Flag.twoStep (⊥ : Submodule ℂ V) a ha).lower 0 = ⊥ :=
    Flag.twoStep_lower_zero (⊥ : Submodule ℂ V) ha
  have hlowerJump : (Flag.twoStep (⊥ : Submodule ℂ V) a ha).lower a = ⊥ :=
    Flag.twoStep_lower_jump (⊥ : Submodule ℂ V) ha
  have hzero :
      ((Flag.twoStep (⊥ : Submodule ℂ V) a ha).comapSubmodule S).gradedRank 0 = 0 := by
    rw [Mochizuki.comapSubmodule_gradedRank_eq, hstepZero, hlowerZero]
    simp
  have hjump :
      ((Flag.twoStep (⊥ : Submodule ℂ V) a ha).comapSubmodule S).gradedRank a =
        Module.finrank ℂ S := by
    rw [Mochizuki.comapSubmodule_gradedRank_eq, hstepJump, hlowerJump]
    rw [top_inf_eq, bot_inf_eq]
    simp
  unfold Flag.weightedRankSum
  change (∑ b ∈ ({0, a} : Finset ℝ),
    (b * ((((Flag.twoStep (⊥ : Submodule ℂ V) a ha).comapSubmodule S).gradedRank b :
      ℕ) : ℝ)) • x b) = _
  simp [ha.ne, hzero, hjump]

/-- A rank-two fibre with one component, a genuine jump at `1/2`, and unit
paired divisor degree.  Its total weighted correction is one. -/
noncomputable def positiveWeightPlane : FilteredFibreModel (ℂ × ℂ) Unit where
  flag _ := Flag.twoStep ⊥ (1 / 2) (by norm_num)
  divisorDegree _ := 1

theorem positiveWeightPlane_parabolicCorrection :
    positiveWeightPlane.parabolicCorrection = 1 := by
  unfold parabolicCorrection positiveWeightPlane
  rw [Fintype.sum_unique]
  rw [Flag.twoStep_bot_weightedRankSum (V := ℂ × ℂ) (M := ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ => (1 : ℝ))]
  norm_num

theorem positiveWeightPlane_parabolicDegree_zero :
    positiveWeightPlane.parabolicDegree 1 = 0 := by
  rw [parabolicDegree, positiveWeightPlane_parabolicCorrection]
  norm_num

/-- A full initial flag has its only graded jump at zero, even though the
redundant positive endpoint is positive. -/
noncomputable def zeroWeightPlane : FilteredFibreModel (ℂ × ℂ) Unit where
  flag _ := Flag.twoStep ⊤ (1 / 2) (by norm_num)
  divisorDegree _ := 3

theorem zeroWeightPlane_parabolicCorrection :
    zeroWeightPlane.parabolicCorrection = 0 := by
  unfold parabolicCorrection zeroWeightPlane
  rw [Fintype.sum_unique]
  rw [Flag.twoStep_top_weightedRankSum (V := ℂ × ℂ) (M := ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ => (3 : ℝ))]

theorem zeroWeightPlane_parabolicDegree (ordinaryDegree : ℝ) :
    zeroWeightPlane.parabolicDegree ordinaryDegree = ordinaryDegree := by
  rw [parabolicDegree, zeroWeightPlane_parabolicCorrection, sub_zero]

/-- A test-degree assignment giving every induced test object parabolic degree
`-1`.  This is arithmetic test data, not a geometric degree construction. -/
noncomputable def negativeTestOrdinaryDegree (P : FilteredFibreModel V I)
    (S : Submodule ℂ V) : ℝ :=
  (P.induced S).parabolicCorrection - 1

theorem parabolicDegree_negativeTest (P : FilteredFibreModel V I)
    (S : Submodule ℂ V) :
    (P.induced S).parabolicDegree (negativeTestOrdinaryDegree P S) = -1 := by
  unfold parabolicDegree negativeTestOrdinaryDegree
  ring

/-- The positive-weight plane admits the explicit arithmetic stability test
above.  In particular the strict-stability predicate is nonvacuous on a
rank-two fibre. -/
theorem positiveWeightPlane_strictlyStable :
    positiveWeightPlane.StrictlyStable 1
      (negativeTestOrdinaryDegree positiveWeightPlane) := by
  constructor
  · simp
  · intro S hS
    rw [parabolicDegree_negativeTest, positiveWeightPlane_parabolicDegree_zero]
    have hr : (0 : ℝ) < (Module.finrank ℂ S : ℝ) := by
      exact_mod_cast hS.finrank_pos
    simp only [parabolicSlope, zero_div]
    exact div_neg_of_neg_of_pos (by norm_num) hr

/-- The first coordinate line in the plane. -/
noncomputable def coordinateLine : Submodule ℂ (ℂ × ℂ) :=
  (⊤ : Submodule ℂ ℂ).prod ⊥

theorem coordinateLine_properNonzero : ProperNonzeroSubmodule coordinateLine := by
  constructor
  · intro h
    have hx : ((1, 0) : ℂ × ℂ) ∈ coordinateLine := by
      simp [coordinateLine]
    simp [h] at hx
  · intro h
    have hx : ((0, 1) : ℂ × ℂ) ∈ (⊤ : Submodule ℂ (ℂ × ℂ)) :=
      Submodule.mem_top
    rw [← h] at hx
    simp [coordinateLine] at hx

theorem coordinateLine_finrank : Module.finrank ℂ coordinateLine = 1 := by
  unfold coordinateLine
  calc
    _ = Module.finrank ℂ
        (↥(⊤ : Submodule ℂ ℂ) × ↥(⊥ : Submodule ℂ ℂ)) :=
      LinearEquiv.finrank_eq (Flag.submoduleProdEquiv _ _)
    _ = 1 := by simp

/-- The induced coordinate-line flag has weighted correction `1/2`. -/
theorem positiveWeightPlane_coordinateLine_correction :
    (positiveWeightPlane.induced coordinateLine).parabolicCorrection = 1 / 2 := by
  unfold parabolicCorrection induced positiveWeightPlane
  rw [Fintype.sum_unique]
  rw [twoStep_bot_comap_weightedRankSum (V := ℂ × ℂ) (M := ℝ)
    coordinateLine (by norm_num : (0 : ℝ) < 1 / 2) (fun _ => (1 : ℝ))]
  rw [coordinateLine_finrank]
  norm_num

/-- The quotient carries the other half of the weighted correction. -/
theorem positiveWeightPlane_quotient_coordinateLine_correction :
    (positiveWeightPlane.quotient coordinateLine).parabolicCorrection = 1 / 2 := by
  have h := positiveWeightPlane.parabolicCorrection_induced_add_quotient coordinateLine
  rw [positiveWeightPlane_coordinateLine_correction,
    positiveWeightPlane_parabolicCorrection] at h
  linarith

/-- Numerical form of degree additivity: induced degree `-1`, quotient degree
`1`, and total degree `0`. -/
theorem positiveWeightPlane_quotient_coordinateLine_degree :
    (positiveWeightPlane.quotient coordinateLine).parabolicDegree (3 / 2) = 1 := by
  rw [parabolicDegree, positiveWeightPlane_quotient_coordinateLine_correction]
  norm_num

theorem positiveWeightPlane_coordinateLine_ordinaryDegree :
    negativeTestOrdinaryDegree positiveWeightPlane coordinateLine = -1 / 2 := by
  unfold negativeTestOrdinaryDegree
  rw [positiveWeightPlane_coordinateLine_correction]
  norm_num

/-- A genuine rank-one proper test object in the stable weighted plane has
negative induced parabolic degree. -/
theorem positiveWeightPlane_coordinateLine_degree_neg :
    (positiveWeightPlane.induced coordinateLine).parabolicDegree
      (negativeTestOrdinaryDegree positiveWeightPlane coordinateLine) < 0 :=
  positiveWeightPlane.induced_parabolicDegree_neg_of_strictlyStable
    positiveWeightPlane_strictlyStable positiveWeightPlane_parabolicDegree_zero
    coordinateLine_properNonzero

/-- A numerical instance of the finite Chern--Weil energy comparison. -/
example : 0 < (1 / 4 : ℝ) := by
  apply projectionEnergy_pos_of_degree_neg_of_chernWeil
    (degree := -1) (traceTerm := 0) (energy := 1 / 4) (c := 4)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end FilteredFibreModel

end Mochizuki.Parabolic
