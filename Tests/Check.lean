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

/-! Double-grade tests (Plan A). -/

abbrev checkLineX : Submodule ℂ V2 := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
abbrev checkLineY : Submodule ℂ V2 := LinearMap.ker (LinearMap.fst ℂ ℂ ℂ)
abbrev checkDiag : Submodule ℂ V2 :=
  LinearMap.ker ((LinearMap.fst ℂ ℂ ℂ) - (LinearMap.snd ℂ ℂ ℂ))

lemma mem_checkLineX (z : V2) : z ∈ checkLineX ↔ z.2 = 0 := by
  simp [checkLineX, LinearMap.mem_ker, LinearMap.snd_apply]
lemma mem_checkLineY (z : V2) : z ∈ checkLineY ↔ z.1 = 0 := by
  simp [checkLineY, LinearMap.mem_ker, LinearMap.fst_apply]
lemma mem_checkDiag (z : V2) : z ∈ checkDiag ↔ z.1 = z.2 := by
  simp [checkDiag, LinearMap.mem_ker, sub_eq_zero]

lemma checkLineX_ne_checkLineY : checkLineX ≠ checkLineY := by
  intro h
  have : ((1, 0) : V2) ∈ checkLineY := by rw [← h]; exact (mem_checkLineX _).mpr rfl
  exact one_ne_zero ((mem_checkLineY _).mp this)

lemma checkLineX_ne_checkDiag : checkLineX ≠ checkDiag := by
  intro h
  have : ((1, 1) : V2) ∈ checkLineX := by rw [h]; exact (mem_checkDiag _).mpr rfl
  exact one_ne_zero ((mem_checkLineX _).mp this)

lemma checkLineY_ne_checkDiag : checkLineY ≠ checkDiag := by
  intro h
  have : ((1, 1) : V2) ∈ checkLineY := by rw [h]; exact (mem_checkDiag _).mpr rfl
  exact one_ne_zero ((mem_checkLineY _).mp this)

def checkIsCoordLine (b : Module.Basis (Fin 2) ℂ V2) (L : Submodule ℂ V2) : Prop :=
  L = Submodule.span ℂ {b 0} ∨ L = Submodule.span ℂ {b 1}

example (b : Module.Basis (Fin 2) ℂ V2) :
    ¬ (checkIsCoordLine b checkLineX ∧ checkIsCoordLine b checkLineY ∧
      checkIsCoordLine b checkDiag) := by
  rintro ⟨hX, hY, hD⟩
  rcases hX with hX | hX
  · rcases hY with hY | hY
    · exact checkLineX_ne_checkLineY (hX.trans hY.symm)
    · rcases hD with hD | hD
      · exact checkLineX_ne_checkDiag (hX.trans hD.symm)
      · exact checkLineY_ne_checkDiag (hY.trans hD.symm)
  · rcases hY with hY | hY
    · rcases hD with hD | hD
      · exact checkLineY_ne_checkDiag (hY.trans hD.symm)
      · exact checkLineX_ne_checkDiag (hX.trans hD.symm)
    · exact checkLineX_ne_checkLineY (hX.trans hY.symm)

example {a : ℝ} (ha : 0 < a) :
    ∑ t ∈ (Flag.twoStep checkLineX a ha).levels,
      Module.finrank ℂ ((Flag.twoStep checkLineX a ha).Gr t) = 2 := by
  rw [Flag.sum_gradedRank_levels]
  simp [Module.finrank_prod]

example {a : ℝ} (ha : 0 < a) :
    ∑ t ∈ (Flag.twoStep (⊤ : Submodule ℂ V2) a ha).levels,
      Module.finrank ℂ ((Flag.twoStep (⊤ : Submodule ℂ V2) a ha).Gr t) = 2 := by
  rw [Flag.sum_gradedRank_levels]
  simp [Module.finrank_prod]

example {a : ℝ} (ha : 0 < a) :
    ∑ t ∈ (Flag.twoStep (⊥ : Submodule ℂ V2) a ha).levels,
      Module.finrank ℂ ((Flag.twoStep (⊥ : Submodule ℂ V2) a ha).Gr t) = 2 := by
  rw [Flag.sum_gradedRank_levels]
  simp [Module.finrank_prod]

noncomputable example {a : ℝ} (ha : 0 < a) :
    (Flag.twoStep checkLineX a ha).DoubleGr (Flag.twoStep checkLineY a ha) 0 a ≃ₗ[ℂ]
      (Flag.twoStep checkLineY a ha).DoubleGr (Flag.twoStep checkLineX a ha) a 0 :=
  Flag.doubleGrComm _ _ 0 a

noncomputable example {a : ℝ} (ha : 0 < a) :
    (Flag.twoStep checkLineX a ha).DoubleGr (Flag.twoStep (⊤ : Submodule ℂ V2) a ha) 0 a ≃ₗ[ℂ]
      (Flag.twoStep (⊤ : Submodule ℂ V2) a ha).DoubleGr (Flag.twoStep checkLineX a ha) a 0 :=
  Flag.doubleGrComm _ _ 0 a

#print axioms Mochizuki.Flag.doubleGrComm
#print axioms Mochizuki.Flag.sum_gradedRank_levels

/-! Scalar removable-singularity/factorization checks (Plan D). -/

example : GrowthBoundAtZero (fun z : ℂ => z ^ (-2 : ℤ)) (-2) := by
  simpa using growthBoundAtZero_zpow_of_le (n := -2) (q := -2) (by norm_num)

example : GrowthBoundAtZero (fun z : ℂ => z) (1 / 2 : ℝ) := by
  simpa using growthBoundAtZero_zpow_of_le (n := 1) (q := 1 / 2) (by norm_num)

#print axioms Mochizuki.growthBound_iff_hasHolomorphicFactor
#print axioms Mochizuki.growthBoundAtZero_iff_littleOGrowthBoundAtZero

example : HasHolomorphicFactorAtZero (fun z : ℂ => z ^ (-2 : ℤ)) (-2) :=
  (growthBound_iff_hasHolomorphicFactor (holomorphicOnPuncturedAtZero_zpow (-2))).mp
    (growthBoundAtZero_zpow_of_le (n := -2) (q := -2) (by norm_num))

example : HasHolomorphicFactorAtZero (fun z : ℂ => z) (1 / 2 : ℝ) := by
  have hgb : GrowthBoundAtZero (fun z : ℂ => z) (1 / 2) := by
    simpa using growthBoundAtZero_zpow_of_le (n := 1) (q := 1 / 2) (by norm_num)
  have hf : HolomorphicOnPuncturedAtZero (fun z : ℂ => z) :=
    Filter.Eventually.of_forall fun _ => differentiableAt_id
  exact (growthBound_iff_hasHolomorphicFactor hf).mp hgb

#print axioms Mochizuki.growthBoundAtZero_update_zero
#print axioms Mochizuki.hasHolomorphicFactorAtZero_update_zero

/-! Adapted-basis tests (Plan A). -/

noncomputable abbrev checkTwoBasis : Module.Basis (Fin 2) ℂ V2 := Module.Basis.finTwoProd ℂ

noncomputable example {a : ℝ} (ha : 0 < a) :
    (Flag.twoStep (Submodule.span ℂ (checkTwoBasis '' ({0} : Set (Fin 2)))) a ha).IsAdaptedBasis
      checkTwoBasis
      (fun i => if i ∈ ({0} : Set (Fin 2)) then 0 else a) :=
  Flag.twoStep_isAdaptedBasis checkTwoBasis _ ha

noncomputable example {a : ℝ} (ha : 0 < a) :
    (Flag.twoStep (Submodule.span ℂ (checkTwoBasis '' ({0} : Set (Fin 2)))) a ha).DoubleGr
      (Flag.twoStep (Submodule.span ℂ (checkTwoBasis '' ({1} : Set (Fin 2)))) a ha) 0 a ≃ₗ[ℂ]
      Submodule.span ℂ (checkTwoBasis '' {i : Fin 2 |
        (if i ∈ ({0} : Set (Fin 2)) then (0 : ℝ) else a) = 0 ∧
          (if i ∈ ({1} : Set (Fin 2)) then (0 : ℝ) else a) = a}) :=
  Flag.doubleGrEquivSpanExact _ _ checkTwoBasis _ _
    (Flag.twoStep_isAdaptedBasis checkTwoBasis _ ha)
    (Flag.twoStep_isAdaptedBasis checkTwoBasis _ ha) 0 a

noncomputable example {a : ℝ} (ha : 0 < a) :
    Module.finrank ℂ
        ((Flag.twoStep (Submodule.span ℂ (checkTwoBasis '' ({0} : Set (Fin 2)))) a ha).DoubleGr
          (Flag.twoStep (Submodule.span ℂ (checkTwoBasis '' ({1} : Set (Fin 2)))) a ha) 0 a) =
      Module.finrank ℂ (Submodule.span ℂ (checkTwoBasis '' {i : Fin 2 |
        (if i ∈ ({0} : Set (Fin 2)) then (0 : ℝ) else a) = 0 ∧
          (if i ∈ ({1} : Set (Fin 2)) then (0 : ℝ) else a) = a})) :=
  Flag.doubleRank_eq_finrank_adapted _ _ checkTwoBasis _ _
    (Flag.twoStep_isAdaptedBasis checkTwoBasis _ ha)
    (Flag.twoStep_isAdaptedBasis checkTwoBasis _ ha) 0 a

#print axioms Mochizuki.basis_quotientSpanEquiv_spanDiff
#print axioms Mochizuki.Flag.doubleGrEquivSpanExact
#print axioms Mochizuki.Flag.doubleRank_eq_finrank_adapted

#print axioms Mochizuki.Flag.activeLevels_eq_of_gradedEquivBetween
#print axioms Mochizuki.Flag.sum_gradedRank_activeLevels
#print axioms Mochizuki.cutWeight_add_one
#print axioms Mochizuki.cutSpectrum_idempotent

/-! Pointwise surface energy identity (Plan F). -/

private def testCoeff (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 1 then 1
  else if i = 2 ∧ j = 3 then -1
  else if i = 1 ∧ j = 0 then -1
  else if i = 3 ∧ j = 2 then 1
  else 0

noncomputable def testPrimitiveI : PrimitiveUnitaryForm 1 where
  F := fun i j => Matrix.of fun _ _ => (testCoeff i j : ℂ) * Complex.I
  skew := by
    intro i j
    ext a b
    fin_cases i <;> fin_cases j <;> simp [testCoeff, Matrix.neg_apply]
  skewHermitian := by
    intro i j
    ext a b
    fin_cases i <;> fin_cases j <;> simp [testCoeff, Complex.conj_I, Matrix.neg_apply]
  type11_a := by ext a b; simp [testCoeff]
  type11_b := by ext a b; simp [testCoeff]
  primitive := by ext a b; simp [testCoeff]

@[simp] theorem testPrimitiveI_norm : pointwiseNormSq testPrimitiveI.F = 2 := by
  simp [pointwiseNormSq, testPrimitiveI, matrixNormSq, Matrix.trace_fin_one, Matrix.mul_apply,
    testCoeff]
  norm_num

@[simp] theorem testPrimitiveI_traceTop : traceTopCoeff testPrimitiveI.F = 2 := by
  simp [traceTopCoeff, testPrimitiveI, Matrix.trace_fin_one, Matrix.mul_apply, testCoeff]

example : traceTopCoeff testPrimitiveI.F = (pointwiseNormSq testPrimitiveI.F : ℂ) :=
  PrimitiveUnitaryForm.traceTopCoeff_eq_pointwiseNormSq testPrimitiveI

#print axioms Mochizuki.PrimitiveUnitaryForm.traceTopCoeff_eq_pointwiseNormSq
#print axioms Mochizuki.matrixNormSq_nonneg
#print axioms Mochizuki.matrixNormSq_eq_zero_iff

/-! Multi-grade tests (Plan A). -/

noncomputable def checkMultiFlags {a : ℝ} (ha : 0 < a) : Fin 2 → Flag V2 :=
  fun j => Flag.twoStep (Submodule.span ℂ (checkTwoBasis '' {i : Fin 2 | i = j})) a ha

noncomputable example {a : ℝ} (ha : 0 < a) :
    Flag.MultiGr (checkMultiFlags ha) (fun j : Fin 2 => if j = 0 then (0 : ℝ) else a) ≃ₗ[ℂ]
      Submodule.span ℂ (checkTwoBasis '' {i : Fin 2 |
        ∀ j : Fin 2, (if i = j then (0 : ℝ) else a) = (if j = 0 then 0 else a)}) :=
  Flag.multiGrEquivSpanExact (checkMultiFlags ha) checkTwoBasis
    (fun j i => if i = j then 0 else a)
    (fun _ => Flag.twoStep_isAdaptedBasis checkTwoBasis _ ha) _

#print axioms Mochizuki.Flag.multiGrEquivSpanExact
#print axioms Mochizuki.Flag.multiLower_eq_span_of_isAdaptedBasis

/-! Measure-theoretic zero-energy rigidity (Plan F). -/

#print axioms Mochizuki.continuousOn_eq_zero_of_setIntegral_eq_zero

/-! Parabolic Chern-data and rank combinatorics checks (Plan C / Plan A). -/

#print axioms Mochizuki.Parabolic.ChernDatum.orderedPairClassSum_eq_two_smul_unordered
#print axioms Mochizuki.Parabolic.ChernDatum.B_of_unweighted
#print axioms Mochizuki.Parabolic.ChernDatum.C_directSum
#print axioms Mochizuki.Parabolic.ChernDatum.B_directSum
#print axioms Mochizuki.Parabolic.lineDatum_B_eq_half_C_sq
#print axioms Mochizuki.Parabolic.concreteInterface_evalB
#print axioms Mochizuki.Flag.sum_doubleRank_right
#print axioms Mochizuki.Flag.sum_doubleRank_total
#print axioms Mochizuki.orderedPairCoeff_eq_two_mul_unordered


/-! One-variable growth lattice (Plan D). -/

#print axioms Mochizuki.weightedSectionGrowth_iff_growthBoundAtZero
#print axioms Mochizuki.weightedSectionGrowth_iff_hasHolomorphicFactor
#print axioms Mochizuki.weightedSectionGrowth_hasHolomorphicFactor


/-! Local rank-one Chern connection sign check (Plan B). -/

example : chernCoeff (rankOneMetric 1) 1 = 1 := by
  simpa using chernCoeff_rankOneMetric (a := 1) (z := 1) one_ne_zero

example : chernCoeff (fun _ : ℂ => (1 : ℝ)) Complex.I = 0 := by
  simp

#print axioms Mochizuki.chernCoeff_rankOneMetric
#print axioms Mochizuki.partialZ_rankOneMetric_cast
#print axioms Mochizuki.chernCoeff_const


/-! Parabolic Chern weight-shift and refinement laws. -/

#print axioms Mochizuki.Parabolic.ChernLaws.parC_shift
#print axioms Mochizuki.Parabolic.ChernLaws.parB_shift
#print axioms Mochizuki.Parabolic.ChernLaws.parC_of_refines
#print axioms Mochizuki.Parabolic.ChernLaws.parB_of_refines
#print axioms Mochizuki.Parabolic.ChernLaws.parB_eq_half_cup_parC_parC_rankOne
#print axioms Mochizuki.Parabolic.ChernLaws.half_ordered_eq_unordered

#print axioms Mochizuki.PrimitiveUnitaryForm.pointwiseNormSq_nonneg
#print axioms Mochizuki.PrimitiveUnitaryForm.pointwiseNormSq_eq_zero_iff
#print axioms Mochizuki.PrimitiveUnitaryForm.traceTopCoeff_eq_zero_iff


/-! Flag-to-Chern rank adapter checks. -/

#print axioms Mochizuki.Flag.prod_gradedRank
#print axioms Mochizuki.Flag.prod_doubleRank
#print axioms Mochizuki.Flag.prod_weightedRankSum
#print axioms Mochizuki.Flag.prod_weightedSqRankSum


#print axioms Mochizuki.primitiveForm_eq_zero_of_integral_energy_eq_zero
#print axioms Mochizuki.primitiveForm_traceTopCoeff_eq_zero_of_integral_energy_eq_zero


#print axioms Mochizuki.latticeOrder_mono_left
#print axioms Mochizuki.latticeOrder_antitone_right
#print axioms Mochizuki.latticeOrder_shift


/-! Local holomorphic section sheaf and gluing (Plan B). -/

noncomputable def testSheafSection : holomorphicSections (E := ℂ) (F := ℂ) Set.univ :=
  ⟨fun z => z.1, ⟨id, differentiableOn_id, fun _ => rfl⟩⟩

example (z : ((Set.univ ∪ Set.univ : Set ℂ) : Set ℂ)) :
    (holomorphicGlue isOpen_univ isOpen_univ testSheafSection testSheafSection
      (by intro x; rfl)).1 z = z.1 := by
  rcases z.2 with hz | hz
  · have h := holomorphicGlue_apply_of_mem_left isOpen_univ isOpen_univ
      testSheafSection testSheafSection (by intro x; rfl) hz
    simpa [testSheafSection] using h
  · have h := holomorphicGlue_apply_of_mem_right isOpen_univ isOpen_univ
      testSheafSection testSheafSection (by intro x; rfl) hz
    simpa [testSheafSection] using h

#print axioms Mochizuki.holomorphicGlue
#print axioms Mochizuki.eq_holomorphicGlue_on


#print axioms Mochizuki.lineFrameChange
#print axioms Mochizuki.lineFrameChange_trans

#print axioms Mochizuki.leibnizOperator_mul
#print axioms Mochizuki.chernLeibniz_rankOne_frame


#print axioms Mochizuki.Parabolic.parabolicSlope_lt_zero_iff
#print axioms Mochizuki.Parabolic.CohomologyArithmeticInterface.parabolicDegree_eq_zero_of_C_eq_zero
#print axioms Mochizuki.Parabolic.strictSlopeInequality_iff_degree_neg_at_C_zero


/-! One-variable logarithmic connection lattice shift. -/

#print axioms Mochizuki.logNabla_zpow_mul
#print axioms Mochizuki.logNabla_add
#print axioms Mochizuki.logNabla_smul
#print axioms Mochizuki.logResidue_shift
#print axioms Mochizuki.differentiableAt_logCoeff_sub_iff


/-! One-coordinate logarithmic forms and residue invariance (Plan B). -/

#print axioms Mochizuki.deriv_simpleZeroCoord_zero
#print axioms Mochizuki.logResidue_pullback
#print axioms Mochizuki.logForm_coordinate_change


/-! Conditional Plan F BG and equality conclusions. -/

#print axioms Mochizuki.parabolicBG_nonpos_of_chernWeil
#print axioms Mochizuki.surfaceCurvature_zero_of_chernWeil_eq_zero

#print axioms Mochizuki.logResidue_gauge
#print axioms Mochizuki.logNabla_gauge


/-! Punctured bidisc growth and factorization statements. -/

#print axioms Mochizuki.MultiVariableTests.bidiscGrowthBoundAtZero_zpow_mul_zpow
#print axioms Mochizuki.MultiVariableTests.hasBidiscHolomorphicFactorAtZero_zpow_mul_zpow
#print axioms Mochizuki.MultiVariableTests.negative_monomial_arbitrary_axes
#print axioms Mochizuki.MultiVariableTests.not_hasBidiscHolomorphicFactorAtZero_normRpowCounterexample

/-! Rank-one boundary packaging (Plan D / PK Definition 5.1(iii)). -/

#print axioms Mochizuki.rankOne_growth_lattice_iff
#print axioms Mochizuki.rankOne_lattice_and_connection

/-! Local-to-global gluing for parameterized z-factorizations (Plan D). -/

namespace GluingChecks

open Set Metric Filter Topology
open scoped Topology
open Mochizuki.MultiVariableRemovable

private def testG : ℂ × ℂ → ℂ := fun p => p.2 + 1

private noncomputable def testF : ℂ × ℂ → ℂ := fun p => p.1 ^ (3 : ℤ) * testG p

private lemma testG_differentiableOn (ρ : ℝ) (U : Set ℂ) :
    DifferentiableOn ℂ testG (zDiscProd ρ U) := by
  have h1 : DifferentiableOn ℂ (fun p : ℂ × ℂ => p.2) (zDiscProd ρ U) :=
    differentiableOn_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (s := zDiscProd ρ U)
  have h2 : DifferentiableOn ℂ (fun _ : ℂ × ℂ => (1 : ℂ)) (zDiscProd ρ U) :=
    differentiableOn_const (𝕜 := ℂ) (E := ℂ × ℂ) (F := ℂ)
      (s := zDiscProd ρ U) (1 : ℂ)
  exact h1.add h2

private noncomputable def testD1 : LocalFactor testF 3 1 (Metric.ball (0 : ℂ) 1) where
  g := testG
  pos_radius := by norm_num
  isOpen_param := Metric.isOpen_ball
  holo := testG_differentiableOn 1 _
  eq_on_punctured := by
    intro z w hz hz0 hw
    rfl

private noncomputable def testD2 : LocalFactor testF 3 2 (Metric.ball (0 : ℂ) 2) where
  g := testG
  pos_radius := by norm_num
  isOpen_param := Metric.isOpen_ball
  holo := testG_differentiableOn 2 _
  eq_on_punctured := by
    intro z w hz hz0 hw
    rfl

example : testD1.g ((0 : ℂ), (1 / 2 : ℂ)) = testD2.g ((0 : ℂ), (1 / 2 : ℂ)) := by
  apply testD1.compat testD2
  all_goals norm_num [Metric.mem_ball]

private noncomputable def testDUniv : LocalFactor testF 3 1 (univ : Set ℂ) where
  g := testG
  pos_radius := by norm_num
  isOpen_param := isOpen_univ
  holo := testG_differentiableOn 1 _
  eq_on_punctured := by intro z w hz hz0 hw; rfl

example :
    ∃ ρ > 0, ∃ V : Set ℂ, IsOpen V ∧
      Metric.closedBall (0 : ℂ) (1 / 2) ⊆ V ∧ V ⊆ (univ : Set ℂ) ∧
      ∃ g : ℂ × ℂ → ℂ,
        DifferentiableOn ℂ g (zDiscProd ρ V) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) ρ, z ≠ 0 → ∀ w ∈ V,
          testF (z, w) = z ^ (3 : ℤ) * g (z, w) := by
  refine exists_uniform_glue_on_compact (f := testF) (N := 3) (Ω := univ)
    (K := Metric.closedBall (0 : ℂ) (1 / 2)) (isCompact_closedBall _ _) (by simp) ?_
  intro w _
  exact ⟨⟨1, univ, testDUniv, by simp, by intro x _; simp⟩⟩

end GluingChecks

#print axioms Mochizuki.MultiVariableRemovable.LocalFactor.compat
#print axioms Mochizuki.MultiVariableRemovable.glueFamily_differentiableOn
#print axioms Mochizuki.MultiVariableRemovable.eq_glueFamily_on_domain
#print axioms Mochizuki.MultiVariableRemovable.exists_global_glue_of_local_common_radius
#print axioms Mochizuki.MultiVariableRemovable.exists_uniform_glue_of_compact
#print axioms Mochizuki.MultiVariableRemovable.exists_uniform_glue_on_compact

/-! Flag-extracted parabolic Chern datum checks (Plan C). -/

namespace FlagChernChecks

open Mochizuki
open Mochizuki.Parabolic

private noncomputable abbrev testFlag : Flag ℂ :=
  Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 : ℝ) zero_lt_one

private noncomputable abbrev testFlagDatum :
    ChernDatum (I := Unit)
      (flagLevels (I := Unit) (fun _ => testFlag))
      (fun _ _ => Equiv.refl Unit) ℝ ℝ :=
  flagChernDatum (I := Unit) (V := ℂ) (fun _ => testFlag)
    (0 : ℝ) (0 : ℝ) (fun _ => 0) (fun _ _ => 0)
    (fun _ _ _ => 0) (by intro i j z; rfl)

example :
    ∑ a ∈ flagLevels (I := Unit) (fun _ => testFlag) (),
        testFlagDatum.r () a = 1 := by
  have h := flagChernDatum_sum_r (I := Unit) (V := ℂ) (fun _ => testFlag)
    (0 : ℝ) (0 : ℝ) (fun _ => 0) (fun _ _ => 0)
    (fun _ _ _ => 0) (by intro i j z; rfl) ()
  change ∑ a ∈ flagLevels (I := Unit) (fun _ => testFlag) (),
      testFlag.gradedRank a = 1
  simpa using h

example : testFlagDatum.C = 0 := by
  change (flagChernDatum (I := Unit) (V := ℂ) (fun _ => testFlag)
    (0 : ℝ) (0 : ℝ) (fun _ => 0) (fun _ _ => 0)
    (fun _ _ _ => 0) (by intro i j z; rfl)).C = 0
  rw [flagChernDatum_C]
  simp [Flag.weightedRankSum]

end FlagChernChecks

#print axioms Mochizuki.Parabolic.flagChernDatum
#print axioms Mochizuki.Parabolic.flagChernDatum_r
#print axioms Mochizuki.Parabolic.flagChernDatum_r2
#print axioms Mochizuki.Parabolic.flagChernDatum_sum_r
#print axioms Mochizuki.Parabolic.flagChernDatum_sum_r2
#print axioms Mochizuki.Parabolic.flagChernDatum_sum_r2_right
#print axioms Mochizuki.Parabolic.flagChernDatum_C
#print axioms Mochizuki.Parabolic.flagChernDatum_diagTerm
#print axioms Mochizuki.Parabolic.flagChernDatum_B

/-! Parameterized growth quantifier normal forms (Plan D). -/

#print axioms Mochizuki.growthCompactUniform_iff_locallyUniform
#print axioms Mochizuki.growthCompactUniform_iff_locallyUniformStrong
#print axioms Mochizuki.growthGlobalUniform_iff_compactUniform_of_isCompact
#print axioms Mochizuki.growthFiberAt_iff_growthBoundAtZero
#print axioms Mochizuki.growthFiberAt_iff_littleO
#print axioms Mochizuki.growthFiberAt_iff_hasHolomorphicFactorAtZero
#print axioms Mochizuki.GrowthCompactUniform.inv_zpow_mul
#print axioms Mochizuki.GrowthCompactUniform.inv_zpow_eventually_lt
#print axioms Mochizuki.GrowthLocallyUniform.inv_zpow_eventually_lt
#print axioms Mochizuki.growthFiberwise_badFunction
#print axioms Mochizuki.not_growthCompactUniform_badFunction
#print axioms Mochizuki.growthCompactUniform_test_param_mul

/-! Two-coordinate logarithmic connection lattice shifts (Plan B/D). -/

#print axioms Mochizuki.partialZ1
#print axioms Mochizuki.partialZ2
#print axioms Mochizuki.logNablaFirst_zpow_mul_zpow
#print axioms Mochizuki.logNablaSecond_zpow_mul_zpow
#print axioms Mochizuki.logNablaPair_zpow_mul_zpow
#print axioms Mochizuki.logNablaFirst_zpow_mul_one
#print axioms Mochizuki.logNablaSecond_zpow_one
#print axioms Mochizuki.logResiduePair_shift

/-! Higher-rank holomorphic frame changes (Plan B). -/

namespace VectorBundleChecks

open Mochizuki

private noncomputable def scalarOne :
    MatrixFrameChange (r := 2) (U := (Set.univ : Set ℂ)) :=
  MatrixFrameChange.scalar 2 (fun _ : ℂ => (1 : ℂ))
    (differentiableOn_const (𝕜 := ℂ) (s := Set.univ) (1 : ℂ))
    (by intro x hx; norm_num)

noncomputable example :
    MatrixFrameChange (r := 2) (U := (Set.univ : Set ℂ)) :=
  MatrixFrameChange.comp scalarOne scalarOne

noncomputable example :
    (scalarOne.toLinearEquiv).trans scalarOne.toLinearEquiv =
      (MatrixFrameChange.comp scalarOne scalarOne).toLinearEquiv :=
  MatrixFrameChange.toLinearEquiv_trans scalarOne scalarOne

end VectorBundleChecks

#print axioms Mochizuki.MatrixFrameChange.toLinearEquiv
#print axioms Mochizuki.MatrixFrameChange.comp
#print axioms Mochizuki.MatrixFrameChange.scalar
#print axioms Mochizuki.MatrixFrameChange.toLinearEquiv_apply
#print axioms Mochizuki.MatrixFrameChange.toLinearEquiv_trans
#print axioms Mochizuki.MatrixFrameChange.diagonal

/-! Finite-coordinate monomial algebra and factor iteration (Plan D). -/

#print axioms Mochizuki.norm_coordinateMonomial
#print axioms Mochizuki.differentiableAt_coordinateMonomial
#print axioms Mochizuki.differentiableOn_coordinateMonomial_puncturedPolyball
#print axioms Mochizuki.finGrowthBoundAtZero_coordinateMonomial_of_le
#print axioms Mochizuki.hasFinHolomorphicFactorAtZero_coordinateMonomial
#print axioms Mochizuki.factor_cons
#print axioms Mochizuki.factor_cons_ceil
#print axioms Mochizuki.factor_two
#print axioms Mochizuki.finGrowthBoundAtZero_updateCoordinateAxes
#print axioms Mochizuki.hasFinHolomorphicFactorAtZero_updateCoordinateAxes
#print axioms Mochizuki.negative_coordinateMonomial_growth
#print axioms Mochizuki.fractional_coordinateMonomial_factor

/-! Intersection of one-component growth lattices with the original extension (Plan C). -/

#print axioms Mochizuki.HasHolomorphicExtensionAtZero.holomorphicOnPuncturedAtZero
#print axioms Mochizuki.growthBoundAtZero_of_holomorphicOnBall_of_nonpos
#print axioms Mochizuki.weightedSectionGrowth_inter_holomorphic_iff
#print axioms Mochizuki.weightedSectionGrowth_inter_holomorphic_exponent

/-! Two-coordinate logarithmic forms and SNC residue invariance (Plan B). -/

#print axioms Mochizuki.sncUnitMap
#print axioms Mochizuki.unitPullbackFirst_origin
#print axioms Mochizuki.unitPullbackSecond_origin
#print axioms Mochizuki.logResidue2_unitPullback
#print axioms Mochizuki.scalePullback_residue
#print axioms Mochizuki.scalePullback_differentiable
#print axioms Mochizuki.unitPullback_differentiable

/-! Multi-index growth lattice periodicity (Plan C). -/

#print axioms Mochizuki.coordinateMonomial_ne_zero
#print axioms Mochizuki.finGrowthBoundAtZero_coordinateMonomial_mul_iff
#print axioms Mochizuki.multiWeightedSectionGrowth_monomial_shift
#print axioms Mochizuki.multiLatticeFactor_monomial_shift

/-! Projective-line two-chart line bundle section model (Plan B exit test). -/

#print axioms Mochizuki.projLineSections
#print axioms Mochizuki.projLineSections_compat
#print axioms Mochizuki.projLineMonomialSection
#print axioms Mochizuki.projLineMonomialSection_zero_ne
#print axioms Mochizuki.projLineLinearSectionMap
#print axioms Mochizuki.projLineLinearSectionMap_injective

/-! Induced flags on submodules and quotients (Plan C). -/

#print axioms Mochizuki.Flag.comapSubmodule
#print axioms Mochizuki.Flag.quotient
#print axioms Mochizuki.Flag.quotient_lower
#print axioms Mochizuki.Flag.comapSubmodule_lower_le
#print axioms Mochizuki.Flag.comapSubmodule_step_map
#print axioms Mochizuki.Flag.twoStep_comapSubmodule_levels
#print axioms Mochizuki.finrank_map_mkQ_add_finrank_inf
#print axioms Mochizuki.quotient_gradedRank_eq_sub
#print axioms Mochizuki.quotient_gradedRank_eq
#print axioms Mochizuki.Flag.lower_eq_step_of_isMax
#print axioms Mochizuki.Flag.comapSubmodule_lower
#print axioms Mochizuki.Flag.map_subtype_comap_eq_inf
#print axioms Mochizuki.comapSubmodule_gradedRank_eq
#print axioms Mochizuki.gradedRank_comapSubmodule_add_quotient
#print axioms Mochizuki.weightedRankSum_comapSubmodule_add_quotient
#print axioms Mochizuki.weightedSqRankSum_comapSubmodule_add_quotient

/-! Unitary invariance of curvature norms and primitive forms (Plan F). -/

#print axioms Mochizuki.matrixNormSq_conj_unitary
#print axioms Mochizuki.PrimitiveUnitaryForm.conjugate
#print axioms Mochizuki.PrimitiveUnitaryForm.pointwiseNormSq_conjugate
#print axioms Mochizuki.PrimitiveUnitaryForm.traceTopCoeff_conjugate

/-! Zero Higgs graded residues (Plan E algebraic core). -/

#print axioms Mochizuki.HasEigenbasis
#print axioms Mochizuki.hasEigenbasis_zero
#print axioms Mochizuki.Flag.preserves_zero
#print axioms Mochizuki.Flag.gradedMap_zero
#print axioms Mochizuki.Flag.zeroHiggs_gradedResidue_hasEigenbasis

/-! Rank-one residue sequence exactness (Plan B). -/

#print axioms Mochizuki.growthBoundAtZero_one_of_differentiableAt_zero_eq_zero
#print axioms Mochizuki.logResidue_zero_iff_factor_holomorphic
#print axioms Mochizuki.logResidue_form_zero_iff_factor_holomorphic

/-! Two-chart vector bundle section transition model (Plan B). -/

#print axioms Mochizuki.MatrixFrameChange.identity
#print axioms Mochizuki.MatrixFrameChange.matrixAt_identity
#print axioms Mochizuki.MatrixFrameChange.toLinearEquiv_identity_apply
#print axioms Mochizuki.twoChartBundleSections
#print axioms Mochizuki.twoChartBundleSections_transition
#print axioms Mochizuki.twoChartBundleSections_trivial

/-! Multi-variable removable singularity and punctured-bidisc factorization (Plan D). -/

#print axioms Mochizuki.exists_holomorphic_factor_on_ball_of_one_bound
#print axioms Mochizuki.differentiableOn_doubleCauchyTransform
#print axioms Mochizuki.doubleCauchyTransform_eq_of_scalar_formulas
#print axioms Mochizuki.exists_joint_factor_mixed
#print axioms Mochizuki.exists_joint_factor_punctured_bidisc

/-! Two-variable boundary bridge to the exact Plan D predicates. -/

#print axioms Mochizuki.MultiVariableTests.hasBidiscHolomorphicFactorAtZero_of_bidiscGrowthBoundAtZero
#print axioms Mochizuki.MultiVariableTests.bidiscGrowthBoundAtZero_of_hasBidiscHolomorphicFactorAtZero
#print axioms Mochizuki.MultiVariableTests.bidiscGrowthBoundAtZero_iff_hasBidiscHolomorphicFactorAtZero

/-! Two-component weighted bidisc lattices (Plan D). -/

#print axioms Mochizuki.BidiscWeightedSectionGrowth
#print axioms Mochizuki.mul_two_rpow_neg_le_iff
#print axioms Mochizuki.bidiscWeightedSectionGrowth_iff_bidiscGrowthBoundAtZero
#print axioms Mochizuki.bidiscWeightedSectionGrowth_iff_factor

/-! Two-component rank-one boundary packaging (Plan D). -/

#print axioms Mochizuki.twoComponent_lattice_and_connection
#print axioms Mochizuki.twoComponent_residuePair_shift
#print axioms Mochizuki.twoComponent_lattice_and_connection_zero_weight

/-! Compact-parameter global removable theorem (Plan D synthesis). -/

#print axioms Mochizuki.exists_localFactorAt_of_growthLocallyUniformStrong
#print axioms Mochizuki.exists_uniform_factor_on_compact

/-! Parameterized intersection with the original holomorphic extension. -/

#print axioms Mochizuki.uniformPuncturedGrowth_of_holomorphicOnBall_of_nonpos
#print axioms Mochizuki.uniformPuncturedGrowth_inter_holomorphic_iff

/-! Plan E trace normalization and scalar Poisson reduction. -/

#print axioms Mochizuki.ScalarContraction
#print axioms Mochizuki.SolvesTracePoisson
#print axioms Mochizuki.trace_correctedContraction_of_solvesTracePoisson
#print axioms Mochizuki.traceFree_correctedContraction
#print axioms Mochizuki.laplacian_eq_real_of_solvesTracePoisson
#print axioms Mochizuki.integral_real_trace_eq_of_solvesTracePoisson
#print axioms Mochizuki.scaledMetric_bounds_of_boundedScalar
#print axioms Mochizuki.polynomialScalarContraction
#print axioms Mochizuki.realPolynomial_rankOne_solvesTracePoisson
#print axioms Mochizuki.realPolynomial_rankOne_correctedContraction
#print axioms Mochizuki.unitInterval_scaledMetric_bounds

/-! Plan E Proposition 6.1 parameter assembly and examples. -/

#print axioms Mochizuki.Prop61.extendedGap_pos
#print axioms Mochizuki.Prop61.extendedGap_le_one
#print axioms Mochizuki.Prop61.exists_interior_cut
#print axioms Mochizuki.Prop61.cutWeight_add_intCast
#print axioms Mochizuki.Prop61.extendedGap_activeLevels_insertLevel
#print axioms Mochizuki.Prop61.exists_reciprocal_epsilon_extendedGap
#print axioms Mochizuki.Prop61.gradedSemisimple_zero
#print axioms Mochizuki.Prop61.ZeroHiggsProp61Data.nonAnalytic_hypotheses
#print axioms Mochizuki.Prop61.einsteinConstant_eq_zero_of_degree_eq_zero
#print axioms Mochizuki.Prop61.positiveFlag_activeLevels
#print axioms Mochizuki.Prop61.zeroWeightFlag_activeLevels
#print axioms Mochizuki.Prop61.extendedGap_positive_example
#print axioms Mochizuki.Prop61.extendedGap_zero_example
#print axioms Mochizuki.Prop61.positiveData_gapCondition
#print axioms Mochizuki.Prop61.positiveData_nonAnalyticWitness

/-! Plan E filtered-fibre stability and conditional energy comparison. -/

#print axioms Mochizuki.Parabolic.FilteredFibreModel.parabolicDegree_induced_add_quotient
#print axioms Mochizuki.Parabolic.parabolicSlope_lt_iff_mul_lt
#print axioms Mochizuki.Parabolic.FilteredFibreModel.induced_parabolicDegree_neg_of_strictlyStable
#print axioms Mochizuki.Parabolic.FilteredFibreModel.quotient_parabolicDegree_pos_of_strictlyStable
#print axioms Mochizuki.Parabolic.FilteredFibreModel.projectionEnergy_pos_of_strictlyStable_of_chernWeil
#print axioms Mochizuki.Parabolic.FilteredFibreModel.positiveWeightPlane_strictlyStable
#print axioms Mochizuki.Parabolic.FilteredFibreModel.positiveWeightPlane_coordinateLine_correction
#print axioms Mochizuki.Parabolic.FilteredFibreModel.positiveWeightPlane_quotient_coordinateLine_degree

/-! Plan E initial singular Hermitian metric in a split surface chart. -/

#print axioms Mochizuki.rankOneMetric_eq_norm_rpow
#print axioms Mochizuki.productInitialNorm_sq
#print axioms Mochizuki.productInitialMetric_pos
#print axioms Mochizuki.splitInitialMatrixComplex_isHermitian
#print axioms Mochizuki.splitInitialMatrixComplex_mulVec_form
#print axioms Mochizuki.splitInitialMatrix_det_pos
#print axioms Mochizuki.splitInitialForm_pos
#print axioms Mochizuki.contDiffAt_productInitialMetric
#print axioms Mochizuki.chernCoeffFirst_productInitialMetric
#print axioms Mochizuki.chernCoeffSecond_productInitialMetric
#print axioms Mochizuki.smoothChernCurvature_productInitialMetric
#print axioms Mochizuki.bidiscWeightedSectionGrowth_iff_factor_initialNorm

/-! Plan E Simpson zero-Higgs output interface. -/

#print axioms Mochizuki.MutualNormBound.growth_iff
#print axioms Mochizuki.metricWeightedGrowth_iff_of_mutualMetricBound
#print axioms Mochizuki.sqrt_rankOneMetric
#print axioms Mochizuki.weightedSectionGrowth_iff_of_mutualNormBound_rankOneMetric
#print axioms Mochizuki.L2Estimate.eq_zero_on_of_bound_eq_zero
#print axioms Mochizuki.SimpsonIntegralIdentities.fullSquare_normalized_eq
#print axioms Mochizuki.ZeroHiggsSimpsonOutput.contraction_eq_zero_of_trace_eq_zero
#print axioms Mochizuki.conformalFactor_eq_one_of_posDef
#print axioms Mochizuki.metricWeightedGrowth_iff_of_simpsonExistence
#print axioms Mochizuki.flatZeroHiggsSimpsonOutput
#print axioms Mochizuki.flatZeroHiggsSimpsonExistence

/-! Two-chart Cartier divisor line bundles (Plan B/C divisor twists). -/

example : (originCartierSection.1.2.1 ⟨1, by simp [originCartierData]⟩ : ℂ) = 1 :=
  originCartierSection_second_one

example : originCartierData.unit 2 = 2 := rfl

#print axioms Mochizuki.CartierTwoChartData.transition
#print axioms Mochizuki.CartierTwoChartData.transition_matrixAt
#print axioms Mochizuki.CartierTwoChartData.cartierLineSections
#print axioms Mochizuki.CartierTwoChartData.mem_cartierLineSections_iff
#print axioms Mochizuki.CartierTwoChartData.lineSections_transition
#print axioms Mochizuki.CartierTwoChartData.lineSections_apply_overlap
#print axioms Mochizuki.CartierTwoChartData.lineSections_relation
#print axioms Mochizuki.CartierTwoChartData.lineSections_quotient_eq
#print axioms Mochizuki.originCartierData
#print axioms Mochizuki.originCartierSection
#print axioms Mochizuki.originCartierSection_second_one
#print axioms Mochizuki.originCartierSection_nonzero

/-! Explicit finite even cohomology of P¹ × P¹ and Chern arithmetic (Plan C). -/

example : Mochizuki.Parabolic.GlobalCohomology.surfaceCup.cup
    Mochizuki.Parabolic.GlobalCohomology.rulingA
    Mochizuki.Parabolic.GlobalCohomology.rulingB = 1 :=
  Mochizuki.Parabolic.GlobalCohomology.rulingA_mul_rulingB

example : Mochizuki.Parabolic.GlobalCohomology.surfaceLineData.B
    Mochizuki.Parabolic.GlobalCohomology.surfaceCup = 4 :=
  Mochizuki.Parabolic.GlobalCohomology.surfaceLine_B

example : Mochizuki.Parabolic.GlobalCohomology.surfaceDirectSum.B
    Mochizuki.Parabolic.GlobalCohomology.surfaceCup = 13 / 3 :=
  Mochizuki.Parabolic.GlobalCohomology.surfaceDirectSum_B_value

example : Mochizuki.Parabolic.GlobalCohomology.surfaceInterface.parabolicDegree
    Mochizuki.Parabolic.GlobalCohomology.polarization = 25 / 6 :=
  Mochizuki.Parabolic.GlobalCohomology.surfaceInterface_parabolicDegree

#print axioms Mochizuki.Parabolic.GlobalCohomology.Class.instCommRing
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceCup
#print axioms Mochizuki.Parabolic.GlobalCohomology.include2_mul_include2_eq
#print axioms Mochizuki.Parabolic.GlobalCohomology.rulingAClass_sq
#print axioms Mochizuki.Parabolic.GlobalCohomology.rulingBClass_sq
#print axioms Mochizuki.Parabolic.GlobalCohomology.rulingAClass_mul_rulingBClass
#print axioms Mochizuki.Parabolic.GlobalCohomology.topClass_ne_zero
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceLineDatum
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceLineDatum_ch2
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceLineDatum_C
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceLineDatum_B_regression
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceLineDatum_B
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceLineBundleDatum
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceLine_C
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceLine_B
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceLine_C_ne_zero
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceLine_B_ne_zero
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceInterface
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceInterface_evalB
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceInterface_parabolicDegree
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceDirectSum
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceDirectSum_C_add
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceDirectSum_B_add
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceDirectSum_C_value
#print axioms Mochizuki.Parabolic.GlobalCohomology.surfaceDirectSum_B_value
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.datum
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.laws
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.parC_eq_surfaceLineDatum
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.parB_regression
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.parB_eq_surfaceLineDatum
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.bundleLaws
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.bundleParC_eq
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.bundleParB_eq
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.concrete_parC
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.concrete_parB
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.concrete_parDegP
#print axioms Mochizuki.Parabolic.GlobalCohomology.ChernLawsRealization.concrete_parB_ne_zero

/-! Projective-line Cartier divisor line bundles (Plan B/C). -/

example : projLineSections 1 =
    (originProjectiveLineCartierData 1).projCartierSections :=
  projLineSections_one_eq_originCartier

example : (projLineMonomialSection 2 ⟨0, by omega⟩).1 ∈
    (originProjectiveLineCartierData 2).projCartierSections :=
  projLineMonomialSection_mem_cartier 2 ⟨0, by omega⟩

#print axioms Mochizuki.ProjectiveLineCartierData.projCartierSections
#print axioms Mochizuki.ProjectiveLineCartierData.projCartierSections_apply
#print axioms Mochizuki.originProjectiveLineCartierData
#print axioms Mochizuki.projLineSections_natCast_eq_cartier
#print axioms Mochizuki.projLineSections_one_eq_originCartier
#print axioms Mochizuki.projLineMonomialSection_mem_cartier
#print axioms Mochizuki.projLineLinearSection_mem_originCartier

/-! Local algebraic SNC logarithmic residue sequence (Plan B.4). -/

example : Mochizuki.Parabolic.LogResidueModel.evalPoly2 2 3
    (Mochizuki.Parabolic.LogResidueModel.z + Mochizuki.Parabolic.LogResidueModel.w) = 5 := by
  norm_num

example : Mochizuki.Parabolic.LogResidueModel.residue
    Mochizuki.Parabolic.LogResidueModel.sampleForm =
    (Polynomial.C 1, Polynomial.C 2) :=
  Mochizuki.Parabolic.LogResidueModel.sampleForm_residue

example : Function.Injective Mochizuki.Parabolic.LogResidueModel.regularToLog ∧
    (∀ a, Mochizuki.Parabolic.LogResidueModel.residue
      (Mochizuki.Parabolic.LogResidueModel.regularToLog a) = 0) ∧
    (∀ f, Mochizuki.Parabolic.LogResidueModel.residue f = 0 →
      ∃ a, Mochizuki.Parabolic.LogResidueModel.regularToLog a = f) ∧
    Function.Surjective Mochizuki.Parabolic.LogResidueModel.residue :=
  Mochizuki.Parabolic.LogResidueModel.logResidueSequence_exact

#print axioms Mochizuki.Parabolic.LogResidueModel.swapAlg
#print axioms Mochizuki.Parabolic.LogResidueModel.swapAlg_swap
#print axioms Mochizuki.Parabolic.LogResidueModel.residueZ
#print axioms Mochizuki.Parabolic.LogResidueModel.residueW
#print axioms Mochizuki.Parabolic.LogResidueModel.regularToLog
#print axioms Mochizuki.Parabolic.LogResidueModel.logResidueSequence_exact
#print axioms Mochizuki.Parabolic.LogResidueModel.regularToLogLinear
#print axioms Mochizuki.Parabolic.LogResidueModel.residueLinear
#print axioms Mochizuki.Parabolic.LogResidueModel.residueLinear_eq_zero_iff
#print axioms Mochizuki.Parabolic.LogResidueModel.coordinateSwap_involutive
#print axioms Mochizuki.Parabolic.LogResidueModel.coordinateSwap_regularToLog
#print axioms Mochizuki.Parabolic.LogResidueModel.residue_coordinateSwap
#print axioms Mochizuki.Parabolic.LogResidueModel.evalPoly2
#print axioms Mochizuki.Parabolic.LogResidueModel.evalPoly2_swap
#print axioms Mochizuki.Parabolic.LogResidueModel.originResidue_eq_logResidue2
#print axioms Mochizuki.Parabolic.LogResidueModel.sampleForm_residue_ne_zero

/-! Rank-two chart transition and connection calculus (Plan B.3/B.5). -/

example : matrixAt Mochizuki.RankTwoChart.rankTwoTransition.G (1 : ℂ) =
    !![1, 0; 0, 1] :=
  Mochizuki.RankTwoChart.matrixAt_rankTwoTransition 1

example : Mochizuki.RankTwoChart.curvature Mochizuki.RankTwoChart.nonflatFirst
    Mochizuki.RankTwoChart.nonflatSecond (0, 0) = !![1, 0; 0, -1] :=
  Mochizuki.RankTwoChart.curvature_nonflat (0, 0)

example : Mochizuki.RankTwoChart.StandardMetricCompatible
    (Mochizuki.RankTwoChart.flatFirst (0, 0)) :=
  Mochizuki.RankTwoChart.flatFirst_metric (0, 0)

#print axioms Mochizuki.RankTwoChart.matrixDeriv
#print axioms Mochizuki.RankTwoChart.vectorDeriv
#print axioms Mochizuki.RankTwoChart.nablaWith
#print axioms Mochizuki.RankTwoChart.gaugeCoeff
#print axioms Mochizuki.RankTwoChart.nablaWith_gaugeCoeff
#print axioms Mochizuki.RankTwoChart.curvature
#print axioms Mochizuki.RankTwoChart.curvature_constantGauge
#print axioms Mochizuki.RankTwoChart.connectionCurvature_eq_curvature_mulVec
#print axioms Mochizuki.RankTwoChart.curvature_nonflat
#print axioms Mochizuki.RankTwoChart.curvature_nonflat_ne_zero
#print axioms Mochizuki.RankTwoChart.curvature_flat
#print axioms Mochizuki.RankTwoChart.IsSkewHermitian
#print axioms Mochizuki.RankTwoChart.StandardMetricCompatible
#print axioms Mochizuki.RankTwoChart.StandardMetricCompatible.of_skew
#print axioms Mochizuki.RankTwoChart.isSkewHermitian_constantGauge
#print axioms Mochizuki.RankTwoChart.rankTwoTransition
#print axioms Mochizuki.RankTwoChart.matrixAt_rankTwoTransition
#print axioms Mochizuki.RankTwoChart.matrixAt_rankTwoTransition_inv
#print axioms Mochizuki.RankTwoChart.matrixAt_rankTwoTransition_comp
#print axioms Mochizuki.RankTwoChart.transformedFirstSection_ne_zero
#print axioms Mochizuki.RankTwoChart.connectionCurvature_nonflat_constSection
#print axioms Mochizuki.RankTwoChart.nablaWith_constantGauge_swap
#print axioms Mochizuki.RankTwoChart.curvature_nonflat_swap_ne_zero
#print axioms Mochizuki.RankTwoChart.flatFirst_swap_metric

/-! Explicit graded cohomology models for P² and P¹ × P¹ (Plan C). -/

open Mochizuki.Parabolic.ExplicitCohomology in
example : p2Cup.cup 1 1 = 1 := by
  simp [p2Cup]

open Mochizuki.Parabolic.ExplicitCohomology in
example : quadricCup.cup quadricBasisX quadricBasisY = 1 := by
  simp [quadricCup, quadricBasisX, quadricBasisY]

open Mochizuki.Parabolic.ExplicitCohomology in
example : (p2LineInterface 1).evalB = (1 / 72 : ℝ) := p2LineInterface_evalB_one

open Mochizuki.Parabolic.ExplicitCohomology in
example : (quadricLineInterface 1 2).evalB = (5 / 6 : ℝ) :=
  quadricLineInterface_evalB_12

open Mochizuki.Parabolic.ExplicitCohomology in
example : p2FlagChernDatum.B p2Cup = (1 / 72 : ℝ) := p2FlagChernDatum_B

#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2Mul_assoc
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2H_cube_eq_zero
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricMul_assoc
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricX_sq
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricX_mul_Y
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2Model
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricModel
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2_intersection_nondegenerate
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadric_intersection_nondegenerate
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2LineCh2_eq_half_cup
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricLineCh2_eq_half_cup
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2SplitCh2_eq_half_c1_sq_sub_c2
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricSplitCh2_eq_half_c1_sq_sub_c2
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2LineInterface
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2LineDatum_B_eq_half_C_sq
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2LineInterface_evalB_one
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2LineInterface_evalB_two
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2_directSum_C
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2_directSum_B
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricLineInterface
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricLineInterface_evalB_12
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricLineInterface_parabolicDegree_12
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricLawsDatum
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricLawsDatum_laws
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricLawsDatum_rankOne_B_eq_half_C_sq
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricLawsDatum_parC_shift
#print axioms Mochizuki.Parabolic.ExplicitCohomology.quadricLawsDatum_evalB_12
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2FlagChernDatum
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2FlagChernDatum_C
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2FlagChernDatum_pairInner_zero_one
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2FlagChernDatum_orderedPairClassSum
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2FlagChernDatum_B
#print axioms Mochizuki.Parabolic.ExplicitCohomology.p2FlagChernDatum_B_eq_half_C_sq

/-! Saturated submodules and line-subbundle degree on P¹ (Plan C.2). -/

example : Mochizuki.Parabolic.Saturated.saturation
    (Mochizuki.Parabolic.Saturated.line Polynomial.X 0) =
    Mochizuki.Parabolic.Saturated.line 1 0 :=
  Mochizuki.Parabolic.Saturated.saturation_line_X_zero

example : Mochizuki.Parabolic.Saturated.saturation
    (Mochizuki.Parabolic.Saturated.line Polynomial.X (Polynomial.X ^ 2)) =
    Mochizuki.Parabolic.Saturated.line 1 Polynomial.X :=
  Mochizuki.Parabolic.Saturated.saturation_line_X_X2

example : Mochizuki.Parabolic.Saturated.lineDegree
    (1 : Polynomial ℂ) (Polynomial.X ^ 2) = -2 := by
  simp [Mochizuki.Parabolic.Saturated.lineDegree, Mochizuki.Parabolic.Saturated.maxDeg]

example : Mochizuki.Parabolic.Saturated.fibreLineOneX2At0_inducedDegree =
    Mochizuki.Parabolic.Saturated.fibreLineOneX2At0_inducedDegree := rfl

#print axioms Mochizuki.Parabolic.Saturated.IsSaturated
#print axioms Mochizuki.Parabolic.Saturated.saturation
#print axioms Mochizuki.Parabolic.Saturated.saturation_idem
#print axioms Mochizuki.Parabolic.Saturated.isSaturated_saturation
#print axioms Mochizuki.Parabolic.Saturated.saturation_eq_self_iff_torsionFree_quotient
#print axioms Mochizuki.Parabolic.Saturated.quotient_saturation_isTorsionFree
#print axioms Mochizuki.Parabolic.Saturated.isSaturated_ker
#print axioms Mochizuki.Parabolic.Saturated.SaturatedFiltration.induced
#print axioms Mochizuki.Parabolic.Saturated.ker_bezoutMap_eq_line
#print axioms Mochizuki.Parabolic.Saturated.isSaturated_line_of_bezout
#print axioms Mochizuki.Parabolic.Saturated.saturation_line_X_X2
#print axioms Mochizuki.Parabolic.Saturated.fibreAt_line_finrank
#print axioms Mochizuki.Parabolic.Saturated.fibre_rank_jump_line_X_X2
#print axioms Mochizuki.Parabolic.Saturated.line_one_zero_inf_line_one_X
#print axioms Mochizuki.Parabolic.Saturated.fibreAt_zero_line_one_zero_eq_line_one_X
#print axioms Mochizuki.Parabolic.Saturated.maxDeg
#print axioms Mochizuki.Parabolic.Saturated.lineDegree
#print axioms Mochizuki.Parabolic.Saturated.lineDegree_add_quotientLineDegree
#print axioms Mochizuki.Parabolic.Saturated.lineDegree_smul
#print axioms Mochizuki.Parabolic.Saturated.saturation_line_mul_of_bezout
#print axioms Mochizuki.Parabolic.Saturated.lineDegree_saturation_change
#print axioms Mochizuki.Parabolic.Saturated.maxDeg_gl2
#print axioms Mochizuki.Parabolic.Saturated.lineDegree_gl2
#print axioms Mochizuki.Parabolic.Saturated.maxDeg_reflect_of_bezout
#print axioms Mochizuki.Parabolic.Saturated.lineDegree_reflect_of_bezout
#print axioms Mochizuki.Parabolic.Saturated.reflect_laurent_transition
#print axioms Mochizuki.Parabolic.Saturated.pointParabolicModel
#print axioms Mochizuki.Parabolic.Saturated.pointParabolicModel_induced_fibreLine_correction
#print axioms Mochizuki.Parabolic.Saturated.pointParabolicModel_quotient_fibreLine_correction
#print axioms Mochizuki.Parabolic.Saturated.fibreLine_parabolicDegree_add
#print axioms Mochizuki.Parabolic.Saturated.fibreLineOneX2At0_inducedDegree
#print axioms Mochizuki.Parabolic.Saturated.fibreLineOneX2At0_quotientDegree
#print axioms Mochizuki.Parabolic.Saturated.concrete_parabolicDegree_add

/-! Algebraic and analytic SNC logarithmic cotangent models (Plan B.4). -/

example : LinearMap.range (Mochizuki.toRegular Mochizuki.polyZ Mochizuki.polyW) =
    LinearMap.ker (Mochizuki.residuePair Mochizuki.polyZ Mochizuki.polyW) :=
  (Mochizuki.poly_residueSequence_exact).1

example : Mochizuki.residuePair Mochizuki.polyZ Mochizuki.polyW
    (Mochizuki.logBasisZ Mochizuki.Poly2) ≠ 0 :=
  Mochizuki.polyZ_residue_nontrivial

example : Mochizuki.sncLogMatrix (fun _ => 1) (fun _ => 1) (0, 0) = 1 :=
  Mochizuki.sncLogMatrix_origin _ _

example : (Mochizuki.sncLogMatrix (Mochizuki.sncShearUnit 1)
    Mochizuki.sncUnitOne (0, 0)).det = 1 := by
  rw [Mochizuki.det_sncLogMatrix_shear]
  norm_num

#print axioms Mochizuki.LogForm2
#print axioms Mochizuki.logBasisZ
#print axioms Mochizuki.toRegular
#print axioms Mochizuki.residueZ
#print axioms Mochizuki.residueW
#print axioms Mochizuki.residuePair
#print axioms Mochizuki.range_toRegular_eq_ker_residuePair
#print axioms Mochizuki.residuePair_surjective
#print axioms Mochizuki.toRegular_injective_of_nonzero
#print axioms Mochizuki.residueSequence_exact
#print axioms Mochizuki.polyZ_residue_nontrivial
#print axioms Mochizuki.polyW_residue_nontrivial
#print axioms Mochizuki.poly_residueSequence_exact
#print axioms Mochizuki.poly_toRegular_injective
#print axioms Mochizuki.poly_regular_form_in_kernel
#print axioms Mochizuki.poly_logBasisZ_not_regular
#print axioms Mochizuki.sncLogMatrix
#print axioms Mochizuki.sncLogMatrix_origin
#print axioms Mochizuki.det_sncLogMatrix_origin
#print axioms Mochizuki.unitPullbackPair_eq_mulVec
#print axioms Mochizuki.unitPullbackPair_origin
#print axioms Mochizuki.partialZ1_mul
#print axioms Mochizuki.partialZ2_mul
#print axioms Mochizuki.partialZ1_eq_fderiv
#print axioms Mochizuki.partialZ2_eq_fderiv
#print axioms Mochizuki.partialZ1_sncUnitMap_comp
#print axioms Mochizuki.sncLogMatrix_cocycle
#print axioms Mochizuki.unitPullbackPair_comp
#print axioms Mochizuki.sncLogMatrix_shear
#print axioms Mochizuki.sncLogMatrix_shear_mul_inv
#print axioms Mochizuki.sncLogMatrix_shear_nontrivial
#print axioms Mochizuki.sncShearFrameChange
#print axioms Mochizuki.sncShearSectionEquiv_apply
#print axioms Mochizuki.det_sncLogMatrix_shear
#print axioms Mochizuki.sncShearFrameChangeInv
#print axioms Mochizuki.sncShearSectionEquiv_symm_eq

/-! Two-chart singular Hermitian metrics for O(m) on the projective line (Plan E/G). -/

example : Mochizuki.TwoChartLineMetric.singular 2 (1 / 2) =
    Mochizuki.TwoChartLineMetric.singular 2 (1 / 2) := rfl

example : (Mochizuki.TwoChartLineMetric.singular 2 (1 / 2)).pos1 (by norm_num : (1 : ℂ) ≠ 0) =
    (Mochizuki.TwoChartLineMetric.singular 2 (1 / 2)).pos1 (by norm_num : (1 : ℂ) ≠ 0) := rfl

#print axioms Mochizuki.TwoChartLineMetric
#print axioms Mochizuki.TwoChartLineMetric.pos1
#print axioms Mochizuki.TwoChartLineMetric.one
#print axioms Mochizuki.TwoChartLineMetric.mul
#print axioms Mochizuki.TwoChartLineMetric.singular
#print axioms Mochizuki.TwoChartLineMetric.singular_weight_sum
#print axioms Mochizuki.sectionNormSq_chart_independent
#print axioms Mochizuki.singularChernCoeff0
#print axioms Mochizuki.singularChernCoeff1
#print axioms Mochizuki.chernCoeff_singular_h0
#print axioms Mochizuki.chernCoeff_singular_h1
#print axioms Mochizuki.deriv_frameTransition_div
#print axioms Mochizuki.singularConnection_overlap_pullback
#print axioms Mochizuki.singularCurvature0_eq_zero
#print axioms Mochizuki.singularCurvature1_eq_zero
#print axioms Mochizuki.singular_mul_singular_h0
#print axioms Mochizuki.singular_mul_singular_h1
#print axioms Mochizuki.singular_mul_singular_off

/-! Two-chart blow-up of the affine plane at the origin (Plan G/H local geometry). -/

example : Mochizuki.Blowup.transitionVU (Mochizuki.Blowup.transitionUV (3, 2)) = (3, 2) := by
  have h := Mochizuki.Blowup.transitionVU_transitionUV (3, 2) (by norm_num)
  simpa using h

example : Mochizuki.Blowup.exceptionalFiber =
    Set.range (fun v : ℂ => Mochizuki.Blowup.exceptionalPointFinite v) ∪
      {Mochizuki.Blowup.exceptionalPointInfinity} := by
  ext x
  constructor
  · intro hx
    rcases Mochizuki.Blowup.exceptionalFiber_eq_finite_or_infinity hx with ⟨v, hv⟩ | h
    · exact Or.inl ⟨v, hv.symm⟩
    · exact Or.inr h
  · rintro (⟨v, rfl⟩ | rfl)
    · exact Mochizuki.Blowup.exceptionalPointFinite_mem v
    · exact Mochizuki.Blowup.exceptionalPointInfinity_mem

example : Mochizuki.Blowup.coordinateJacobian Mochizuki.Blowup.chartUBlowdown (0, 2) = 0 := by
  rw [Mochizuki.Blowup.coordinateJacobian_chartUBlowdown]

#print axioms Mochizuki.Blowup.transitionUV
#print axioms Mochizuki.Blowup.transitionVU
#print axioms Mochizuki.Blowup.transitionVU_transitionUV
#print axioms Mochizuki.Blowup.transitionUV_transitionVU
#print axioms Mochizuki.Blowup.chartUBlowdown_transitionUV
#print axioms Mochizuki.Blowup.differentiableOn_transitionUV
#print axioms Mochizuki.Blowup.mkU_eq_mkV
#print axioms Mochizuki.Blowup.mkU_injective
#print axioms Mochizuki.Blowup.blowdown
#print axioms Mochizuki.Blowup.mem_exceptionalFiber_mkU
#print axioms Mochizuki.Blowup.exceptionalFiber_eq_finite_or_infinity
#print axioms Mochizuki.Blowup.blowdownEquivComplement
#print axioms Mochizuki.Blowup.exceptionalEquation_glue
#print axioms Mochizuki.Blowup.conormal_restriction_O1
#print axioms Mochizuki.Blowup.normal_restriction_Ominus1
#print axioms Mochizuki.Blowup.conormalSectionO1_ne_zero
#print axioms Mochizuki.Blowup.StrictTransformData
#print axioms Mochizuki.Blowup.StrictTransformData.mem_strictTransformU_iff_pullback_of_ne_zero
#print axioms Mochizuki.Blowup.StrictTransformData.exists_exceptional_not_mem_strictTransform_of_exact
#print axioms Mochizuki.Blowup.lineCurve_strictTransform_intersection
#print axioms Mochizuki.Blowup.twoLinesCurve_exact
#print axioms Mochizuki.Blowup.cuspCurve_exact
#print axioms Mochizuki.Blowup.nodeCurve_exact
#print axioms Mochizuki.Blowup.pullback_maximalIdeal_principal
#print axioms Mochizuki.Blowup.hasFDerivAt_chartUBlowdown
#print axioms Mochizuki.Blowup.fderiv_chartUBlowdown_apply
#print axioms Mochizuki.Blowup.stdArea_fderiv_chartUBlowdown
#print axioms Mochizuki.Blowup.coordinateJacobian_chartUBlowdown
#print axioms Mochizuki.Blowup.coordinateJacobian_glue
#print axioms Mochizuki.Blowup.coordinateJacobian_chartUBlowdown_eq_zero_iff
#print axioms Mochizuki.Blowup.fderiv_chartUBlowdown_injective_of_ne_zero

/-! Local integrability of rank-one singular power metrics (Plan E singular metrics). -/

example : Measurable (fun z : ℂ => Mochizuki.rankOneMetric (1 / 2 : ℝ) z) :=
  Mochizuki.measurable_rankOneMetric (1 / 2)

example : MeasureTheory.IntegrableOn (fun z : ℂ => Mochizuki.rankOneMetric (1 / 2 : ℝ) z)
    (Metric.ball (0 : ℂ) 1) MeasureTheory.volume :=
  Mochizuki.integrableOn_ball_rankOneMetric_of_lt_one (by norm_num) 1

#print axioms Mochizuki.measurable_rankOneMetric
#print axioms Mochizuki.locallyIntegrable_rankOneMetric_of_lt_one
#print axioms Mochizuki.integrableOn_closedBall_rankOneMetric_of_lt_one
#print axioms Mochizuki.integrableOn_ball_rankOneMetric_of_lt_one
#print axioms Mochizuki.integrableAt_rankOneMetric_of_lt_one

example : MeasureTheory.IntegrableOn
    (fun p : ℂ × ℂ => Mochizuki.productInitialMetric (1 / 2 : ℝ) (1 / 3 : ℝ) p)
    (Metric.ball (0 : ℂ × ℂ) 1) MeasureTheory.volume :=
  Mochizuki.integrableOn_ball_productInitialMetric_of_lt_one (by norm_num) (by norm_num) 1

example : MeasureTheory.LocallyIntegrable
    (fun p : ℂ × ℂ => Mochizuki.productInitialMetric (1 / 2 : ℝ) (1 / 3 : ℝ) p)
    MeasureTheory.volume :=
  Mochizuki.locallyIntegrable_productInitialMetric_of_lt_one (by norm_num) (by norm_num)

#print axioms Mochizuki.integrableOn_ball_productInitialMetric_of_lt_one
#print axioms Mochizuki.locallyIntegrable_productInitialMetric_of_lt_one

/-! Saturated submodules via quotient torsion-freeness (Plan B/C algebraic layer). -/

example : (Mochizuki.Parabolic.PolynomialSaturationExample.twistedDiagonal).saturation =
    Mochizuki.Parabolic.PolynomialSaturationExample.diagonal :=
  Mochizuki.Parabolic.PolynomialSaturationExample.saturation_twistedDiagonal

example : ¬ Mochizuki.Parabolic.PolynomialSaturationExample.twistedDiagonal.IsSaturated :=
  Mochizuki.Parabolic.PolynomialSaturationExample.twistedDiagonal_not_isSaturated

example : (Submodule.saturation (Mochizuki.Parabolic.PolynomialSaturationExample.twistedDiagonal)).IsSaturated :=
  Submodule.saturation_isSaturated _

#print axioms Submodule.IsSaturated
#print axioms Submodule.saturation
#print axioms Submodule.isSaturated_iff_quotient_torsionFree
#print axioms Submodule.saturation_isSaturated
#print axioms Submodule.quotientSaturation_isTorsionFree
#print axioms Submodule.saturation_le
#print axioms Submodule.IsSaturated.inf
#print axioms Submodule.quotientToSaturated_surjective
#print axioms Submodule.ker_quotientToSaturated_eq_torsion
#print axioms Mochizuki.Parabolic.Flag.isSaturated_comapSubmodule_step
#print axioms Mochizuki.Parabolic.FilteredFibreModel.isSaturated_induced_step
#print axioms Mochizuki.Parabolic.Submodule.isSaturated_of_field
#print axioms Mochizuki.Parabolic.degree_le_saturation_of_add_torsion
#print axioms Mochizuki.Parabolic.degree_lt_saturation_of_add_torsion
#print axioms Mochizuki.Parabolic.PolynomialSaturationExample.saturation_twistedDiagonal
#print axioms Mochizuki.Parabolic.PolynomialSaturationExample.twistedDiagonal_lt_diagonal
#print axioms Mochizuki.Parabolic.PolynomialSaturationExample.diagonalClass_mem_ker_quotientToSaturated
#print axioms Mochizuki.Parabolic.PolynomialSaturationExample.quotient_twistedDiagonalSaturation_torsionFree
#print axioms Mochizuki.Parabolic.PolynomialSaturationExample.diagonalQuotientEquiv
#print axioms Mochizuki.Parabolic.positiveWeightPlane_induced_coordinateLine_steps_saturated
#print axioms Mochizuki.Parabolic.positiveWeightPlane_saturated_coordinateLine_degree_neg

/-! Global sections of O(m) on the two-chart projective line (Plan B). -/

example : Module.finrank ℂ (Mochizuki.projLineSections 1) = 2 :=
  Mochizuki.projLineSections_finrank_nat 1

example : Module.finrank ℂ (Mochizuki.projLineSections 3) = 4 :=
  Mochizuki.projLineSections_finrank_nat 3

example (s : Mochizuki.projLineSections (-1)) : s = 0 :=
  Mochizuki.projLineSections_eq_zero_of_neg (by norm_num) s

example (m : ℕ) (j : Fin (m + 1)) :
    Mochizuki.projLinePolynomialToSection m
      (Mochizuki.projLineMonomialPolynomial m j) =
      Mochizuki.projLineMonomialSection m j :=
  Mochizuki.projLinePolynomialToSection_monomial m j

#print axioms Mochizuki.projLinePolynomialSpace
#print axioms Mochizuki.projLine_eval_reflect_overlap
#print axioms Mochizuki.projLinePolynomialToSection
#print axioms Mochizuki.projLinePolynomialSectionMap
#print axioms Mochizuki.projLinePolynomialSectionMap_injective
#print axioms Mochizuki.projLineSections_first_isBigO
#print axioms Mochizuki.projLinePolynomialSectionMap_surjective
#print axioms Mochizuki.projLinePolynomialSpaceEquivSections
#print axioms Mochizuki.tendsto_zpow_cobounded_zero_of_neg
#print axioms Mochizuki.projLineSections_eq_zero_of_neg
#print axioms Mochizuki.projLineSections_subsingleton_of_neg
#print axioms Mochizuki.projLineSections_finrank_of_neg
#print axioms Mochizuki.projLinePolynomialSpaceEquivCoeff
#print axioms Mochizuki.projLinePolynomialSpace_finrank
#print axioms Mochizuki.projLineSections_finrank_nat
#print axioms Mochizuki.projLinePolynomialToSection_monomial
#print axioms Mochizuki.projLinePolynomialCoeffMap_monomial

/-! Higher-rank chart connections, gauge and curvature laws (Plan B.3/B.5). -/

example : Mochizuki.gaugeTransform Mochizuki.polyDeriv Mochizuki.unipotentPolyGauge 0 =
    Mochizuki.polyE12 :=
  Mochizuki.gaugeTransform_unipotentPolyGauge_zero

example : Mochizuki.curvature Mochizuki.polyDeriv Mochizuki.polyDeriv
    Mochizuki.polyE12 Mochizuki.polyE21 = !![1, 0; 0, -1] :=
  Mochizuki.curvature_polyE12_polyE21

example (z : ℂ) : matrixAt Mochizuki.analyticE12 z 0 1 = 1 := by
  simp [Mochizuki.analyticE12, matrixAt]

#print axioms Mochizuki.ChartDerivation
#print axioms Mochizuki.MatrixGauge
#print axioms Mochizuki.MatrixGauge.comp
#print axioms Mochizuki.matrixDer
#print axioms Mochizuki.matrixDer_mul
#print axioms Mochizuki.matrixDer_inv
#print axioms Mochizuki.gaugeTransform
#print axioms Mochizuki.gaugeTransform_comp
#print axioms Mochizuki.curvature
#print axioms Mochizuki.curvature_gauge
#print axioms Mochizuki.curvature_gauge_eq_zero
#print axioms Mochizuki.MatrixFrameChange.gaugeAt
#print axioms Mochizuki.MatrixFrameChange.gaugeAt_comp
#print axioms Mochizuki.MetricCompatible
#print axioms Mochizuki.SkewHermitian
#print axioms Mochizuki.metricCompatible_identity
#print axioms Mochizuki.skewHermitian_conjugate
#print axioms Mochizuki.skewHermitian_imaginaryDiagonal
#print axioms Mochizuki.curvature_unitaryFlat
#print axioms Mochizuki.polyDeriv
#print axioms Mochizuki.unipotentPolyGauge
#print axioms Mochizuki.matrixDer_unipotentPolyGauge
#print axioms Mochizuki.gaugeTransform_unipotentPolyGauge_zero
#print axioms Mochizuki.gaugeTransform_unipotentPolyGauge_ne_zero
#print axioms Mochizuki.curvature_unipotentPolyGauge
#print axioms Mochizuki.curvature_polyE12_polyE21
#print axioms Mochizuki.curvature_polyE12_polyE21_ne_zero
#print axioms Mochizuki.diagonalChernCoeff
#print axioms Mochizuki.matrixAt_diagonalChernCoeff
#print axioms Mochizuki.matrixAt_diagonalChernCoeff_rankOneMetric
#print axioms Mochizuki.chartConnection
#print axioms Mochizuki.chartConnection_mul
#print axioms Mochizuki.unipotentHolomorphic
#print axioms Mochizuki.chartConnection_unipotentHolomorphic_gauge

#print axioms Mochizuki.metricCompatible_constant_unitary_gauge
