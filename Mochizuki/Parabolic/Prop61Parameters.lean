module

public import Mochizuki.Parabolic.LatticeOrderCut
public import Mochizuki.Parabolic.GradedMapRank
public import Mochizuki.Parabolic.ZeroHiggsResidue
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
Non-analytic parameter inputs for Mochizuki's Proposition 6.1 in the zero-Higgs
case.  The gap is the minimum distance between distinct points of the weight
spectrum augmented by the two cut endpoints `c` and `c - 1`, exactly as in M06
(8)--(9).  We prove positivity of every component gap, construct interior cuts
for weights in `[0,1)`, and choose a reciprocal positive integer `ε = 1/m`
with `ε < 1/2` and `10ε` below every component gap.

This module deliberately does **not** assert the existence of a Hermitian
metric.  The stability predicate is an explicit parameter, the recorded spectrum
is fibre-level, and global sheaf hypotheses plus the analytic Proposition 6.1
conclusion remain separate proof obligations.
-/

@[expose] public section

namespace Mochizuki.Prop61

open Set Finset

noncomputable section

/-! ## Distinct-pair distances and the component gap -/

/-- Ordered pairs of distinct points of a finite real spectrum. -/
def distinctPairs (S : Finset ℝ) : Finset (ℝ × ℝ) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2

/-- The positive distances between distinct points of a finite real spectrum. -/
def distinctDistances (S : Finset ℝ) : Finset ℝ :=
  (distinctPairs S).image fun p => |p.1 - p.2|

theorem mem_distinctDistances {S : Finset ℝ} {d : ℝ} :
    d ∈ distinctDistances S ↔
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ |a - b| = d := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp h
    rw [distinctPairs, Finset.mem_filter] at hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp.1
    exact ⟨a, ha, b, hb, hp.2, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨(a, b), ?_, rfl⟩
    rw [distinctPairs, Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩

/-- The weight spectrum augmented by the excluded lower and included upper cut
endpoints.  These endpoints are part of M06's `Par'` and hence of its gap. -/
def extendedSpectrum (W : Finset ℝ) (c : ℝ) : Finset ℝ :=
  insert c (insert (c - 1) W)

theorem mem_extendedSpectrum_left (W : Finset ℝ) (c : ℝ) :
    c ∈ extendedSpectrum W c := by
  simp [extendedSpectrum]

theorem mem_extendedSpectrum_right (W : Finset ℝ) (c : ℝ) :
    c - 1 ∈ extendedSpectrum W c := by
  simp [extendedSpectrum]

theorem distinctDistances_extendedSpectrum_nonempty (W : Finset ℝ) (c : ℝ) :
    (distinctDistances (extendedSpectrum W c)).Nonempty := by
  refine ⟨|c - (c - 1)|, mem_distinctDistances.mpr ?_⟩
  exact ⟨c, mem_extendedSpectrum_left W c,
    c - 1, mem_extendedSpectrum_right W c, by linarith, rfl⟩

/-- The real-valued gap of an augmented finite spectrum.  Nonemptiness is
proved from the two distinct cut endpoints, so no arbitrary default value is
used. -/
def extendedGap (W : Finset ℝ) (c : ℝ) : ℝ :=
  (distinctDistances (extendedSpectrum W c)).min'
    (distinctDistances_extendedSpectrum_nonempty W c)

theorem extendedGap_mem (W : Finset ℝ) (c : ℝ) :
    extendedGap W c ∈ distinctDistances (extendedSpectrum W c) := by
  exact Finset.min'_mem _ _

theorem extendedGap_pos (W : Finset ℝ) (c : ℝ) : 0 < extendedGap W c := by
  obtain ⟨a, ha, b, hb, hab, hd⟩ := mem_distinctDistances.mp (extendedGap_mem W c)
  rw [← hd]
  exact abs_pos.mpr (sub_ne_zero.mpr hab)

theorem extendedGap_le_distance {W : Finset ℝ} {c a b : ℝ}
    (ha : a ∈ extendedSpectrum W c) (hb : b ∈ extendedSpectrum W c) (hab : a ≠ b) :
    extendedGap W c ≤ |a - b| := by
  apply Finset.min'_le
  exact mem_distinctDistances.mpr ⟨a, ha, b, hb, hab, rfl⟩

/-- The two cut endpoints are at distance one, giving the uniform upper bound
`gap ≤ 1`. -/
theorem extendedGap_le_one (W : Finset ℝ) (c : ℝ) : extendedGap W c ≤ 1 := by
  have h := extendedGap_le_distance (W := W) (c := c)
    (mem_extendedSpectrum_left W c) (mem_extendedSpectrum_right W c) (by linarith)
  have heq : c - (c - 1) = 1 := by ring
  rw [heq, abs_one] at h
  exact h

/-- A gap bound separates every pair of distinct augmented weights by the same
amount. -/
theorem lt_distance_of_lt_extendedGap {W : Finset ℝ} {c a b δ : ℝ}
    (hδ : δ < extendedGap W c)
    (ha : a ∈ extendedSpectrum W c) (hb : b ∈ extendedSpectrum W c) (hab : a ≠ b) :
    δ < |a - b| :=
  hδ.trans_le (extendedGap_le_distance ha hb hab)

/-! ## Interior cuts and normalization -/

/-- Every finite family of weights in `[0,1)` has a cut strictly between its
largest weight and `1`; all weights then lie in the half-open cut window. -/
theorem exists_interior_cut (W : Finset ℝ) (hW : ∀ w ∈ W, w ∈ Ico (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ w ∈ W, w ∈ Ioc (c - 1) c := by
  let S : Finset ℝ := insert 0 W
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  let M : ℝ := S.max' hS
  have hM0 : 0 ≤ M := by
    apply Finset.le_max'
    simp [S]
  have hM1 : M < 1 := by
    rw [show M = S.max' hS from rfl, Finset.max'_lt_iff]
    intro w hw
    simp only [S, Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · norm_num
    · exact (hW w hw).2
  let c : ℝ := (M + 1) / 2
  have hMc : M < c := by dsimp [c]; linarith
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  refine ⟨c, hc0, hc1, ?_⟩
  intro w hw
  have hw0 : 0 ≤ w := (hW w hw).1
  have hwM : w ≤ M := by
    apply Finset.le_max'
    simp [S, hw]
  constructor <;> dsimp [c] at * <;> linarith

/-- Componentwise version of `exists_interior_cut` for a finite family. -/
theorem exists_interior_cuts {ι : Type*} [Fintype ι] (W : ι → Finset ℝ)
    (hW : ∀ i w, w ∈ W i → w ∈ Ico (0 : ℝ) 1) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i ∧ c i < 1) ∧
      ∀ i w, w ∈ W i → w ∈ Ioc (c i - 1) (c i) := by
  have h : ∀ i, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ w ∈ W i, w ∈ Ioc (c - 1) c :=
    fun i => exists_interior_cut (W i) (hW i)
  choose c hc using h
  refine ⟨c, fun i => ⟨(hc i).1, (hc i).2.1⟩, ?_⟩
  intro i
  exact (hc i).2.2

/-- Normalizing a spectrum already contained in the cut window changes nothing. -/
theorem cutSpectrum_eq_self_of_forall_mem {W : Finset ℝ} {c : ℝ}
    (hW : ∀ w ∈ W, w ∈ Ioc (c - 1) c) :
    Mochizuki.cutSpectrum W c = W := by
  ext a
  rw [Mochizuki.mem_cutSpectrum]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [Mochizuki.cutWeight_eq_self_of_mem_Ioc (hW w hw)]
  · intro ha
    exact ⟨a, ha, Mochizuki.cutWeight_eq_self_of_mem_Ioc (hW a ha)⟩

/-- An arbitrary integer shift of the cut shifts the normalized representative
by the same integer. -/
theorem cutWeight_add_intCast (c a : ℝ) (n : ℤ) :
    Mochizuki.cutWeight (c + (n : ℝ)) a = Mochizuki.cutWeight c a + (n : ℝ) := by
  unfold Mochizuki.cutWeight
  rw [Mochizuki.latticeOrder_shift]
  push_cast
  ring

/-- Adding a redundant generating level changes neither the active weight
spectrum nor the gap computed from it. -/
theorem extendedGap_activeLevels_insertLevel {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (F : Mochizuki.Flag V) (t c : ℝ) :
    extendedGap (F.insertLevel t).activeLevels c = extendedGap F.activeLevels c := by
  rw [Mochizuki.Flag.activeLevels_insertLevel]

/-! ## Reciprocal-integer epsilon selection -/

/-- Given finitely many positive real thresholds, one reciprocal integer works
for all of them.  The empty-family case is included and needs no minimum. -/
theorem exists_reciprocal_epsilon_of_forall_pos {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ m : ℕ, 0 < m ∧ 0 < (m : ℝ)⁻¹ ∧ (m : ℝ)⁻¹ < 1 / 2 ∧
      ∀ i, 10 * (m : ℝ)⁻¹ < g i := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
      intro i
      exact (IsEmpty.false i).elim
  | inr hι =>
      let S : Finset ℝ := Finset.univ.image g
      have hS : S.Nonempty := by
        apply Finset.image_nonempty.mpr
        exact Finset.univ_nonempty
      let G : ℝ := S.min' hS
      have hGmem : G ∈ S := Finset.min'_mem _ _
      have hGpos : 0 < G := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hGmem
        rw [← hi]
        exact hg i
      have hGle (i : ι) : G ≤ g i := by
        apply Finset.min'_le
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      obtain ⟨m, hm, hmbound⟩ :=
        Real.exists_nat_pos_inv_lt (lt_min (div_pos hGpos (by norm_num : (0 : ℝ) < 10))
          (by norm_num : (0 : ℝ) < 1 / 2))
      have hmpos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hm)
      refine ⟨m, hm, hmpos, ?_, ?_⟩
      · exact (hmbound.trans_le (min_le_right _ _))
      · intro i
        have hmi : (m : ℝ)⁻¹ < G / 10 :=
          hmbound.trans_le (min_le_left _ _)
        have hten : 10 * (m : ℝ)⁻¹ < G := by linarith
        exact hten.trans_le (hGle i)

/-- The component gaps have the reciprocal-integer epsilon required by M06
Proposition 6.1, with the additional `ε < 1/2` used in §4.3.1. -/
theorem exists_reciprocal_epsilon_extendedGap {ι : Type*} [Fintype ι]
    (W : ι → Finset ℝ) (c : ι → ℝ) :
    ∃ m : ℕ, 0 < m ∧ 0 < (m : ℝ)⁻¹ ∧ (m : ℝ)⁻¹ < 1 / 2 ∧
      ∀ i, 10 * (m : ℝ)⁻¹ < extendedGap (W i) (c i) :=
  exists_reciprocal_epsilon_of_forall_pos
    (fun i => extendedGap (W i) (c i)) (fun i => extendedGap_pos (W i) (c i))

/-! ## Zero-Higgs non-analytic Proposition 6.1 inputs -/

/-- Semisimplicity of all graded maps induced by an endomorphism preserving a
flag.  This is the fibre-level form of graded semisimplicity used here. -/
def GradedSemisimple {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (F : Mochizuki.Flag V) (A : V →ₗ[ℂ] V)
    (hA : F.Preserves A) : Prop :=
  ∀ t, Mochizuki.HasEigenbasis (F.gradedMap A hA t)

/-- For zero Higgs field every graded residue is zero and hence semisimple;
this discharges the graded-semisimplicity input without an extra hypothesis. -/
theorem gradedSemisimple_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (F : Mochizuki.Flag V) :
    GradedSemisimple F (0 : V →ₗ[ℂ] V) F.preserves_zero := by
  intro t
  exact F.zeroHiggs_gradedResidue_hasEigenbasis t

/-- Fibre-level non-analytic data for the zero-Higgs specialization of
Proposition 6.1.  This is not a global sheaf model.
`HLStable` is deliberately a parameter: this structure does not define geometric
stability or smuggle it in as a proved fact.  The weights are actual finite real
sets in their cut windows and are required to equal the flags' nonzero graded
supports (`activeLevels`), so they cannot be chosen independently of the flags. -/
structure ZeroHiggsProp61Data (ι V : Type*) [Fintype ι]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (HLStable : Prop) where
  flags : ι → Mochizuki.Flag V
  weights : ι → Finset ℝ
  cuts : ι → ℝ
  weights_eq_activeLevels : ∀ i, weights i = (flags i).activeLevels
  weights_mem_cut : ∀ i w, w ∈ weights i → w ∈ Ioc (cuts i - 1) (cuts i)
  stable : HLStable

namespace ZeroHiggsProp61Data

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {HLStable : Prop}

/-- The component gap associated with the recorded weights and cut. -/
def gap (P : ZeroHiggsProp61Data ι V HLStable) (i : ι) : ℝ :=
  extendedGap (P.weights i) (P.cuts i)

/-- The family form of `10ε < gap`: it is equivalent to the minimum-over-`i`
formulation for a finite index type and remains meaningful when `ι` is empty. -/
def GapCondition (P : ZeroHiggsProp61Data ι V HLStable) (ε : ℝ) : Prop :=
  ∀ i, 10 * ε < P.gap i

theorem gap_pos (P : ZeroHiggsProp61Data ι V HLStable) (i : ι) : 0 < P.gap i :=
  extendedGap_pos _ _

theorem cutSpectrum_weights (P : ZeroHiggsProp61Data ι V HLStable) (i : ι) :
    Mochizuki.cutSpectrum (P.weights i) (P.cuts i) = P.weights i :=
  cutSpectrum_eq_self_of_forall_mem (P.weights_mem_cut i)

theorem gradedSemisimple (P : ZeroHiggsProp61Data ι V HLStable) (i : ι) :
    GradedSemisimple (P.flags i) (0 : V →ₗ[ℂ] V) (P.flags i).preserves_zero :=
  gradedSemisimple_zero _

/-- The precise fibre/parameter package supplied to a separate global
Proposition 6.1 assembly.  Global sheaf hypotheses and Hermitian-metric
existence are not included or implied. -/
theorem nonAnalytic_hypotheses (P : ZeroHiggsProp61Data ι V HLStable) :
    HLStable ∧ (∀ i, GradedSemisimple (P.flags i)
      (0 : V →ₗ[ℂ] V) (P.flags i).preserves_zero) ∧
    ∃ m : ℕ, 0 < m ∧ 0 < (m : ℝ)⁻¹ ∧ (m : ℝ)⁻¹ < 1 / 2 ∧
      P.GapCondition (m : ℝ)⁻¹ := by
  refine ⟨P.stable, fun i => P.gradedSemisimple i, ?_⟩
  obtain ⟨m, hm, hmpos, hmhalf, hmgap⟩ :=
    exists_reciprocal_epsilon_extendedGap P.weights P.cuts
  exact ⟨m, hm, hmpos, hmhalf, hmgap⟩

end ZeroHiggsProp61Data

/-- If a Hermitian--Einstein constant satisfies the scalar normalization
`a * K = parabolicDegree` with positive `K`, then zero parabolic degree forces
`a = 0`.  This is the scalar consequence of M06 (43) used at zero degree; it
assumes the metric equation rather than proving analytic existence. -/
theorem einsteinConstant_eq_zero_of_degree_eq_zero
    {a K parabolicDegree : ℝ} (hK : 0 < K)
    (hEq : a * K = parabolicDegree) (hdeg : parabolicDegree = 0) : a = 0 := by
  rw [hdeg] at hEq
  exact (mul_eq_zero.mp hEq).resolve_right hK.ne'

end

end Mochizuki.Prop61
