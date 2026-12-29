module

public import Mochizuki.Parabolic.DoubleGrade
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
/-!
# Typed finite parabolic Chern classes and parabolic Chern character

This module is the pure finite algebraic layer requested in
`docs/Targets.md` ("Chern classes and numerical pairings" and "Output of
PK 5.2", Plan C item 3).  It works over real vector spaces, with no
cohomology types asserted: degree-two carriers and degree-four carriers are
separate types, the cup product `H2 × H2 → H4` is a bilinear map, and the
degree-four evaluation is a separate linear functional.

The datum has:

* a finite type `I` of divisor components;
* finite sets `W i` of real weights/jumps on component `i`;
* ranks `r i a` of the graded pieces `G^i_a`, and double ranks `r2 i j z a b`
  for `Z ∈ Irr(D_i ∩ D_j)` (where `Z` is represented by the finite type
  `Z i j`, with a swap equivalence `swapZ i j : Z i j ≃ Z j i` and the
  symmetry of double ranks and pair-stratum classes);
* the ordinary classes `c1E : H2`, `ch2E : H4`, divisor classes
  `d i : H2`, Gysin classes `gysin i a : H4` (standing for
  `(iota_i)_* c1(G^i_a)`), and pair-stratum classes `pairClass i j z : H4`.

The definitions `C` and `B` are the two displayed formulas of
`docs/Targets.md`; the pair term is the ordered-pair sum.  We prove the
unordered alternative, the rank-one regression `B = C^2 / 2` including the
mixed term, additivity under direct sum of parabolic data, the unweighted
reduction to `(c1E, ch2E)`, and concrete nonvacuous finite-real examples.

The geometric projection formula `(iota_i)_*(alpha · iota_i^* beta) =
((iota_i)_* alpha) · beta` is not an extra algebraic operation in the
degree-`≤ 4` arithmetic: the datum only needs the pushed-forward degree-four
class `gysin i a = (iota_i)_* c1(G^i_a)`, which is never multiplied by a
second divisor class.  For a rank-one parabolic line one has
`G^i_a = E|_{D_i}`, so the projection formula gives the specialization
`(iota_i)_* c1(G^i_a) = c1(E) · d_i`; this is recorded in
`lineDatum_gysin_projection` and in the concrete test
`concreteLine_gysin_projection`.  The rank decomposition
`∑ b ∈ G.levels, doubleRank F G a b = gradedRank F a` and the finite-sum
ordered/unordered lemmas are in `RankCombinatorics.lean`.
-/

@[expose] public section

namespace Mochizuki

namespace Parabolic

open scoped BigOperators

/-- A bilinear commutative cup product from degree two to degree four.
This is the only ring-theoretic operation needed in degree `≤ 4`. -/
structure Cup (H2 H4 : Type*) [AddCommGroup H2] [Module ℝ H2]
    [AddCommGroup H4] [Module ℝ H4] where
  cup : H2 →ₗ[ℝ] H2 →ₗ[ℝ] H4
  comm : ∀ x y : H2, cup x y = cup y x

/-- A degree-four evaluation functional, kept separate from the class
carrier.  In geometry it is `α ↦ ∫_X α ∧ p^{n-2}` (or `∫_X α` on a
surface). -/
structure Eval4 (H4 : Type*) [AddCommGroup H4] [Module ℝ H4] where
  eval : H4 →ₗ[ℝ] ℝ

/-- A finite parabolic Chern datum.  `I` is the finite set of divisor
components, `W i` the finite set of real weights on component `i`, `Z i j`
the finite set of irreducible components of `D_i ∩ D_j`, and `swapZ` the
geometric identification of the same stratum with the reversed ordered
pair.  All class carriers are real vector spaces. -/
structure ChernDatum {I : Type*} [Fintype I] [DecidableEq I]
    (W : I → Finset ℝ) {Z : I → I → Type*} [∀ i j, Fintype (Z i j)]
    (swapZ : ∀ i j, Z i j ≃ Z j i)
    (H2 H4 : Type*) [AddCommGroup H2] [Module ℝ H2]
    [AddCommGroup H4] [Module ℝ H4] where
  /-- Ranks `r^i_a` of the graded pieces `G^i_a`. -/
  r : I → ℝ → ℕ
  /-- Double-graded ranks `r^{ij}_{a,b,Z}` on pair strata. -/
  r2 : ∀ i j, Z i j → ℝ → ℝ → ℕ
  /-- Symmetry of double ranks under swapping the two components. -/
  r2_swap : ∀ i j (z : Z i j) (a b : ℝ),
    r2 j i (swapZ i j z) b a = r2 i j z a b
  /-- Ordinary first Chern class `c1(E)`. -/
  c1E : H2
  /-- Ordinary second Chern character `ch2(E) = (c1(E)^2 - 2 c2(E))/2`. -/
  ch2E : H4
  /-- Component divisor classes `d_i = [D_i]`. -/
  d : I → H2
  /-- Gysin classes `(iota_i)_* c1(G^i_a)` in degree four.  They are
  already pushed forward and are not multiplied again by a divisor. -/
  gysin : I → ℝ → H4
  /-- Pair-stratum classes `[Z]` for `Z ∈ Irr(D_i ∩ D_j)`, degree four. -/
  pairClass : ∀ i j, Z i j → H4
  /-- Symmetry of pair-stratum classes under the same swap. -/
  pairClass_swap : ∀ i j (z : Z i j),
    pairClass j i (swapZ i j z) = pairClass i j z

namespace ChernDatum

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : I → Finset ℝ}
variable {Z : I → I → Type*} [∀ i j, Fintype (Z i j)]
variable {swapZ : ∀ i j, Z i j ≃ Z j i}
variable {H2 H4 : Type*} [AddCommGroup H2] [Module ℝ H2]
  [AddCommGroup H4] [Module ℝ H4]

/-- The first parabolic Chern class
`C = c1(E) - ∑_{i,a} a r^i_a d_i`. -/
def C (D : ChernDatum W swapZ H2 H4) : H2 :=
  D.c1E - ∑ i, ∑ a ∈ W i, (a * (D.r i a : ℝ)) • D.d i

/-- The square `d_i^2` of a divisor class in degree four. -/
def dSq (cup : Cup H2 H4) (D : ChernDatum W swapZ H2 H4) (i : I) : H4 :=
  cup.cup (D.d i) (D.d i)

/-- Contribution of one ordered pair of components to the pair-stratum
sum. -/
def pairInnerClass (D : ChernDatum W swapZ H2 H4) (i j : I) : H4 :=
  ∑ z : Z i j, ∑ a ∈ W i, ∑ b ∈ W j,
    (a * b * (D.r2 i j z a b : ℝ)) • D.pairClass i j z

/-- The ordered-pair sum in the last term of `B`:
`∑_{i≠j} ∑_{Z} ∑_{a,b} ab r^{ij}_{a,b,Z} [Z]`. -/
def orderedPairClassSum (D : ChernDatum W swapZ H2 H4) : H4 :=
  ∑ i, ∑ j, if i = j then (0 : H4) else D.pairInnerClass i j

theorem orderedPairClassSum_eq_sum_prod (D : ChernDatum W swapZ H2 H4) :
    D.orderedPairClassSum =
      ∑ p : I × I, if p.1 = p.2 then (0 : H4) else D.pairInnerClass p.1 p.2 := by
  unfold orderedPairClassSum
  rw [← Fintype.sum_prod_type
    (f := fun p : I × I =>
      if p.1 = p.2 then (0 : H4) else D.pairInnerClass p.1 p.2)]

/-- The unordered-pair sum, selecting the half `i < j` using a linear
order on `I`.  This is the alternative with the factor `1/2` omitted. -/
noncomputable def unorderedPairClassSum [LinearOrder I]
    (D : ChernDatum W swapZ H2 H4) : H4 := by
  classical
  exact ∑ p ∈ Finset.univ.filter (fun p : I × I => p.1 < p.2),
    D.pairInnerClass p.1 p.2

/-- Symmetry of the vector-valued ordered pair contribution.  Reindexing
`Z j i` by `swapZ` and swapping the two weights uses `r2_swap` and
`pairClass_swap`. -/
theorem pairInnerClass_swap (D : ChernDatum W swapZ H2 H4) (i j : I) :
    D.pairInnerClass j i = D.pairInnerClass i j := by
  unfold pairInnerClass
  rw [← Fintype.sum_equiv (swapZ i j)
    (fun z : Z i j => ∑ b ∈ W j, ∑ a ∈ W i,
      (b * a * (D.r2 j i (swapZ i j z) b a : ℝ)) • D.pairClass j i (swapZ i j z))
    (fun z' : Z j i => ∑ b ∈ W j, ∑ a ∈ W i,
      (b * a * (D.r2 j i z' b a : ℝ)) • D.pairClass j i z')
    (fun z => rfl)]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [D.r2_swap i j z a b, D.pairClass_swap i j z]
  have hce : b * a * (D.r2 i j z a b : ℝ) = a * b * (D.r2 i j z a b : ℝ) := by ring
  rw [hce]

/-- **Ordered versus unordered pair-stratum classes.**  Under the rank and
class symmetry of the datum, the ordered pair class sum is twice the
unordered pair class sum; hence the `1/2` factor in `B` cancels and the
unordered formula is simply the sum over `i < j`. -/
theorem orderedPairClassSum_eq_two_smul_unordered [LinearOrder I]
    (D : ChernDatum W swapZ H2 H4) :
    D.orderedPairClassSum = (2 : ℝ) • D.unorderedPairClassSum := by
  classical
  have hcomm : ∀ i j, D.pairInnerClass j i = D.pairInnerClass i j :=
    fun i j => D.pairInnerClass_swap i j
  rw [orderedPairClassSum_eq_sum_prod]
  have hsplit : ∀ p : I × I,
      (if p.1 = p.2 then (0 : H4) else D.pairInnerClass p.1 p.2) =
        (if p.1 < p.2 then D.pairInnerClass p.1 p.2 else 0) +
          (if p.2 < p.1 then D.pairInnerClass p.1 p.2 else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · have hne : p.1 ≠ p.2 := ne_of_lt hlt
      have hnot : ¬ p.2 < p.1 := not_lt.mpr hlt.le
      simp [hne, hlt, hnot]
    · simp [heq]
    · have hne : p.1 ≠ p.2 := ne_of_gt hgt
      have hnot : ¬ p.1 < p.2 := not_lt.mpr hgt.le
      simp [hne, hgt, hnot]
  rw [Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_add_distrib]
  have hA : (∑ p : I × I, if p.1 < p.2 then D.pairInnerClass p.1 p.2 else 0) =
      D.unorderedPairClassSum := by
    unfold unorderedPairClassSum
    rw [Finset.sum_filter]
  have hB : (∑ p : I × I, if p.2 < p.1 then D.pairInnerClass p.1 p.2 else 0) =
      ∑ p : I × I, if p.1 < p.2 then D.pairInnerClass p.1 p.2 else 0 := by
    refine Fintype.sum_equiv (Equiv.prodComm I I) _ _ ?_
    intro p
    have hp : (Equiv.prodComm I I p).1 = p.2 ∧ (Equiv.prodComm I I p).2 = p.1 := by
      simp [Equiv.prodComm]
    rw [hp.1, hp.2]
    by_cases h : p.2 < p.1
    · simp [h, hcomm p.1 p.2]
    · simp [h]
  rw [hA, hB, hA, two_smul]

/-- Consequently the pair-stratum term of `B`, written with the `1/2`
of the ordered formula, equals the unordered sum over `i < j` without
`1/2`. -/
theorem half_orderedPairClassSum_eq_unordered [LinearOrder I]
    (D : ChernDatum W swapZ H2 H4) :
    (1 / 2 : ℝ) • D.orderedPairClassSum = D.unorderedPairClassSum := by
  rw [D.orderedPairClassSum_eq_two_smul_unordered]
  rw [smul_smul]
  norm_num

/-- The second parabolic Chern character
`B = ch2(E) - ∑ a (iota_i)_* c1(G^i_a)
      + (1/2) ∑ a^2 r^i_a d_i^2
      + (1/2) ∑_{i≠j} ∑_Z ∑_{a,b} ab r^{ij}_{a,b,Z} [Z]`. -/
noncomputable def B (cup : Cup H2 H4) (D : ChernDatum W swapZ H2 H4) : H4 :=
  D.ch2E
    - ∑ i, ∑ a ∈ W i, a • D.gysin i a
    + (1 / 2 : ℝ) • (∑ i, ∑ a ∈ W i,
        (a * a * (D.r i a : ℝ)) • cup.cup (D.d i) (D.d i))
    + (1 / 2 : ℝ) • D.orderedPairClassSum

/-! ### Unweighted specialization -/

theorem C_of_unweighted (D : ChernDatum W swapZ H2 H4)
    (hW : ∀ i, ∀ a ∈ W i, a = 0) : D.C = D.c1E := by
  unfold C
  have hsum : (∑ i, ∑ a ∈ W i, (a * (D.r i a : ℝ)) • D.d i) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i _
    refine Finset.sum_eq_zero ?_
    intro a ha
    simp [hW i a ha]
  rw [hsum, sub_zero]

theorem gysinSum_of_unweighted (D : ChernDatum W swapZ H2 H4)
    (hW : ∀ i, ∀ a ∈ W i, a = 0) :
    (∑ i, ∑ a ∈ W i, a • D.gysin i a) = 0 := by
  refine Finset.sum_eq_zero ?_
  intro i _
  refine Finset.sum_eq_zero ?_
  intro a ha
  simp [hW i a ha]

theorem diagSum_of_unweighted (cup : Cup H2 H4) (D : ChernDatum W swapZ H2 H4)
    (hW : ∀ i, ∀ a ∈ W i, a = 0) :
    (∑ i, ∑ a ∈ W i, (a * a * (D.r i a : ℝ)) • cup.cup (D.d i) (D.d i)) = 0 := by
  refine Finset.sum_eq_zero ?_
  intro i _
  refine Finset.sum_eq_zero ?_
  intro a ha
  simp [hW i a ha]

theorem orderedPairClassSum_of_unweighted (D : ChernDatum W swapZ H2 H4)
    (hW : ∀ i, ∀ a ∈ W i, a = 0) : D.orderedPairClassSum = 0 := by
  unfold orderedPairClassSum pairInnerClass
  refine Finset.sum_eq_zero ?_
  intro i _
  refine Finset.sum_eq_zero ?_
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero ?_
    intro z _
    refine Finset.sum_eq_zero ?_
    intro a ha
    simp [hW i a ha]

theorem B_of_unweighted (cup : Cup H2 H4) (D : ChernDatum W swapZ H2 H4)
    (hW : ∀ i, ∀ a ∈ W i, a = 0) : D.B cup = D.ch2E := by
  unfold B
  rw [gysinSum_of_unweighted D hW, diagSum_of_unweighted cup D hW,
    orderedPairClassSum_of_unweighted D hW]
  simp

/-! ### Direct sum of parabolic data -/

/-- Direct sum of two parabolic data on the same geometry.  We require
that the divisor classes and pair-stratum classes agree (they are
bundle-independent geometry); ranks, Gysin classes and ordinary Chern
characters add. -/
def directSum (D E : ChernDatum W swapZ H2 H4)
    (_hd : D.d = E.d) (_hpc : D.pairClass = E.pairClass) :
    ChernDatum W swapZ H2 H4 where
  r := fun i a => D.r i a + E.r i a
  r2 := fun i j z a b => D.r2 i j z a b + E.r2 i j z a b
  r2_swap := by
    intro i j z a b
    rw [D.r2_swap i j z a b, E.r2_swap i j z a b]
  c1E := D.c1E + E.c1E
  ch2E := D.ch2E + E.ch2E
  d := D.d
  gysin := fun i a => D.gysin i a + E.gysin i a
  pairClass := D.pairClass
  pairClass_swap := D.pairClass_swap

theorem C_directSum (D E : ChernDatum W swapZ H2 H4)
    (hd : D.d = E.d) (hpc : D.pairClass = E.pairClass) :
    (directSum D E hd hpc).C = D.C + E.C := by
  unfold C directSum
  simp only
  rw [← hd]
  simp_rw [Nat.cast_add, mul_add, add_smul, Finset.sum_add_distrib]
  abel

omit [Module ℝ H4] in
private lemma sum_ite_add_H4 (f g : I → I → H4) :
    (∑ i, ∑ j, if i = j then (0 : H4) else (f i j + g i j)) =
      (∑ i, ∑ j, if i = j then (0 : H4) else f i j) +
        (∑ i, ∑ j, if i = j then (0 : H4) else g i j) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : i = j <;> simp [h]

theorem gysinSum_directSum (D E : ChernDatum W swapZ H2 H4)
    (hd : D.d = E.d) (hpc : D.pairClass = E.pairClass) :
    (∑ i, ∑ a ∈ W i, a • (directSum D E hd hpc).gysin i a) =
      (∑ i, ∑ a ∈ W i, a • D.gysin i a) +
        (∑ i, ∑ a ∈ W i, a • E.gysin i a) := by
  unfold directSum
  simp only
  simp_rw [smul_add, Finset.sum_add_distrib]

theorem diagSum_directSum (cup : Cup H2 H4) (D E : ChernDatum W swapZ H2 H4)
    (hd : D.d = E.d) (hpc : D.pairClass = E.pairClass) :
    (∑ i, ∑ a ∈ W i,
        (a * a * ((directSum D E hd hpc).r i a : ℝ)) •
          cup.cup ((directSum D E hd hpc).d i) ((directSum D E hd hpc).d i)) =
      (∑ i, ∑ a ∈ W i, (a * a * (D.r i a : ℝ)) • cup.cup (D.d i) (D.d i)) +
        (∑ i, ∑ a ∈ W i, (a * a * (E.r i a : ℝ)) • cup.cup (E.d i) (E.d i)) := by
  rw [← hd]
  unfold directSum
  simp only
  simp_rw [Nat.cast_add, mul_add, add_smul, Finset.sum_add_distrib]

theorem pairInnerClass_directSum (D E : ChernDatum W swapZ H2 H4)
    (hd : D.d = E.d) (hpc : D.pairClass = E.pairClass) (i j : I) :
    (directSum D E hd hpc).pairInnerClass i j =
      D.pairInnerClass i j + E.pairInnerClass i j := by
  unfold pairInnerClass directSum
  simp only
  rw [← hpc]
  simp_rw [Nat.cast_add, mul_add, add_smul, Finset.sum_add_distrib]

theorem orderedPairClassSum_directSum (D E : ChernDatum W swapZ H2 H4)
    (hd : D.d = E.d) (hpc : D.pairClass = E.pairClass) :
    (directSum D E hd hpc).orderedPairClassSum =
      D.orderedPairClassSum + E.orderedPairClassSum := by
  unfold orderedPairClassSum
  simp_rw [pairInnerClass_directSum D E hd hpc]
  exact sum_ite_add_H4 D.pairInnerClass E.pairInnerClass

theorem B_directSum (cup : Cup H2 H4) (D E : ChernDatum W swapZ H2 H4)
    (hd : D.d = E.d) (hpc : D.pairClass = E.pairClass) :
    (directSum D E hd hpc).B cup = D.B cup + E.B cup := by
  have hg := gysinSum_directSum D E hd hpc
  have hdiag := diagSum_directSum cup D E hd hpc
  have hp := orderedPairClassSum_directSum D E hd hpc
  unfold B
  rw [hg, hdiag, hp]
  have hch2 : (directSum D E hd hpc).ch2E = D.ch2E + E.ch2E := rfl
  rw [hch2]
  module

end ChernDatum

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : I → Finset ℝ}
variable {Z : I → I → Type*} [∀ i j, Fintype (Z i j)]
variable {swapZ : ∀ i j, Z i j ≃ Z j i}
variable {H2 H4 : Type*} [AddCommGroup H2] [Module ℝ H2]
  [AddCommGroup H4] [Module ℝ H4]

/-- The exact intersection-product assumption `d_i * d_j = ∑_Z [Z]` for
`i ≠ j`, kept as an explicit structure field rather than a postulate. -/
structure IntersectionProductLaw (cup : Cup H2 H4)
    (D : ChernDatum W swapZ H2 H4) : Prop where
  intersection_product : ∀ i j : I, i ≠ j →
    cup.cup (D.d i) (D.d j) = ∑ z : Z i j, D.pairClass i j z

/-- Bundled interface that a genuine cohomology realization instantiates.
The geometric inputs are:

* `H2 = H^2(X; ℝ)` and `H4 = H^4(X; ℝ)` as real vector spaces;
* `cup` the cup product in degrees `(2,2) → 4`;
* `eval4` evaluation against the fundamental class (with polarization
  `p^{n-2}` when `n > 2`);
* `datum`, whose `gysin i a` is the Gysin pushforward
  `(iota_i)_* c1(G^i_a)` from `H^2(D_i; ℝ)` to `H^4(X; ℝ)`, and whose
  `pairClass i j z` is `[Z]`;
* `intersectionProduct`, the relation `d_i * d_j = ∑_Z [Z]` for `i ≠ j`.

No cohomology theory is postulated here; every field is an arbitrary real
vector space or bilinear map. -/
structure CohomologyArithmeticInterface {I : Type*} [Fintype I] [DecidableEq I]
    (W : I → Finset ℝ) {Z : I → I → Type*} [∀ i j, Fintype (Z i j)]
    (swapZ : ∀ i j, Z i j ≃ Z j i)
    (H2 H4 : Type*) [AddCommGroup H2] [Module ℝ H2]
    [AddCommGroup H4] [Module ℝ H4] where
  cup : Cup H2 H4
  eval4 : Eval4 H4
  datum : ChernDatum W swapZ H2 H4
  intersectionProduct : ∀ i j : I, i ≠ j →
    cup.cup (datum.d i) (datum.d j) = ∑ z : Z i j, datum.pairClass i j z

namespace CohomologyArithmeticInterface

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : I → Finset ℝ}
variable {Z : I → I → Type*} [∀ i j, Fintype (Z i j)]
variable {swapZ : ∀ i j, Z i j ≃ Z j i}
variable {H2 H4 : Type*} [AddCommGroup H2] [Module ℝ H2]
  [AddCommGroup H4] [Module ℝ H4]

/-- The first parabolic Chern class of an interface realization. -/
noncomputable def C (X : CohomologyArithmeticInterface W swapZ H2 H4) : H2 :=
  X.datum.C

/-- Consequently the pair-stratum term of `B`, written with the `1/2`
of the ordered formula, equals the unordered sum over `i < j` without
`1/2`. -/
theorem half_orderedPairClassSum_eq_unordered [LinearOrder I]
    (D : ChernDatum W swapZ H2 H4) :
    (1 / 2 : ℝ) • D.orderedPairClassSum = D.unorderedPairClassSum := by
  rw [D.orderedPairClassSum_eq_two_smul_unordered]
  rw [smul_smul]
  norm_num

/-- The second parabolic Chern character of an interface realization. -/
noncomputable def B (X : CohomologyArithmeticInterface W swapZ H2 H4) : H4 :=
  X.datum.B X.cup

/-- Degree-four pairing/evaluation of `B`. -/
noncomputable def evalB (X : CohomologyArithmeticInterface W swapZ H2 H4) : ℝ :=
  X.eval4.eval X.B

/-- Degree pairing of `C` with a polarization class `p`, namely
`∫_X C ∧ p` in the surface case (or after multiplying the appropriate
top degree). -/
noncomputable def parabolicDegree (X : CohomologyArithmeticInterface W swapZ H2 H4)
    (p : H2) : ℝ :=
  X.eval4.eval (X.cup.cup X.C p)

end CohomologyArithmeticInterface

/-! ## Rank-one parabolic line regression -/

section LineRegression

variable {H2 H4 : Type*} [AddCommGroup H2] [Module ℝ H2]
  [AddCommGroup H4] [Module ℝ H4]

noncomputable def lineR2 (i j : Fin 2) (_z : Unit) (_a _b : ℝ) : ℕ :=
  if i = j then 0 else 1

lemma lineR2_swap : ∀ (i j : Fin 2) (z : Unit) (a b : ℝ),
    lineR2 j i z b a = lineR2 i j z a b := by
  intro i j z a b
  unfold lineR2
  fin_cases i <;> fin_cases j <;> simp

noncomputable def linePairClass (cup : Cup H2 H4) (d0 d1 : H2)
    (i j : Fin 2) (_z : Unit) : H4 :=
  if i = 0 ∧ j = 1 then cup.cup d0 d1
  else if i = 1 ∧ j = 0 then cup.cup d1 d0 else 0

lemma linePairClass_swap (cup : Cup H2 H4) (d0 d1 : H2)
    (i j : Fin 2) (z : Unit) :
    linePairClass cup d0 d1 j i z = linePairClass cup d0 d1 i j z := by
  unfold linePairClass
  fin_cases i <;> fin_cases j <;> simp
  · exact cup.comm d1 d0
  · exact (cup.comm d1 d0).symm

/-- A rank-one parabolic line datum with two components, weights `a0, a1`,
ordinary first Chern class `c`, divisor classes `d0, d1`, and pair classes
satisfying the line Gysin/projection-formula consequence
`(iota_i)_* c1(G^i_a) = c1(E) · d_i` and `ch2(E) = c1(E)^2 / 2`. -/
noncomputable def lineDatum (cup : Cup H2 H4) (c d0 d1 : H2) (a0 a1 : ℝ) :
    ChernDatum (I := Fin 2) (Z := fun _ _ => Unit)
      (fun i : Fin 2 => if i = 0 then ({a0} : Finset ℝ) else ({a1} : Finset ℝ))
      (fun _ _ => Equiv.refl Unit) H2 H4 where
  r := fun _ _ => 1
  r2 := lineR2
  r2_swap := lineR2_swap
  c1E := c
  ch2E := (1 / 2 : ℝ) • cup.cup c c
  d := fun i : Fin 2 => if i = 0 then d0 else d1
  gysin := fun i _ => cup.cup c (if i = 0 then d0 else d1)
  pairClass := linePairClass cup d0 d1
  pairClass_swap := linePairClass_swap cup d0 d1

/-- The line datum satisfies the intersection-product assumption: the
pair-stratum classes on the two ordered pairs are `d0 * d1` and `d1 * d0`. -/
theorem lineDatum_intersectionProduct (cup : Cup H2 H4) (c d0 d1 : H2) (a0 a1 : ℝ) :
    IntersectionProductLaw cup (lineDatum cup c d0 d1 a0 a1) := by
  refine ⟨?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [lineDatum, linePairClass]

/-- The Gysin class in the line datum is the projection-formula
specialization `(iota_i)_* c1(G^i_a) = c1(E) · d_i`. -/
theorem lineDatum_gysin_projection (cup : Cup H2 H4) (c d0 d1 : H2) (a0 a1 : ℝ)
    (i : Fin 2) (a : ℝ) :
    (lineDatum cup c d0 d1 a0 a1).gysin i a =
      cup.cup (lineDatum cup c d0 d1 a0 a1).c1E
        ((lineDatum cup c d0 d1 a0 a1).d i) := rfl

/-- **Rank-one regression.**  For a parabolic line with two components,
`B = C^2 / 2`, including the mixed term `a0 a1 d0 d1`.  The hypotheses
used are exactly the line specialization of the projection formula and
`ch2(L) = c1(L)^2 / 2`; no cohomology postulate is assumed. -/
theorem lineDatum_B_eq_half_C_sq (cup : Cup H2 H4) (c d0 d1 : H2) (a0 a1 : ℝ) :
    (lineDatum cup c d0 d1 a0 a1).B cup =
      (1 / 2 : ℝ) • cup.cup (lineDatum cup c d0 d1 a0 a1).C
        (lineDatum cup c d0 d1 a0 a1).C := by
  unfold ChernDatum.B ChernDatum.C ChernDatum.orderedPairClassSum
    ChernDatum.pairInnerClass lineDatum lineR2 linePairClass
  simp only [Fin.sum_univ_two, Finset.sum_singleton, ite_true,
    Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_smul, Finset.sum_const_zero]
  simp [map_add, map_sub, map_smul, cup.comm]
  module

end LineRegression

/-! ## Concrete nonvacuous models and numerical regressions -/

section ConcreteModels

/-- The usual multiplication `ℝ × ℝ → ℝ` as a commutative bilinear cup
product. -/
noncomputable def realCup : Cup ℝ ℝ where
  cup :=
    { toFun := fun x : ℝ => LinearMap.mulLeft ℝ x
      map_add' := by
        intro x y
        ext
        simp [LinearMap.mulLeft_apply]
      map_smul' := by
        intro r x
        ext
        simp [LinearMap.mulLeft_apply] }
  comm := by
    intro x y
    simp [LinearMap.mulLeft_apply, mul_comm]

/-- The degree-four evaluation on `ℝ`-valued degree-four classes. -/
noncomputable def realEval4 : Eval4 ℝ where
  eval := LinearMap.id

/-- Concrete rank-one line with `c1 = 1`, `d0 = d1 = 1`, weights
`1/2` and `1/3`.  Its mixed term is `a0 a1 d0 d1 = 1/6 ≠ 0`. -/
noncomputable abbrev concreteLine :
    ChernDatum (I := Fin 2) (Z := fun _ _ => Unit)
      (fun i : Fin 2 => if i = 0 then ({1 / 2} : Finset ℝ) else ({1 / 3} : Finset ℝ))
      (fun _ _ => Equiv.refl Unit) ℝ ℝ :=
  lineDatum realCup (1 : ℝ) 1 1 (1 / 2) (1 / 3)

theorem concreteLine_C : concreteLine.C = 1 / 6 := by
  unfold ChernDatum.C concreteLine lineDatum
  simp [Fin.sum_univ_two, Finset.sum_singleton]
  norm_num

theorem concreteLine_B : concreteLine.B realCup = 1 / 72 := by
  unfold ChernDatum.B ChernDatum.orderedPairClassSum ChernDatum.pairInnerClass
    concreteLine lineDatum lineR2 linePairClass
  simp [realCup, Fin.sum_univ_two, Finset.sum_singleton]
  norm_num

theorem concreteLine_B_half_C_sq : concreteLine.B realCup = (1 / 2 : ℝ) • realCup.cup concreteLine.C concreteLine.C := by
  rw [lineDatum_B_eq_half_C_sq]

theorem concreteLine_pair_sum : concreteLine.orderedPairClassSum = 1 / 3 := by
  unfold ChernDatum.orderedPairClassSum ChernDatum.pairInnerClass
    concreteLine lineDatum lineR2 linePairClass
  simp [realCup, Fin.sum_univ_two, Finset.sum_singleton]
  norm_num

theorem concreteLine_B_pairTerm :
    (1 / 2 : ℝ) • concreteLine.orderedPairClassSum = 1 / 6 := by
  rw [concreteLine_pair_sum]
  norm_num

theorem concreteLine_mixed_term_ne_zero : (1 / 6 : ℝ) ≠ 0 := by norm_num

/-- Two-component data with a disconnected intersection: `Z 0 1` and
`Z 1 0` both consist of two points `Fin 2`, with nonzero classes `2` and
`3` and nonzero double ranks `1` and `2`. -/
noncomputable abbrev disconnectedW : Fin 2 → Finset ℝ := fun i =>
  if i = 0 then ({1 / 2} : Finset ℝ) else ({1 / 3} : Finset ℝ)

noncomputable def disconnectedR2 (i j : Fin 2) (z : Fin 2) (_a _b : ℝ) : ℕ :=
  if i ≠ j then z.val + 1 else 0

lemma disconnectedR2_swap : ∀ i j (z : Fin 2) (a b : ℝ),
    disconnectedR2 j i ((fun _ _ => Equiv.refl (Fin 2)) i j z) b a =
      disconnectedR2 i j z a b := by
  intro i j z a b
  unfold disconnectedR2
  simp only [Equiv.refl_apply]
  by_cases h : i = j
  · subst h
    simp
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [h, h']

noncomputable def disconnectedPairClass (_i _j : Fin 2) (z : Fin 2) : ℝ :=
  if z.val = 0 then 2 else 3

lemma disconnectedPairClass_swap (i j : Fin 2) (z : Fin 2) :
    disconnectedPairClass j i ((fun _ _ => Equiv.refl (Fin 2)) i j z) =
      disconnectedPairClass i j z := by
  unfold disconnectedPairClass
  simp only [Equiv.refl_apply]
  by_cases h : z.val = 0 <;> simp [h]

noncomputable abbrev disconnectedDatum :
    ChernDatum (I := Fin 2) (Z := fun _ _ => Fin 2)
      disconnectedW (fun _ _ => Equiv.refl (Fin 2)) ℝ ℝ where
  r := fun _ _ => 1
  r2 := disconnectedR2
  r2_swap := disconnectedR2_swap
  c1E := 0
  ch2E := 0
  d := fun _ => 0
  gysin := fun _ _ => 0
  pairClass := disconnectedPairClass
  pairClass_swap := disconnectedPairClass_swap

theorem disconnected_ordered : disconnectedDatum.orderedPairClassSum = 8 / 3 := by
  unfold ChernDatum.orderedPairClassSum ChernDatum.pairInnerClass
    disconnectedDatum disconnectedW
  simp [Fin.sum_univ_two, Finset.sum_singleton,
    disconnectedR2, disconnectedPairClass]
  norm_num

theorem disconnected_unordered : disconnectedDatum.unorderedPairClassSum = 4 / 3 := by
  have hfilter : Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2) =
      {((0 : Fin 2), (1 : Fin 2))} := by
    decide
  unfold ChernDatum.unorderedPairClassSum ChernDatum.pairInnerClass
    disconnectedDatum disconnectedW
  rw [hfilter]
  simp [Fin.sum_univ_two, Finset.sum_singleton,
    disconnectedR2, disconnectedPairClass]
  norm_num

theorem disconnected_ordered_two_smul : disconnectedDatum.orderedPairClassSum =
    (2 : ℝ) • disconnectedDatum.unorderedPairClassSum :=
  ChernDatum.orderedPairClassSum_eq_two_smul_unordered disconnectedDatum

/-- Direct sum of two concrete parabolic lines: `C` and `B` are additive. -/
noncomputable abbrev concreteLine2 :
    ChernDatum (I := Fin 2) (Z := fun _ _ => Unit)
      (fun i : Fin 2 => if i = 0 then ({1 / 2} : Finset ℝ) else ({1 / 3} : Finset ℝ))
      (fun _ _ => Equiv.refl Unit) ℝ ℝ :=
  lineDatum realCup (2 : ℝ) 1 1 (1 / 2) (1 / 3)

theorem concrete_directSum_C :
    (ChernDatum.directSum concreteLine concreteLine2 rfl rfl).C =
      concreteLine.C + concreteLine2.C :=
  ChernDatum.C_directSum concreteLine concreteLine2 rfl rfl

theorem concrete_directSum_B :
    (ChernDatum.directSum concreteLine concreteLine2 rfl rfl).B realCup =
      concreteLine.B realCup + concreteLine2.B realCup :=
  ChernDatum.B_directSum realCup concreteLine concreteLine2 rfl rfl

theorem concreteLine2_C : concreteLine2.C = 7 / 6 := by
  unfold ChernDatum.C concreteLine2 lineDatum
  simp [Fin.sum_univ_two, Finset.sum_singleton]
  norm_num

theorem concreteLine2_B : concreteLine2.B realCup = 49 / 72 := by
  unfold ChernDatum.B ChernDatum.orderedPairClassSum ChernDatum.pairInnerClass
    concreteLine2 lineDatum lineR2 linePairClass
  simp [realCup, Fin.sum_univ_two, Finset.sum_singleton]
  norm_num

theorem concrete_directSum_C_value :
    (ChernDatum.directSum concreteLine concreteLine2 rfl rfl).C = 4 / 3 := by
  rw [concrete_directSum_C, concreteLine_C, concreteLine2_C]
  norm_num

theorem concrete_directSum_B_value :
    (ChernDatum.directSum concreteLine concreteLine2 rfl rfl).B realCup = 25 / 36 := by
  rw [concrete_directSum_B, concreteLine_B, concreteLine2_B]
  norm_num

/-- The bundled interface satisfies the intersection-product law. -/
theorem CohomologyArithmeticInterface.intersectionProductLaw
    (X : CohomologyArithmeticInterface W swapZ H2 H4) :
    IntersectionProductLaw X.cup X.datum :=
  ⟨X.intersectionProduct⟩

/-- The concrete rank-one line realizes the interface nonvacuously. -/
noncomputable def concreteInterface :
    CohomologyArithmeticInterface (Z := fun _ _ => Unit)
      (fun i : Fin 2 => if i = 0 then ({1 / 2} : Finset ℝ) else ({1 / 3} : Finset ℝ))
      (fun _ _ => Equiv.refl Unit) ℝ ℝ where
  cup := realCup
  eval4 := realEval4
  datum := concreteLine
  intersectionProduct := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [concreteLine, lineDatum, linePairClass, realCup]

theorem concreteInterface_evalB : concreteInterface.evalB = 1 / 72 := by
  unfold CohomologyArithmeticInterface.evalB CohomologyArithmeticInterface.B
  simp [concreteInterface, realEval4]
  exact (by
    unfold ChernDatum.B ChernDatum.orderedPairClassSum ChernDatum.pairInnerClass
      concreteLine lineDatum lineR2 linePairClass
    simp [realCup, Fin.sum_univ_two, Finset.sum_singleton]
    norm_num)

theorem concreteInterface_parabolicDegree : concreteInterface.parabolicDegree 1 = 1 / 6 := by
  unfold CohomologyArithmeticInterface.parabolicDegree
    CohomologyArithmeticInterface.C
  simp [concreteInterface, realEval4, realCup]
  unfold ChernDatum.C concreteLine lineDatum
  simp [Fin.sum_univ_two, Finset.sum_singleton]
  norm_num

/-- The line Gysin class obeys the projection-formula consequence
`(iota_i)_* c1(G^i_a) = c1(E) · d_i`. -/
theorem concreteLine_gysin_projection (i : Fin 2) (a : ℝ) :
    (concreteLine.gysin i a) = realCup.cup concreteLine.c1E (concreteLine.d i) := rfl

/-- Concrete unweighted parabolic line: all weights are zero, so `C = c1(E)`
and `B = ch2(E) = c1(E)^2 / 2`. -/
theorem unweightedLine_C :
    (lineDatum realCup (1 : ℝ) 1 1 0 0).C = 1 := by
  rw [ChernDatum.C_of_unweighted
    (W := fun i : Fin 2 => if i = 0 then ({0} : Finset ℝ) else ({0} : Finset ℝ))]
  · rfl
  · intro i a ha
    by_cases h : i = 0 <;> simpa [h] using ha

theorem unweightedLine_B :
    (lineDatum realCup (1 : ℝ) 1 1 0 0).B realCup = 1 / 2 := by
  have hW : ∀ i : Fin 2,
      ∀ a ∈ (fun i : Fin 2 => if i = 0 then ({0} : Finset ℝ) else ({0} : Finset ℝ)) i,
        a = 0 := by
    intro i a ha
    by_cases h : i = 0 <;> simpa [h] using ha
  rw [ChernDatum.B_of_unweighted realCup _ hW]
  unfold lineDatum realCup
  simp

end ConcreteModels

end Parabolic

end Mochizuki
