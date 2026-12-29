module

public import Mochizuki.Parabolic.DoubleGrade
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum

/-!
# Finite parabolic Chern arithmetic

This file develops the pure-algebraic finite arithmetic of the parabolic
Chern class `C = par c₁(E_*)` and the parabolic second Chern character
`B = par ch₂(E_*)`, following `docs/Targets.md` ("Chern classes and numerical
pairings").

The central new results are transformation laws:

* `parC_shift`, `parB_shift`: shifting the real parabolic weights on every
  component by an integer `m i` and twisting the underlying bundle by the
  corresponding line bundle leaves both parabolic classes unchanged.
* `parC_of_refines`, `parB_of_refines`: splitting a jump into several jumps
  with the same real weight (a refinement of the weight indexing) leaves both
  classes unchanged.

The file also records the finite regressions from `docs/Plan.md` (rank-one
line, split direct sum, unweighted case), the exact hypotheses needed for each
identity, and the typed evaluation interface for downstream genuine
cohomology classes.
-/

@[expose] public section

open scoped BigOperators

namespace Mochizuki.Parabolic.ChernLaws

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {C2 : Type*} [AddCommGroup C2] [Module ℝ C2]
variable {C4 : Type*} [AddCommGroup C4] [Module ℝ C4]
variable {D2 : I → Type*} [∀ i, AddCommGroup (D2 i)] [∀ i, Module ℝ (D2 i)]
variable {J : I → Type*} [∀ i, Fintype (J i)]
variable {S : I → I → Type*} [∀ i j, Fintype (S i j)] [∀ i, IsEmpty (S i i)]

/-- A typed finite parabolic Chern datum over `ℝ`.

* `I` indexes the components of the normal-crossing divisor;
* `J i` is the finite set of parabolic jumps on component `i`, with real
  weight `wt i j` and graded rank `rank i j`;
* `S i i'` indexes the irreducible components of `D_i ∩ D_i'` (empty for
  `i = i'`; the self-intersection is kept in the separate `d_i²` term);
* `C2` and `C4` are distinct real vector spaces of degree-two and degree-four
  classes; `D2 i` is the degree-two class space on `D_i`;
* `eval4` and `evalD i` are the typed fundamental-class evaluations, kept
  separate from the class values themselves. -/
structure Datum (I : Type*) [Fintype I] [DecidableEq I]
    (C2 : Type*) [AddCommGroup C2] [Module ℝ C2]
    (C4 : Type*) [AddCommGroup C4] [Module ℝ C4]
    (D2 : I → Type*) [∀ i, AddCommGroup (D2 i)] [∀ i, Module ℝ (D2 i)]
    (J : I → Type*) [∀ i, Fintype (J i)]
    (S : I → I → Type*) [∀ i j, Fintype (S i j)] [∀ i, IsEmpty (S i i)] where
  wt : ∀ i, J i → ℝ
  rank : ∀ i, J i → ℕ
  doubleRank : ∀ i i', S i i' → J i → J i' → ℕ
  rkE : ℕ
  c1 : C2
  ch2 : C4
  divisor : I → C2
  cup : C2 →ₗ[ℝ] C2 →ₗ[ℝ] C4
  gysin : ∀ i, D2 i →ₗ[ℝ] C4
  pullback : ∀ i, C2 →ₗ[ℝ] D2 i
  c1G : ∀ i, J i → D2 i
  stratumClass : ∀ i i', S i i' → C4
  eval4 : C4 →ₗ[ℝ] ℝ
  evalD : ∀ i, D2 i →ₗ[ℝ] ℝ

namespace Datum

variable (d : Datum I C2 C4 D2 J S)

/-- The parabolic first Chern class
`C = c₁(E) - ∑_{i,a} a r^i_a d_i`. -/
noncomputable def parC : C2 :=
  d.c1 - ∑ i, ∑ j : J i, (d.wt i j * (d.rank i j : ℝ)) • d.divisor i

/-- The contribution of the ordered pair `(i, i')` to the pair-stratum sum,
including the factor `ab r^{ii'}_{abZ}`.  The diagonal `i = i'` is zero
because `S i i` is empty. -/
noncomputable def pairTerm (i i' : I) : C4 :=
  ∑ z : S i i', ∑ j : J i, ∑ k : J i',
    (d.wt i j * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
      d.stratumClass i i' z

lemma pairTerm_self_eq_zero (i : I) : d.pairTerm i i = 0 := by
  simp [pairTerm]

/-- The parabolic second Chern character
`B = ch₂(E) - ∑_{i,a} a (ι_i)_* c₁(G^i_a)
     + ½ ∑_{i,a} a² r^i_a d_i²
     + ½ ∑_{i ≠ j} ∑_Z ∑_{a,b} ab r^{ij}_{abZ} [Z]`.

The double sum is written over all ordered pairs `(i, i')`; the diagonal
vanishes since `S i i` is empty. -/
noncomputable def parB : C4 :=
  d.ch2
    - (∑ i, ∑ j : J i, d.wt i j • d.gysin i (d.c1G i j))
    + (1 / 2 : ℝ) • (∑ i, ∑ j : J i,
        ((d.wt i j) ^ 2 * (d.rank i j : ℝ)) •
          d.cup (d.divisor i) (d.divisor i))
    + (1 / 2 : ℝ) • (∑ i, ∑ i', d.pairTerm i i')

/-- The parabolic degree pairing `∫_X C · p` in the degree-(2,2) truncation. -/
noncomputable def parDegP (p : C2) : ℝ :=
  d.eval4 (d.cup d.parC p)

/-- The degree-four evaluation `∫_X B` in the degree-4 truncation. -/
noncomputable def evalB : ℝ :=
  d.eval4 d.parB

end Datum

/-- Explicit geometric hypotheses under which the arithmetic identities
(rank-one line, direct sum, weight-shift invariance, refinement invariance)
are proved.

All fields are statements about the finite datum; they are hypotheses of
theorems, not global axioms.  Later genuine cohomology classes, cup products,
Gysin pushforwards and fundamental-class evaluations instantiate them. -/
structure Laws (d : Datum I C2 C4 D2 J S) : Prop where
  /-- Sum of graded ranks on every component equals the rank of the bundle. -/
  rank_sum : ∀ i, ∑ j : J i, d.rank i j = d.rkE
  /-- First marginal of the double-graded ranks on each pair stratum. -/
  margLeft : ∀ i i' (_h : i ≠ i') z j,
    ∑ k : J i', d.doubleRank i i' z j k = d.rank i j
  /-- Second marginal of the double-graded ranks on each pair stratum. -/
  margRight : ∀ i i' (_h : i ≠ i') z k,
    ∑ j : J i, d.doubleRank i i' z j k = d.rank i' k
  /-- First Chern class of the restricted filtered bundle is the sum of the
  graded first Chern classes. -/
  c1G_sum : ∀ i, ∑ j : J i, d.c1G i j = d.pullback i d.c1
  /-- The product of two distinct divisor classes is the sum of the pair
  stratum classes. -/
  cup_divisor_eq : ∀ i i' (_h : i ≠ i'),
    d.cup (d.divisor i) (d.divisor i') = ∑ z : S i i', d.stratumClass i i' z
  /-- Projection formula for `ι_i : D_i ↪ X`. -/
  proj : ∀ i (x : C2), d.gysin i (d.pullback i x) = d.cup x (d.divisor i)
  /-- Symmetry of the degree-two cup product. -/
  cup_comm : ∀ x y : C2, d.cup x y = d.cup y x
  /-- Gysin pushforward is compatible with fundamental-class evaluation. -/
  eval_gysin : ∀ i (y : D2 i), d.eval4 (d.gysin i y) = d.evalD i y

/-! ### Unweighted reduction -/

/-- If all parabolic weights are zero, the parabolic Chern class is the
ordinary first Chern class. -/
theorem parC_eq_c1_of_wt_zero (d : Datum I C2 C4 D2 J S)
    (h0 : ∀ i j, d.wt i j = 0) : d.parC = d.c1 := by
  simp [Datum.parC, h0]

/-- If all parabolic weights are zero, the parabolic second Chern character is
the ordinary second Chern character. -/
theorem parB_eq_ch2_of_wt_zero (d : Datum I C2 C4 D2 J S)
    (h0 : ∀ i j, d.wt i j = 0) : d.parB = d.ch2 := by
  simp [Datum.parB, Datum.pairTerm, h0]


/-! ### Basic helper lemmas for finite sums and the cup product -/

private lemma sum_eq_of_forall_eq {κ : Type*} [Fintype κ] {M : Type*}
    [AddCommMonoid M] (j₀ : κ) (h : ∀ j : κ, j = j₀) (f : κ → M) :
    (∑ j, f j) = f j₀ := by
  apply Finset.sum_eq_single j₀
  · intro b _ hb
    exact (hb (h b)).elim
  · intro hmem
    exact (hmem (Finset.mem_univ j₀)).elim

/-- Splitting a double sum into its diagonal and ordered off-diagonal part. -/
private lemma sum_all_eq_diag_add_erase {M : Type*} [AddCommMonoid M]
    (f : I → I → M) :
    (∑ i, ∑ i', f i i') = (∑ i, f i i) + ∑ i, ∑ i' ∈ Finset.univ.erase i, f i i' := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (Finset.add_sum_erase Finset.univ (fun i' => f i i') (Finset.mem_univ i)).symm

lemma cup_sum_left (d : Datum I C2 C4 D2 J S) {κ : Type*} [Fintype κ]
    (f : κ → C2) (y : C2) :
    d.cup (∑ i, f i) y = ∑ i, d.cup (f i) y := by
  rw [map_sum]
  exact LinearMap.sum_apply Finset.univ (fun i => d.cup (f i)) y

lemma cup_smul_left (d : Datum I C2 C4 D2 J S) (a : ℝ) (x y : C2) :
    d.cup (a • x) y = a • d.cup x y := by
  rw [map_smul]
  exact LinearMap.smul_apply a (d.cup x) y

lemma cup_sum_right (d : Datum I C2 C4 D2 J S) {κ : Type*} [Fintype κ]
    (x : C2) (f : κ → C2) :
    d.cup x (∑ i, f i) = ∑ i, d.cup x (f i) := by
  exact map_sum (d.cup x) f Finset.univ

lemma cup_smul_right (d : Datum I C2 C4 D2 J S) (a : ℝ) (x y : C2) :
    d.cup x (a • y) = a • d.cup x y := by
  exact map_smul (d.cup x) a y

/-! ### Rank-one regression: a parabolic line satisfies `B = ½ C²` -/

/-- For a rank-one parabolic line (one jump per component, rank one on it,
`ch₂(E) = ½ c₁(E)²`, and the graded piece is the restriction of the line),
the parabolic second Chern character equals `½ C²`, including the mixed
term. -/
theorem parB_eq_half_cup_parC_parC_rankOne (d : Datum I C2 C4 D2 J S)
    (hlaw : Laws d) (j₀ : ∀ i, J i) (hJ : ∀ i (j : J i), j = j₀ i)
    (hrank : ∀ i, d.rank i (j₀ i) = 1)
    (hch2 : d.ch2 = (1 / 2 : ℝ) • d.cup d.c1 d.c1)
    (hc1G : ∀ i, d.c1G i (j₀ i) = d.pullback i d.c1) :
    d.parB = (1 / 2 : ℝ) • d.cup d.parC d.parC := by
  classical
  let w : I → ℝ := fun i => d.wt i (j₀ i)
  let S2 : C2 := ∑ i, w i • d.divisor i
  let G : C4 := ∑ i, w i • d.cup d.c1 (d.divisor i)
  let diag : C4 := ∑ i, (w i) ^ 2 • d.cup (d.divisor i) (d.divisor i)
  let offdiag : C4 := ∑ i, ∑ i' ∈ Finset.univ.erase i,
    (w i * w i') • d.cup (d.divisor i) (d.divisor i')
  let H : C4 := ∑ i, ∑ i', (w i * w i') • d.cup (d.divisor i) (d.divisor i')
  -- Rewrite `parC`.
  have hC : d.parC = d.c1 - S2 := by
    unfold Datum.parC
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_eq_of_forall_eq (j₀ i) (hJ i)]
    simp [w, hrank i]
  -- Rewrite the Gysin sum.
  have hGys : (∑ i, ∑ j : J i, d.wt i j • d.gysin i (d.c1G i j)) = G := by
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_eq_of_forall_eq (j₀ i) (hJ i)]
    rw [hc1G i, hlaw.proj i d.c1]
  -- Rewrite the diagonal sum.
  have hDiag : (∑ i, ∑ j : J i,
      ((d.wt i j) ^ 2 * (d.rank i j : ℝ)) •
        d.cup (d.divisor i) (d.divisor i)) = diag := by
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_eq_of_forall_eq (j₀ i) (hJ i)]
    simp [w, hrank i]
  -- A single pair term at the unique jumps.
  have hPairTerm : ∀ i i' (_h : i ≠ i'),
      d.pairTerm i i' = (w i * w i') • d.cup (d.divisor i) (d.divisor i') := by
    intro i i' hne
    unfold Datum.pairTerm
    rw [hlaw.cup_divisor_eq i i' hne, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [sum_eq_of_forall_eq (j₀ i) (hJ i)]
    rw [sum_eq_of_forall_eq (j₀ i') (hJ i')]
    have hr2 : d.doubleRank i i' z (j₀ i) (j₀ i') = 1 := by
      have hm := hlaw.margLeft i i' hne z (j₀ i)
      rw [sum_eq_of_forall_eq (j₀ i') (hJ i')
        (fun k => d.doubleRank i i' z (j₀ i) k)] at hm
      simpa [hrank i] using hm
    simp [w, hr2]
  -- Rewrite the pair sum.
  have hPair : (∑ i, ∑ i', d.pairTerm i i') = offdiag := by
    rw [sum_all_eq_diag_add_erase (fun i i' => d.pairTerm i i')]
    simp only [Datum.pairTerm_self_eq_zero, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro i' hi'
    exact hPairTerm i i' (Finset.mem_erase.mp hi').1.symm
  -- Split `H` into diagonal and off-diagonal.
  have hH : H = diag + offdiag := by
    unfold H diag offdiag
    rw [sum_all_eq_diag_add_erase
      (fun i i' => (w i * w i') • d.cup (d.divisor i) (d.divisor i'))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_two]
  -- Rewrite `cup c₁ S2` and `cup S2 S2`.
  have hCupC1S : d.cup d.c1 S2 = G := by
    unfold S2 G
    rw [cup_sum_right]
    apply Finset.sum_congr rfl
    intro i _
    rw [cup_smul_right]
  have hCupSS : d.cup S2 S2 = H := by
    unfold S2 H
    rw [cup_sum_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [cup_smul_left]
    rw [cup_sum_right]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i' _
    rw [cup_smul_right, smul_smul]
  -- Expand `C² = cup (c₁ - S2) (c₁ - S2)`.
  have hSquare : d.cup d.parC d.parC =
      d.cup d.c1 d.c1 - (2 : ℝ) • G + H := by
    rw [hC]
    rw [map_sub (d.cup (d.c1 - S2)) d.c1 S2]
    simp only [map_sub, LinearMap.sub_apply]
    rw [hlaw.cup_comm S2 d.c1]
    rw [hCupC1S, hCupSS]
    rw [two_smul]
    abel
  -- Put `parB` in the same normal form.
  have hB : d.parB =
      (1 / 2 : ℝ) • d.cup d.c1 d.c1 - G + (1 / 2 : ℝ) • diag +
        (1 / 2 : ℝ) • offdiag := by
    unfold Datum.parB
    rw [hch2, hGys, hDiag, hPair]
  rw [hB, hSquare, hH]
  simp only [smul_add, smul_sub, smul_smul]
  norm_num
  abel


/-! ### Split direct sums: additivity of `C` and `B` -/

/-- Two data share the same base geometry when all divisor, cup-product, Gysin,
stratum and evaluation data agree.  Only the parabolic ranks and the ordinary
Chern data differ. -/
structure SameBase (d₁ d₂ : Datum I C2 C4 D2 J S) : Prop where
  wt : d₂.wt = d₁.wt
  divisor : d₂.divisor = d₁.divisor
  cup : d₂.cup = d₁.cup
  gysin : d₂.gysin = d₁.gysin
  pullback : d₂.pullback = d₁.pullback
  stratumClass : d₂.stratumClass = d₁.stratumClass
  eval4 : d₂.eval4 = d₁.eval4
  evalD : d₂.evalD = d₁.evalD

/-- The split direct sum of two parabolic data: weights and base geometry are
shared, ranks, double ranks, ordinary Chern classes and graded first Chern
classes add. -/
noncomputable def directSum (d₁ d₂ : Datum I C2 C4 D2 J S) :
    Datum I C2 C4 D2 J S where
  wt := d₁.wt
  rank := fun i j => d₁.rank i j + d₂.rank i j
  doubleRank := fun i i' z j k => d₁.doubleRank i i' z j k + d₂.doubleRank i i' z j k
  rkE := d₁.rkE + d₂.rkE
  c1 := d₁.c1 + d₂.c1
  ch2 := d₁.ch2 + d₂.ch2
  divisor := d₁.divisor
  cup := d₁.cup
  gysin := d₁.gysin
  pullback := d₁.pullback
  c1G := fun i j => d₁.c1G i j + d₂.c1G i j
  stratumClass := d₁.stratumClass
  eval4 := d₁.eval4
  evalD := d₁.evalD

/-- Additivity of the parabolic first Chern class under split direct sum. -/
theorem parC_directSum (d₁ d₂ : Datum I C2 C4 D2 J S) (hb : SameBase d₁ d₂) :
    (directSum d₁ d₂).parC = d₁.parC + d₂.parC := by
  simp only [Datum.parC]
  rw [hb.divisor, hb.wt]
  unfold directSum
  simp only [Nat.cast_add, mul_add, add_smul, Finset.sum_add_distrib]
  abel

/-- Additivity of the parabolic second Chern character under split direct sum. -/
theorem parB_directSum (d₁ d₂ : Datum I C2 C4 D2 J S) (hb : SameBase d₁ d₂) :
    (directSum d₁ d₂).parB = d₁.parB + d₂.parB := by
  simp only [Datum.parB, Datum.pairTerm]
  rw [hb.divisor, hb.cup, hb.gysin, hb.stratumClass, hb.wt]
  unfold directSum
  simp only [map_add, Nat.cast_add, mul_add, add_smul, Finset.sum_add_distrib,
    smul_add]
  abel


/-! ### Weight-shift / integral-twist invariance -/

/-- The first Chern class `l = ∑_i m_i d_i` of the twisting line bundle. -/
noncomputable def twistClass (d : Datum I C2 C4 D2 J S) (m : I → ℤ) : C2 :=
  ∑ i, (m i : ℝ) • d.divisor i

lemma cup_twist_right (d : Datum I C2 C4 D2 J S) (m : I → ℤ) (x : C2) :
    d.cup x (twistClass d m) = ∑ i, (m i : ℝ) • d.cup x (d.divisor i) := by
  unfold twistClass
  rw [cup_sum_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [cup_smul_right]

lemma cup_twist_left (d : Datum I C2 C4 D2 J S) (m : I → ℤ) (y : C2) :
    d.cup (twistClass d m) y = ∑ i, (m i : ℝ) • d.cup (d.divisor i) y := by
  unfold twistClass
  rw [cup_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [cup_smul_left]

lemma cup_twist_twist (d : Datum I C2 C4 D2 J S) (m : I → ℤ) :
    d.cup (twistClass d m) (twistClass d m) =
      ∑ i, ∑ i', ((m i : ℝ) * (m i' : ℝ)) •
        d.cup (d.divisor i) (d.divisor i') := by
  rw [cup_twist_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [cup_twist_right, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i' _
  rw [smul_smul]

/-- The datum obtained by shifting the real weight on component `i` by the
integer `m i` and twisting the underlying bundle by the line bundle with first
Chern class `l = ∑ m_i d_i`. -/
noncomputable def shiftData (d : Datum I C2 C4 D2 J S) (m : I → ℤ) :
    Datum I C2 C4 D2 J S where
  wt := fun i j => d.wt i j + (m i : ℝ)
  rank := d.rank
  doubleRank := d.doubleRank
  rkE := d.rkE
  c1 := d.c1 + (d.rkE : ℝ) • twistClass d m
  ch2 := d.ch2 + d.cup d.c1 (twistClass d m) +
    ((d.rkE : ℝ) / 2) • d.cup (twistClass d m) (twistClass d m)
  divisor := d.divisor
  cup := d.cup
  gysin := d.gysin
  pullback := d.pullback
  c1G := fun i j => d.c1G i j +
    (d.rank i j : ℝ) • d.pullback i (twistClass d m)
  stratumClass := d.stratumClass
  eval4 := d.eval4
  evalD := d.evalD

/-- The parabolic first Chern class is invariant under an integral weight shift
accompanied by the corresponding line-bundle twist. -/
theorem parC_shift (d : Datum I C2 C4 D2 J S) (hlaw : Laws d) (m : I → ℤ) :
    (shiftData d m).parC = d.parC := by
  let r : ℝ := (d.rkE : ℝ)
  let l : C2 := twistClass d m
  have hmass : (∑ i, ∑ j : J i,
      ((m i : ℝ) * (d.rank i j : ℝ)) • d.divisor i) = r • l := by
    have hinner : ∀ i : I,
        (∑ j : J i, ((m i : ℝ) * (d.rank i j : ℝ)) • d.divisor i) =
          ((m i : ℝ) * r) • d.divisor i := by
      intro i
      rw [← Finset.sum_smul]
      congr 1
      rw [← Finset.mul_sum, ← Nat.cast_sum, hlaw.rank_sum i]
    simp_rw [hinner]
    change (∑ x, ((m x : ℝ) * r) • d.divisor x) =
      r • ∑ x, (m x : ℝ) • d.divisor x
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, mul_comm (m i : ℝ) r]
  unfold Datum.parC shiftData
  simp only [add_mul, add_smul, Finset.sum_add_distrib]
  rw [hmass]
  abel


/-! ### Summation lemmas for double-graded ranks and pair strata -/

lemma double_wt_left (d : Datum I C2 C4 D2 J S) (hlaw : Laws d)
    (i i' : I) (h : i ≠ i') (z : S i i') :
    (∑ j : J i, ∑ k : J i',
        d.wt i j * (d.doubleRank i i' z j k : ℝ)) =
      ∑ j : J i, d.wt i j * (d.rank i j : ℝ) := by
  calc (∑ j : J i, ∑ k : J i', d.wt i j * (d.doubleRank i i' z j k : ℝ))
      = ∑ j : J i, d.wt i j * (∑ k : J i', (d.doubleRank i i' z j k : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
    _ = ∑ j : J i, d.wt i j * (d.rank i j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        rw [← Nat.cast_sum, hlaw.margLeft i i' h z j]

lemma double_wt_right (d : Datum I C2 C4 D2 J S) (hlaw : Laws d)
    (i i' : I) (h : i ≠ i') (z : S i i') :
    (∑ j : J i, ∑ k : J i',
        d.wt i' k * (d.doubleRank i i' z j k : ℝ)) =
      ∑ k : J i', d.wt i' k * (d.rank i' k : ℝ) := by
  rw [Finset.sum_comm]
  calc (∑ k : J i', ∑ j : J i, d.wt i' k * (d.doubleRank i i' z j k : ℝ))
      = ∑ k : J i', d.wt i' k * (∑ j : J i, (d.doubleRank i i' z j k : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
    _ = ∑ k : J i', d.wt i' k * (d.rank i' k : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        rw [← Nat.cast_sum, hlaw.margRight i i' h z k]

lemma double_wt_total (d : Datum I C2 C4 D2 J S) (hlaw : Laws d)
    (i i' : I) (h : i ≠ i') (z : S i i') :
    (∑ j : J i, ∑ k : J i', (d.doubleRank i i' z j k : ℝ)) = (d.rkE : ℝ) := by
  calc (∑ j : J i, ∑ k : J i', (d.doubleRank i i' z j k : ℝ))
      = ∑ j : J i, (d.rank i j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Nat.cast_sum, hlaw.margLeft i i' h z j]
    _ = (d.rkE : ℝ) := by
        rw [← Nat.cast_sum, hlaw.rank_sum i]

/-- For any coefficient function on ordered pairs of components, the sum of the
pair-stratum classes over all `(i, i')` and all components of `D_i ∩ D_i'`
equals the ordered off-diagonal sum of the product divisor classes. -/
lemma stratum_sum_smul_eq (d : Datum I C2 C4 D2 J S) (hlaw : Laws d)
    (c : I → I → ℝ) :
    (∑ i, ∑ i', ∑ z : S i i', c i i' • d.stratumClass i i' z) =
      ∑ i, ∑ i' ∈ Finset.univ.erase i,
        c i i' • d.cup (d.divisor i) (d.divisor i') := by
  rw [sum_all_eq_diag_add_erase
    (fun i i' => ∑ z : S i i', c i i' • d.stratumClass i i' z)]
  have hdiag : ∀ i : I,
      (∑ z : S i i, c i i • d.stratumClass i i z) = 0 := by
    intro i
    exact Fintype.sum_empty (fun z : S i i => c i i • d.stratumClass i i z)
  simp only [hdiag, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro i' hi'
  have hne : i ≠ i' := (Finset.mem_erase.mp hi').1.symm
  rw [← Finset.smul_sum, hlaw.cup_divisor_eq i i' hne]

private lemma sum_offdiag_swap {M : Type*} [AddCommGroup M] (f : I → I → M) :
    (∑ i, ∑ i' ∈ Finset.univ.erase i, f i i') =
      ∑ i, ∑ i' ∈ Finset.univ.erase i, f i' i := by
  have h1 := sum_all_eq_diag_add_erase f
  have h2 := sum_all_eq_diag_add_erase (fun i i' => f i' i)
  have hcomm : (∑ i, ∑ i', f i i') = ∑ i, ∑ i', f i' i := Finset.sum_comm
  exact add_left_cancel (h1.symm.trans (hcomm.trans h2))


/-- The parabolic second Chern character is invariant under an integral weight
shift accompanied by the corresponding line-bundle twist, provided the
geometric hypotheses `Laws d` hold. -/
theorem parB_shift (d : Datum I C2 C4 D2 J S) (hlaw : Laws d) (m : I → ℤ) :
    (shiftData d m).parB = d.parB := by
  classical
  let μ : I → ℝ := fun i => (m i : ℝ)
  let r : ℝ := (d.rkE : ℝ)
  let l : C2 := twistClass d m
  let s : I → ℝ := fun i => ∑ j : J i, d.wt i j * (d.rank i j : ℝ)
  let X : I → C4 := fun i => d.cup (d.divisor i) (d.divisor i)
  let Gys : C4 := ∑ i, ∑ j : J i, d.wt i j • d.gysin i (d.c1G i j)
  let Diag : C4 := ∑ i, ∑ j : J i,
    ((d.wt i j) ^ 2 * (d.rank i j : ℝ)) • X i
  let Pair : C4 := ∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
    (d.wt i j * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
      d.stratumClass i i' z
  let GysA : C4 := ∑ i, s i • d.cup l (d.divisor i)
  let DiagA : C4 := ∑ i, (2 * μ i * s i) • X i
  let DiagB : C4 := ∑ i, (μ i ^ 2 * r) • X i
  let Pair2 : C4 := ∑ i, ∑ i', ∑ z : S i i',
    (μ i' * s i) • d.stratumClass i i' z
  let Pair3 : C4 := ∑ i, ∑ i', ∑ z : S i i',
    (μ i * s i') • d.stratumClass i i' z
  let Pair4 : C4 := ∑ i, ∑ i', ∑ z : S i i',
    (μ i * μ i' * r) • d.stratumClass i i' z
  -- Gysin part of the shift.
  have hGysTerm : ∀ i j,
      (d.wt i j + μ i) •
          d.gysin i (d.c1G i j + (d.rank i j : ℝ) • d.pullback i l)
        = d.wt i j • d.gysin i (d.c1G i j)
          + (d.wt i j * (d.rank i j : ℝ)) • d.gysin i (d.pullback i l)
          + μ i • d.gysin i (d.c1G i j)
          + (μ i * (d.rank i j : ℝ)) • d.gysin i (d.pullback i l) := by
    intro i j
    rw [map_add, map_smul, smul_add, add_smul]
    simp only [add_smul, smul_smul, add_mul]
    abel
  have hGys' :
      (∑ i, ∑ j : J i, (d.wt i j + μ i) •
          d.gysin i (d.c1G i j + (d.rank i j : ℝ) • d.pullback i l))
        = Gys + GysA + d.cup d.c1 l + r • d.cup l l := by
    have h1 : (∑ i, ∑ j : J i, (d.wt i j + μ i) •
          d.gysin i (d.c1G i j + (d.rank i j : ℝ) • d.pullback i l))
        = ∑ i, ∑ j : J i, (d.wt i j • d.gysin i (d.c1G i j)
          + (d.wt i j * (d.rank i j : ℝ)) • d.gysin i (d.pullback i l)
          + μ i • d.gysin i (d.c1G i j)
          + (μ i * (d.rank i j : ℝ)) • d.gysin i (d.pullback i l)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hGysTerm i j
    have hT1 : (∑ i, ∑ j : J i, d.wt i j • d.gysin i (d.c1G i j)) = Gys := rfl
    have hT2 : (∑ i, ∑ j : J i,
        (d.wt i j * (d.rank i j : ℝ)) • d.gysin i (d.pullback i l)) = GysA := by
      unfold GysA
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [hlaw.proj i l]
      rw [← Finset.sum_smul]
    have hT3 : (∑ i, ∑ j : J i, μ i • d.gysin i (d.c1G i j)) = d.cup d.c1 l := by
      rw [cup_twist_right d m d.c1]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.smul_sum]
      congr 1
      rw [← map_sum, hlaw.c1G_sum i, hlaw.proj i d.c1]
    have hT4 : (∑ i, ∑ j : J i,
        (μ i * (d.rank i j : ℝ)) • d.gysin i (d.pullback i l)) =
          r • d.cup l l := by
      rw [cup_twist_right d m l]
      have hinner : ∀ i : I,
          (∑ j : J i, (μ i * (d.rank i j : ℝ)) • d.gysin i (d.pullback i l))
            = (μ i * r) • d.cup l (d.divisor i) := by
        intro i
        simp_rw [hlaw.proj i l]
        rw [← Finset.sum_smul]
        congr 1
        rw [← Finset.mul_sum, ← Nat.cast_sum, hlaw.rank_sum i]
      simp_rw [hinner]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, mul_comm r (μ i)]
    calc (∑ i, ∑ j : J i, (d.wt i j + μ i) •
          d.gysin i (d.c1G i j + (d.rank i j : ℝ) • d.pullback i l))
        = ∑ i, ∑ j : J i, (d.wt i j • d.gysin i (d.c1G i j)
          + (d.wt i j * (d.rank i j : ℝ)) • d.gysin i (d.pullback i l)
          + μ i • d.gysin i (d.c1G i j)
          + (μ i * (d.rank i j : ℝ)) • d.gysin i (d.pullback i l)) := h1
      _ = (∑ i, ∑ j : J i, d.wt i j • d.gysin i (d.c1G i j))
            + (∑ i, ∑ j : J i,
                (d.wt i j * (d.rank i j : ℝ)) • d.gysin i (d.pullback i l))
            + (∑ i, ∑ j : J i, μ i • d.gysin i (d.c1G i j))
            + (∑ i, ∑ j : J i,
                (μ i * (d.rank i j : ℝ)) • d.gysin i (d.pullback i l)) := by
          simp only [Finset.sum_add_distrib]
      _ = Gys + GysA + d.cup d.c1 l + r • d.cup l l := by
          rw [hT1, hT2, hT3, hT4]
  -- Diagonal `d_i²` part of the shift.
  have hDiagTerm : ∀ i : I,
      (∑ j : J i, (((d.wt i j + μ i) ^ 2 * (d.rank i j : ℝ)) • X i)) =
        (∑ j : J i, ((d.wt i j) ^ 2 * (d.rank i j : ℝ)) • X i)
          + (2 * μ i * s i) • X i
          + (μ i ^ 2 * r) • X i := by
    intro i
    have hpt : ∀ j : J i,
        (((d.wt i j + μ i) ^ 2 * (d.rank i j : ℝ)) • X i) =
          ((d.wt i j) ^ 2 * (d.rank i j : ℝ)) • X i
            + ((2 * μ i) * (d.wt i j * (d.rank i j : ℝ))) • X i
            + (μ i ^ 2 * (d.rank i j : ℝ)) • X i := by
      intro j
      rw [show (d.wt i j + μ i) ^ 2 * (d.rank i j : ℝ) =
          (d.wt i j) ^ 2 * (d.rank i j : ℝ)
            + (2 * μ i) * (d.wt i j * (d.rank i j : ℝ))
            + μ i ^ 2 * (d.rank i j : ℝ) from by ring]
      rw [add_smul, add_smul]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hb : (∑ j : J i, ((2 * μ i) * (d.wt i j * (d.rank i j : ℝ))) • X i)
        = (2 * μ i * s i) • X i := by
      rw [← Finset.sum_smul]
      congr 1
      have hs : s i = ∑ j : J i, d.wt i j * (d.rank i j : ℝ) := rfl
      rw [hs, Finset.mul_sum]
    have hc : (∑ j : J i, (μ i ^ 2 * (d.rank i j : ℝ)) • X i)
        = (μ i ^ 2 * r) • X i := by
      rw [← Finset.sum_smul]
      congr 1
      rw [← Finset.mul_sum, ← Nat.cast_sum, hlaw.rank_sum i]
    rw [hb, hc]
  have hDiag' :
      (∑ i, ∑ j : J i, (((d.wt i j + μ i) ^ 2 * (d.rank i j : ℝ)) • X i))
        = Diag + DiagA + DiagB := by
    simp_rw [hDiagTerm]
    simp only [Finset.sum_add_distrib]
    rfl
  -- Pair-stratum part of the shift.
  have hPairTerm : ∀ i i' z j k,
      ((d.wt i j + μ i) * (d.wt i' k + μ i') *
          (d.doubleRank i i' z j k : ℝ)) • d.stratumClass i i' z
        = (d.wt i j * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
            d.stratumClass i i' z
          + (μ i' * d.wt i j * (d.doubleRank i i' z j k : ℝ)) •
            d.stratumClass i i' z
          + (μ i * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
            d.stratumClass i i' z
          + (μ i * μ i' * (d.doubleRank i i' z j k : ℝ)) •
            d.stratumClass i i' z := by
    intro i i' z j k
    have hc : (d.wt i j + μ i) * (d.wt i' k + μ i') *
          (d.doubleRank i i' z j k : ℝ) =
        d.wt i j * d.wt i' k * (d.doubleRank i i' z j k : ℝ)
          + μ i' * d.wt i j * (d.doubleRank i i' z j k : ℝ)
          + μ i * d.wt i' k * (d.doubleRank i i' z j k : ℝ)
          + μ i * μ i' * (d.doubleRank i i' z j k : ℝ) := by ring
    rw [hc, add_smul, add_smul, add_smul]
  have hPair' :
      (∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
        ((d.wt i j + μ i) * (d.wt i' k + μ i') *
          (d.doubleRank i i' z j k : ℝ)) • d.stratumClass i i' z)
        = Pair + Pair2 + Pair3 + Pair4 := by
    have hP1 : (∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
        (d.wt i j * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
          d.stratumClass i i' z) = Pair := rfl
    have hP2 : (∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
        (μ i' * d.wt i j * (d.doubleRank i i' z j k : ℝ)) •
          d.stratumClass i i' z) = Pair2 := by
      unfold Pair2
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro i' _
      apply Finset.sum_congr rfl
      intro z _
      have hne : i ≠ i' := by
        rintro rfl
        exact isEmptyElim z
      calc (∑ j : J i, ∑ k : J i',
            (μ i' * d.wt i j * (d.doubleRank i i' z j k : ℝ)) •
              d.stratumClass i i' z)
          = ∑ j : J i, (∑ k : J i',
              μ i' * d.wt i j * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z := by
              apply Finset.sum_congr rfl
              intro j _
              exact (Finset.sum_smul).symm
        _ = (∑ j : J i, ∑ k : J i',
              μ i' * d.wt i j * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z := (Finset.sum_smul).symm
        _ = (μ i' * s i) • d.stratumClass i i' z := by
              congr 1
              calc (∑ j : J i, ∑ k : J i',
                    μ i' * d.wt i j * (d.doubleRank i i' z j k : ℝ))
                  = ∑ j : J i,
                      μ i' * (∑ k : J i', d.wt i j * (d.doubleRank i i' z j k : ℝ)) := by
                      apply Finset.sum_congr rfl
                      intro j _
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro k _
                      ring
                _ = μ i' * ∑ j : J i, ∑ k : J i',
                      d.wt i j * (d.doubleRank i i' z j k : ℝ) := by
                      rw [Finset.mul_sum]
                _ = μ i' * (∑ j : J i, d.wt i j * (d.rank i j : ℝ)) := by
                      rw [double_wt_left d hlaw i i' hne z]
                _ = μ i' * s i := rfl
    have hP3 : (∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
        (μ i * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
          d.stratumClass i i' z) = Pair3 := by
      unfold Pair3
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro i' _
      apply Finset.sum_congr rfl
      intro z _
      have hne : i ≠ i' := by
        rintro rfl
        exact isEmptyElim z
      calc (∑ j : J i, ∑ k : J i',
            (μ i * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
              d.stratumClass i i' z)
          = ∑ j : J i, (∑ k : J i',
              μ i * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z := by
              apply Finset.sum_congr rfl
              intro j _
              exact (Finset.sum_smul).symm
        _ = (∑ j : J i, ∑ k : J i',
              μ i * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z := (Finset.sum_smul).symm
        _ = (μ i * s i') • d.stratumClass i i' z := by
              congr 1
              calc (∑ j : J i, ∑ k : J i',
                    μ i * d.wt i' k * (d.doubleRank i i' z j k : ℝ))
                  = μ i * (∑ j : J i, ∑ k : J i',
                      d.wt i' k * (d.doubleRank i i' z j k : ℝ)) := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro j _
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro k _
                      ring
                _ = μ i * (∑ k : J i', d.wt i' k * (d.rank i' k : ℝ)) := by
                      rw [double_wt_right d hlaw i i' hne z]
                _ = μ i * s i' := rfl
    have hP4 : (∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
        (μ i * μ i' * (d.doubleRank i i' z j k : ℝ)) •
          d.stratumClass i i' z) = Pair4 := by
      unfold Pair4
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro i' _
      apply Finset.sum_congr rfl
      intro z _
      have hne : i ≠ i' := by
        rintro rfl
        exact isEmptyElim z
      calc (∑ j : J i, ∑ k : J i',
            (μ i * μ i' * (d.doubleRank i i' z j k : ℝ)) •
              d.stratumClass i i' z)
          = ∑ j : J i, (∑ k : J i',
              μ i * μ i' * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z := by
              apply Finset.sum_congr rfl
              intro j _
              exact (Finset.sum_smul).symm
        _ = (∑ j : J i, ∑ k : J i',
              μ i * μ i' * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z := (Finset.sum_smul).symm
        _ = (μ i * μ i' * r) • d.stratumClass i i' z := by
              congr 1
              calc (∑ j : J i, ∑ k : J i',
                    μ i * μ i' * (d.doubleRank i i' z j k : ℝ))
                  = μ i * μ i' * (∑ j : J i, ∑ k : J i',
                      (d.doubleRank i i' z j k : ℝ)) := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro j _
                      rw [Finset.mul_sum]
                _ = μ i * μ i' * r := by
                      rw [double_wt_total d hlaw i i' hne z]
    calc (∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
        ((d.wt i j + μ i) * (d.wt i' k + μ i') *
          (d.doubleRank i i' z j k : ℝ)) • d.stratumClass i i' z)
        = ∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
            ((d.wt i j * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z
              + (μ i' * d.wt i j * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z
              + (μ i * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z
              + (μ i * μ i' * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro i' _
          apply Finset.sum_congr rfl
          intro z _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          exact hPairTerm i i' z j k
      _ = (∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
              (d.wt i j * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z)
            + (∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
              (μ i' * d.wt i j * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z)
            + (∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
              (μ i * d.wt i' k * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z)
            + (∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
              (μ i * μ i' * (d.doubleRank i i' z j k : ℝ)) •
                d.stratumClass i i' z) := by
          simp only [Finset.sum_add_distrib]
      _ = Pair + Pair2 + Pair3 + Pair4 := by
          rw [hP1, hP2, hP3, hP4]
  -- Expand the shifted `GysA` and split off its diagonal.
  let offGys : C4 := ∑ i, ∑ i' ∈ Finset.univ.erase i,
    (s i * μ i') • d.cup (d.divisor i) (d.divisor i')
  have hGysA_expand : GysA =
      (∑ i, (s i * μ i) • X i) + offGys := by
    unfold GysA offGys
    have h1 : (∑ i, s i • d.cup l (d.divisor i)) =
        ∑ i, ∑ i', (s i * μ i') • d.cup (d.divisor i) (d.divisor i') := by
      apply Finset.sum_congr rfl
      intro i _
      rw [cup_twist_left d m (d.divisor i)]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i' _
      rw [smul_smul, hlaw.cup_comm (d.divisor i') (d.divisor i)]
    rw [h1]
    rw [sum_all_eq_diag_add_erase
      (fun i i' => (s i * μ i') • d.cup (d.divisor i) (d.divisor i'))]
  have hDiagA_half : (1 / 2 : ℝ) • DiagA = ∑ i, (s i * μ i) • X i := by
    unfold DiagA
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul]
    congr 1
    ring
  -- The off-diagonal pieces of the pair sum match the off-diagonal Gysin piece.
  have hPair2_off : Pair2 = offGys := by
    unfold Pair2 offGys
    rw [stratum_sum_smul_eq d hlaw (fun i i' => μ i' * s i)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro i' _
    rw [mul_comm (μ i') (s i)]
  have hPair3_off : Pair3 = offGys := by
    unfold Pair3 offGys
    rw [stratum_sum_smul_eq d hlaw (fun i i' => μ i * s i')]
    rw [sum_offdiag_swap (fun i i' => (μ i * s i') •
      d.cup (d.divisor i) (d.divisor i'))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro i' _
    rw [hlaw.cup_comm (d.divisor i') (d.divisor i), mul_comm (μ i') (s i)]
  have hHalfOff : (1 / 2 : ℝ) • offGys + (1 / 2 : ℝ) • offGys = offGys := by
    rw [← add_smul]
    have hcoe : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hcoe, one_smul]
  -- Combine `DiagB` and `Pair4` into `r • l²`.
  have hDiagB_eq : DiagB = r • (∑ i, (μ i * μ i) • X i) := by
    unfold DiagB
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, pow_two]
    congr 1
    ring
  have hPair4_eq : Pair4 = r • (∑ i, ∑ i' ∈ Finset.univ.erase i,
      (μ i * μ i') • d.cup (d.divisor i) (d.divisor i')) := by
    unfold Pair4
    rw [stratum_sum_smul_eq d hlaw (fun i i' => μ i * μ i' * r)]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i' _
    rw [smul_smul]
    congr 1
    ring
  have hCupSplit : d.cup l l =
      (∑ i, (μ i * μ i) • X i) +
        ∑ i, ∑ i' ∈ Finset.univ.erase i,
          (μ i * μ i') • d.cup (d.divisor i) (d.divisor i') := by
    rw [cup_twist_twist d m]
    exact sum_all_eq_diag_add_erase
      (fun i i' => (μ i * μ i') • d.cup (d.divisor i) (d.divisor i'))
  have hDBP4 : (1 / 2 : ℝ) • DiagB + (1 / 2 : ℝ) • Pair4 =
      (r / 2) • d.cup l l := by
    rw [hDiagB_eq, hPair4_eq, ← smul_add, ← smul_add, ← hCupSplit, smul_smul]
    congr 1
    ring
  have h_r : r • d.cup l l =
      (r / 2) • d.cup l l + (r / 2) • d.cup l l := by
    rw [← add_smul]
    congr 1
    ring
  -- Unfold the shifted class.
  have hUnfold :
      (shiftData d m).parB =
        (d.ch2 + d.cup d.c1 l + (r / 2) • d.cup l l)
          - (∑ i, ∑ j : J i, (d.wt i j + μ i) •
              d.gysin i (d.c1G i j + (d.rank i j : ℝ) • d.pullback i l))
          + (1 / 2 : ℝ) • (∑ i, ∑ j : J i,
              (((d.wt i j + μ i) ^ 2 * (d.rank i j : ℝ)) • X i))
          + (1 / 2 : ℝ) • (∑ i, ∑ i', ∑ z : S i i', ∑ j : J i, ∑ k : J i',
              ((d.wt i j + μ i) * (d.wt i' k + μ i') *
                (d.doubleRank i i' z j k : ℝ)) • d.stratumClass i i' z) := by
    unfold Datum.parB shiftData Datum.pairTerm
    rfl
  -- Reassemble and cancel.
  have hShuffle :
      (d.ch2 + d.cup d.c1 l + (r / 2) • d.cup l l)
        - (Gys + GysA + d.cup d.c1 l + r • d.cup l l)
        + (1 / 2 : ℝ) • (Diag + DiagA + DiagB)
        + (1 / 2 : ℝ) • (Pair + Pair2 + Pair3 + Pair4)
      = (d.ch2 - Gys + (1 / 2 : ℝ) • Diag + (1 / 2 : ℝ) • Pair)
        + ((1 / 2 : ℝ) • DiagA - GysA + (1 / 2 : ℝ) • Pair2 +
            (1 / 2 : ℝ) • Pair3)
        + (d.cup d.c1 l - d.cup d.c1 l)
        + ((r / 2) • d.cup l l - r • d.cup l l +
            ((1 / 2 : ℝ) • DiagB + (1 / 2 : ℝ) • Pair4)) := by
    simp only [smul_add]
    abel
  have hZ1 : (1 / 2 : ℝ) • DiagA - GysA + (1 / 2 : ℝ) • Pair2 +
      (1 / 2 : ℝ) • Pair3 = 0 := by
    rw [hDiagA_half, hGysA_expand, hPair2_off, hPair3_off, add_assoc, hHalfOff]
    abel
  have hZ3 : d.cup d.c1 l - d.cup d.c1 l = 0 := sub_self _
  have hZ4 : (r / 2) • d.cup l l - r • d.cup l l +
      ((1 / 2 : ℝ) • DiagB + (1 / 2 : ℝ) • Pair4) = 0 := by
    rw [hDBP4, h_r]
    abel
  rw [hUnfold, hGys', hDiag', hPair', hShuffle, hZ1, hZ3, hZ4]
  simp only [add_zero]
  simp [Datum.parB, Datum.pairTerm, Gys, Diag, Pair, X]


/-! ### Refinement invariance: splitting jumps of equal weight -/

section Refinement

variable {J' : I → Type*} [∀ i, Fintype (J' i)] [∀ i, DecidableEq (J i)]

/-- `d'` refines `d` along the map `π : J' i → J i` when every coarse jump is
the merged sum of the fine jumps above it, at the same real weight.

In particular, splitting a jump into several jumps of the same weight leaves
the coarse ranks, graded first Chern classes and double-graded ranks as the
corresponding sums. -/
structure IsRefinement (d : Datum I C2 C4 D2 J S) (d' : Datum I C2 C4 D2 J' S)
    (π : ∀ i, J' i → J i) : Prop where
  wt : ∀ i j', d'.wt i j' = d.wt i (π i j')
  rank : ∀ i k,
    d.rank i k =
      ∑ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k), d'.rank i j'
  c1G : ∀ i k,
    d.c1G i k =
      ∑ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k), d'.c1G i j'
  doubleRank : ∀ i i' z k k',
    d.doubleRank i i' z k k' =
      ∑ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k),
        ∑ k'' ∈ Finset.univ.filter (fun k'' : J' i' => π i' k'' = k'),
          d'.doubleRank i i' z j' k''
  c1 : d'.c1 = d.c1
  ch2 : d'.ch2 = d.ch2
  rkE : d'.rkE = d.rkE
  divisor : d'.divisor = d.divisor
  cup : d'.cup = d.cup
  gysin : d'.gysin = d.gysin
  pullback : d'.pullback = d.pullback
  stratumClass : d'.stratumClass = d.stratumClass

lemma parC_of_refines (d : Datum I C2 C4 D2 J S) (d' : Datum I C2 C4 D2 J' S)
    (π : ∀ i, J' i → J i) (h : IsRefinement d d' π) :
    d'.parC = d.parC := by
  classical
  unfold Datum.parC
  rw [h.c1, h.divisor]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := π i)
    (f := fun j' : J' i =>
      (d'.wt i j' * (d'.rank i j' : ℝ)) • d.divisor i)]
  apply Finset.sum_congr rfl
  intro k _
  refine (?_ : _ = _).symm
  rw [h.rank i k, Nat.cast_sum, Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j' hj'
  rw [h.wt i j', (Finset.mem_filter.mp hj').2]

lemma parB_of_refines (d : Datum I C2 C4 D2 J S) (d' : Datum I C2 C4 D2 J' S)
    (π : ∀ i, J' i → J i) (h : IsRefinement d d' π) :
    d'.parB = d.parB := by
  classical
  -- Gysin sum.
  have hGys_ref : (∑ i, ∑ j' : J' i, d'.wt i j' • d.gysin i (d'.c1G i j')) =
      (∑ i, ∑ k : J i, d.wt i k • d.gysin i (d.c1G i k)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := π i)
      (f := fun j' : J' i => d'.wt i j' • d.gysin i (d'.c1G i j'))]
    apply Finset.sum_congr rfl
    intro k _
    have hwt : ∀ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k),
        d'.wt i j' = d.wt i k := by
      intro j' hj'
      rw [h.wt i j', (Finset.mem_filter.mp hj').2]
    calc (∑ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k),
            d'.wt i j' • d.gysin i (d'.c1G i j'))
        = ∑ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k),
            d.wt i k • d.gysin i (d'.c1G i j') := by
            apply Finset.sum_congr rfl
            intro j' hj'
            rw [hwt j' hj']
      _ = d.wt i k • ∑ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k),
            d.gysin i (d'.c1G i j') := (Finset.smul_sum).symm
      _ = d.wt i k • d.gysin i
            (∑ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k),
              d'.c1G i j') := by
            rw [map_sum]
      _ = d.wt i k • d.gysin i (d.c1G i k) := by
            rw [← h.c1G i k]
  -- Diagonal `d_i²` sum.
  have hDiag_ref :
      (∑ i, ∑ j' : J' i,
        ((d'.wt i j') ^ 2 * (d'.rank i j' : ℝ)) •
          d.cup (d.divisor i) (d.divisor i)) =
      (∑ i, ∑ k : J i,
        ((d.wt i k) ^ 2 * (d.rank i k : ℝ)) •
          d.cup (d.divisor i) (d.divisor i)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := π i)
      (f := fun j' : J' i =>
        ((d'.wt i j') ^ 2 * (d'.rank i j' : ℝ)) •
          d.cup (d.divisor i) (d.divisor i))]
    apply Finset.sum_congr rfl
    intro k _
    refine (?_ : _ = _).symm
    rw [h.rank i k, Nat.cast_sum, Finset.mul_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j' hj'
    rw [h.wt i j', (Finset.mem_filter.mp hj').2]
  -- Pair-stratum sum.
  have hPair_ref :
      (∑ i, ∑ i', ∑ z : S i i', ∑ j' : J' i, ∑ k'' : J' i',
        (d'.wt i j' * d'.wt i' k'' *
          (d'.doubleRank i i' z j' k'' : ℝ)) • d.stratumClass i i' z) =
      (∑ i, ∑ i', ∑ z : S i i', ∑ k : J i, ∑ k' : J i',
        (d.wt i k * d.wt i' k' *
          (d.doubleRank i i' z k k' : ℝ)) • d.stratumClass i i' z) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro i' _
    apply Finset.sum_congr rfl
    intro z _
    have hterm : ∀ k : J i, ∀ k' : J i',
        (d.wt i k * d.wt i' k' * (d.doubleRank i i' z k k' : ℝ)) •
            d.stratumClass i i' z =
          ∑ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k),
            ∑ k'' ∈ Finset.univ.filter (fun k'' : J' i' => π i' k'' = k'),
              (d'.wt i j' * d'.wt i' k'' *
                (d'.doubleRank i i' z j' k'' : ℝ)) • d.stratumClass i i' z := by
      intro k k'
      rw [h.doubleRank i i' z k k']
      simp_rw [Nat.cast_sum]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j' hj'
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro k'' hk''
      rw [h.wt i j', h.wt i' k'',
        (Finset.mem_filter.mp hj').2, (Finset.mem_filter.mp hk'').2]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := π i)
      (f := fun j' : J' i => ∑ k'' : J' i',
        (d'.wt i j' * d'.wt i' k'' *
          (d'.doubleRank i i' z j' k'' : ℝ)) • d.stratumClass i i' z)]
    apply Finset.sum_congr rfl
    intro k _
    calc (∑ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k),
            ∑ k'' : J' i',
              (d'.wt i j' * d'.wt i' k'' *
                (d'.doubleRank i i' z j' k'' : ℝ)) • d.stratumClass i i' z)
        = ∑ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k),
            ∑ k' : J i',
              ∑ k'' ∈ Finset.univ.filter (fun k'' : J' i' => π i' k'' = k'),
                (d'.wt i j' * d'.wt i' k'' *
                  (d'.doubleRank i i' z j' k'' : ℝ)) • d.stratumClass i i' z := by
            apply Finset.sum_congr rfl
            intro j' _
            rw [← Finset.sum_fiberwise (s := Finset.univ) (g := π i')
              (f := fun k'' : J' i' =>
                (d'.wt i j' * d'.wt i' k'' *
                  (d'.doubleRank i i' z j' k'' : ℝ)) • d.stratumClass i i' z)]
      _ = ∑ k' : J i',
            ∑ j' ∈ Finset.univ.filter (fun j' : J' i => π i j' = k),
              ∑ k'' ∈ Finset.univ.filter (fun k'' : J' i' => π i' k'' = k'),
                (d'.wt i j' * d'.wt i' k'' *
                  (d'.doubleRank i i' z j' k'' : ℝ)) • d.stratumClass i i' z := by
            rw [Finset.sum_comm]
      _ = ∑ k' : J i',
            (d.wt i k * d.wt i' k' *
              (d.doubleRank i i' z k k' : ℝ)) • d.stratumClass i i' z := by
            apply Finset.sum_congr rfl
            intro k' _
            exact (hterm k k').symm
  unfold Datum.parB Datum.pairTerm
  rw [h.ch2, h.divisor, h.cup, h.gysin, h.stratumClass]
  rw [hGys_ref, hDiag_ref, hPair_ref]

end Refinement


/-! ### Ordered pairs versus unordered pairs

The formula in `docs/Targets.md` sums over ordered pairs `i ≠ j` with the
factor `1/2`.  If a linear order on `I` is fixed and the pair coefficient is
symmetric under swapping the two indices, the ordered sum with `1/2` equals
the unordered sum over `i < j` without the factor `1/2`.  (For the genuine
double-graded ranks this symmetry is the canonical symmetry of the
double-graded piece `G^{ij}_{a,b,Z} ≅ G^{ji}_{b,a,Z}`.)
-/

private lemma sum_filter_lt_eq_prod {ι : Type*} [Fintype ι]
    {M : Type*} [AddCommMonoid M] (g : ι → ι → M) (P : ι → ι → Prop) [DecidableRel P] :
    (∑ i, ∑ i' ∈ Finset.univ.filter (fun i' => P i i'), g i i')
      = ∑ p ∈ Finset.univ.filter (fun p : ι × ι => P p.1 p.2), g p.1 p.2 := by
  symm
  rw [show Finset.univ.filter (fun p : ι × ι => P p.1 p.2) =
      (Finset.univ ×ˢ Finset.univ).filter (fun p : ι × ι => P p.1 p.2) by
        ext p; simp]
  rw [Finset.sum_filter]
  rw [Finset.sum_product' (Finset.univ : Finset ι) (Finset.univ : Finset ι)
    (fun x y => if P x y then g x y else 0)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]

/-- For a symmetric pair coefficient on a finite linearly ordered set, the
ordered off-diagonal sum with factor `1/2` equals the unordered sum over
`i < j` without the factor. -/
theorem half_ordered_eq_unordered {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {M : Type*} [AddCommGroup M] [Module ℝ M] (f : ι → ι → M)
    (hcomm : ∀ i i', f i' i = f i i') :
    (1 / 2 : ℝ) • (∑ i, ∑ i' ∈ Finset.univ.erase i, f i i')
      = ∑ i, ∑ i' ∈ Finset.univ.filter (fun i' => i < i'), f i i' := by
  classical
  let L : M := ∑ i, ∑ i' ∈ Finset.univ.filter (fun i' => i' < i), f i i'
  let U : M := ∑ i, ∑ i' ∈ Finset.univ.filter (fun i' => i < i'), f i i'
  have hsplit : (∑ i, ∑ i' ∈ Finset.univ.erase i, f i i') = L + U := by
    unfold L U
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hset : Finset.univ.erase i =
        Finset.univ.filter (fun i' => i' < i) ∪
          Finset.univ.filter (fun i' => i < i') := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ⟨fun hx => lt_or_gt_of_ne hx,
        fun h => h.elim (fun h1 => h1.ne) (fun h2 => h2.ne.symm)⟩
    have hdisj : Disjoint (Finset.univ.filter (fun i' => i' < i))
        (Finset.univ.filter (fun i' => i < i')) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact lt_asymm hx hy
    rw [hset, Finset.sum_union hdisj]
  have hLU : L = U := by
    unfold L U
    rw [sum_filter_lt_eq_prod f (fun i i' => i' < i)]
    rw [sum_filter_lt_eq_prod f (fun i i' => i < i')]
    let T1 : Finset (ι × ι) := Finset.univ.filter (fun p : ι × ι => p.2 < p.1)
    let T2 : Finset (ι × ι) := Finset.univ.filter (fun p : ι × ι => p.1 < p.2)
    have hswap : (∑ p ∈ T1, f p.1 p.2) = ∑ p ∈ T2, f p.2 p.1 := by
      refine Finset.sum_equiv (Equiv.prodComm ι ι) ?_ ?_
      · intro p
        simp [T1, T2, Equiv.prodComm]
      · intro p _
        rfl
    rw [hswap]
    apply Finset.sum_congr rfl
    intro p _
    exact hcomm p.1 p.2
  have hO : (∑ i, ∑ i' ∈ Finset.univ.erase i, f i i') = U + U := by
    rw [hsplit, hLU]
  rw [hO, ← two_smul ℝ U, smul_smul]
  have hcoe : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [hcoe, one_smul]

/-! ### Bridge to the existing `Flag` / `DoubleGrade` rank API -/

section DoubleGradeBridge

/-- On a finite-dimensional complex vector space with a finite flag, the rank
telescoping identity of `Mochizuki.Parabolic.DoubleGrade` supplies the
`Laws.rank_sum` hypothesis (with ranks `F.gradedRank`). -/
theorem rank_sum_of_flag {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (F : Flag V) :
    (∑ t ∈ F.levels, F.gradedRank t) = Module.finrank ℂ V := by
  simpa [Flag.gradedRank] using F.sum_gradedRank_levels

end DoubleGradeBridge

/-! ### Evaluation and pairing corollaries -/

theorem parDegP_shift (d : Datum I C2 C4 D2 J S) (hlaw : Laws d) (m : I → ℤ)
    (p : C2) : (shiftData d m).parDegP p = d.parDegP p := by
  unfold Datum.parDegP
  rw [parC_shift d hlaw m]
  rfl

theorem evalB_shift (d : Datum I C2 C4 D2 J S) (hlaw : Laws d) (m : I → ℤ) :
    (shiftData d m).evalB = d.evalB := by
  unfold Datum.evalB
  rw [parB_shift d hlaw m]
  rfl

theorem evalB_eq_ch2_of_wt_zero (d : Datum I C2 C4 D2 J S)
    (h0 : ∀ i j, d.wt i j = 0) : d.evalB = d.eval4 d.ch2 := by
  unfold Datum.evalB
  rw [parB_eq_ch2_of_wt_zero d h0]

theorem parDegP_directSum (d₁ d₂ : Datum I C2 C4 D2 J S) (hb : SameBase d₁ d₂)
    (p : C2) : (directSum d₁ d₂).parDegP p = d₁.parDegP p + d₂.parDegP p := by
  unfold Datum.parDegP
  rw [parC_directSum d₁ d₂ hb]
  change d₁.eval4 (d₁.cup (d₁.parC + d₂.parC) p) =
    d₁.eval4 (d₁.cup d₁.parC p) + d₂.eval4 (d₂.cup d₂.parC p)
  rw [hb.eval4, hb.cup]
  rw [map_add, LinearMap.add_apply, map_add]

theorem evalB_directSum (d₁ d₂ : Datum I C2 C4 D2 J S) (hb : SameBase d₁ d₂) :
    (directSum d₁ d₂).evalB = d₁.evalB + d₂.evalB := by
  unfold Datum.evalB
  rw [parB_directSum d₁ d₂ hb]
  change d₁.eval4 (d₁.parB + d₂.parB) = d₁.eval4 d₁.parB + d₂.eval4 d₂.parB
  rw [hb.eval4, map_add]

/-! ### Nonvacuity witness: an explicit numerical two-component model -/

namespace Witness

/-- Pair-stratum index type for the two-component numerical witness:
one stratum for each ordered distinct pair, none on the diagonal. -/
abbrev pairS (i i' : Bool) : Type := Fin (if i = i' then 0 else 1)

instance instFintypeS (i j : Bool) : Fintype (pairS i j) := by
  unfold pairS
  infer_instance

instance instIsEmptyS (i : Bool) : IsEmpty (pairS i i) := by
  have h : pairS i i = Fin 0 := by simp [pairS]
  rw [h]
  infer_instance

/-- A two-component numerical model with `C₂ = C₄ = D₂(i) = ℝ`, unit divisor
classes, unit cup product, identity Gysin maps and nonzero parabolic weights. -/
noncomputable def model :
    Datum Bool ℝ ℝ (fun _ => ℝ) (fun _ => Unit) pairS where
  wt := fun i _ => if i then (1 / 3 : ℝ) else (1 / 2 : ℝ)
  rank := fun _ _ => 1
  doubleRank := fun _ _ _ _ _ => 1
  rkE := 1
  c1 := 3
  ch2 := 9 / 2
  divisor := fun _ => 1
  cup := LinearMap.mul ℝ ℝ
  gysin := fun _ => LinearMap.id
  pullback := fun _ => LinearMap.id
  c1G := fun _ _ => 3
  stratumClass := fun _ _ _ => 1
  eval4 := LinearMap.id
  evalD := fun _ => LinearMap.id

/-- The numerical model satisfies all geometric laws. -/
theorem model_laws : Laws model where
  rank_sum := by intro i; simp [model]
  margLeft := by intro i i' h z j; simp [model]
  margRight := by intro i i' h z k; simp [model]
  c1G_sum := by intro i; simp [model]
  cup_divisor_eq := by
    intro i i' h
    cases i <;> cases i' <;> simp_all [model, pairS]
  proj := by intro i x; simp [model]
  cup_comm := by intro x y; simpa [model] using mul_comm x y
  eval_gysin := by intro i y; simp [model]

/-- Exact value of `C` in the witness: `3 - (1/2 + 1/3) = 13/6`. -/
example : model.parC = 13 / 6 := by
  simp [model, Datum.parC]
  norm_num

/-- Exact value of `B` in the witness: `169/72`. -/
example : model.parB = 169 / 72 := by
  simp [model, Datum.parB, Datum.pairTerm, pairS]
  norm_num

/-- The witness realizes the rank-one identity `B = ½ C²` with nonzero
weights and a nonzero mixed term. -/
example : model.parB = (1 / 2 : ℝ) * model.parC ^ 2 := by
  rw [show model.parB = 169 / 72 from by
    simp [model, Datum.parB, Datum.pairTerm, pairS]; norm_num]
  rw [show model.parC = 13 / 6 from by
    simp [model, Datum.parC]; norm_num]
  norm_num

/-- The witness also makes the rank-one regression theorem nonvacuous. -/
example : model.parB = (1 / 2 : ℝ) • model.cup model.parC model.parC := by
  have h := parB_eq_half_cup_parC_parC_rankOne model model_laws
    (fun _ => ()) (fun _ _ => rfl) (fun _ => rfl)
    (by simp [model]; norm_num) (fun _ => by simp [model])
  exact h

/-- Pair-stratum index with two components over each ordered distinct pair,
modelling a disconnected intersection. -/
abbrev pairS2 (i i' : Bool) : Type := Fin (if i = i' then 0 else 2)

instance instFintypeS2 (i j : Bool) : Fintype (pairS2 i j) := by
  unfold pairS2
  infer_instance

instance instIsEmptyS2 (i : Bool) : IsEmpty (pairS2 i i) := by
  have h : pairS2 i i = Fin 0 := by simp [pairS2]
  rw [h]
  infer_instance

/-- The disconnected two-stratum witness: each ordered intersection consists of
two components with distinct nonzero classes `1/3` and `2/3` summing to `d_i d_j = 1`. -/
noncomputable def model2 :
    Datum Bool ℝ ℝ (fun _ => ℝ) (fun _ => Unit) pairS2 where
  wt := fun i _ => if i then (1 / 3 : ℝ) else (1 / 2 : ℝ)
  rank := fun _ _ => 1
  doubleRank := fun _ _ _ _ _ => 1
  rkE := 1
  c1 := 3
  ch2 := 9 / 2
  divisor := fun _ => 1
  cup := LinearMap.mul ℝ ℝ
  gysin := fun _ => LinearMap.id
  pullback := fun _ => LinearMap.id
  c1G := fun _ _ => 3
  stratumClass := fun _ _ z => if (z : ℕ) = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ)
  eval4 := LinearMap.id
  evalD := fun _ => LinearMap.id

theorem model2_laws : Laws model2 where
  rank_sum := by intro i; simp [model2]
  margLeft := by intro i i' h z j; simp [model2]
  margRight := by intro i i' h z k; simp [model2]
  c1G_sum := by intro i; simp [model2]
  cup_divisor_eq := by
    intro i i' h
    cases i <;> cases i' <;> simp_all [model2, pairS2, Fin.sum_univ_two] <;> norm_num
  proj := by intro i x; simp [model2]
  cup_comm := by intro x y; simpa [model2] using mul_comm x y
  eval_gysin := by intro i y; simp [model2]

/-- The disconnected two-component intersection produces the same value
`B = 169/72` in the witness. -/
example : model2.parB = 169 / 72 := by
  simp [model2, Datum.parB, Datum.pairTerm, pairS2, Fin.sum_univ_two]
  norm_num

end Witness

end Mochizuki.Parabolic.ChernLaws
