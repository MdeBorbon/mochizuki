module

public import Mochizuki.Parabolic.ProjectiveLineBundle
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Global sections of `O(m)` on the two-chart projective line

This module extends `ProjectiveLineBundle` from monomial examples to the full
classification of its compatible pairs of entire functions.  For `m : ℕ`, the
first chart is a polynomial `p` of degree at most `m`, and the second chart is
`p.reflect m`.  Thus global sections are linearly equivalent to polynomials of
degree at most `m`, and have complex dimension `m + 1`.  For negative `m`, the
only global section is zero.

The proof uses the actual overlap law at every nonzero point and Liouville's
polynomial-growth theorem.  No compact Riemann-surface or sheaf-cohomology
interface is assumed.  This is the concrete compact-model input requested by
Plan B, with source correspondence `H⁰(P¹,O(m)) = ℂ[z]_{≤m}` for `m ≥ 0`.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology Bornology Asymptotics
open Polynomial

noncomputable section

/-- Polynomials of natural degree at most `m`, as a complex submodule. -/
def projLinePolynomialSpace (m : ℕ) : Submodule ℂ ℂ[X] where
  carrier := {p | p.natDegree ≤ m}
  add_mem' := by
    intro p q hp hq
    exact (Polynomial.natDegree_add_le p q).trans (max_le hp hq)
  zero_mem' := by simp
  smul_mem' := by
    intro c p hp
    exact (Polynomial.natDegree_smul_le c p).trans hp

@[simp] theorem mem_projLinePolynomialSpace {m : ℕ} {p : ℂ[X]} :
    p ∈ projLinePolynomialSpace m ↔ p.natDegree ≤ m := Iff.rfl

/-- The reflected polynomial gives the second-chart representative of a
section of `O(m)`.  This is the genuine overlap identity on `w ≠ 0`. -/
theorem projLine_eval_reflect_overlap {m : ℕ} (p : ℂ[X])
    (hp : p.natDegree ≤ m) {w : ℂ} (hw : w ≠ 0) :
    (p.reflect m).eval w = w ^ (m : ℤ) * p.eval w⁻¹ := by
  rw [zpow_natCast]
  refine Polynomial.induction_with_natDegree_le
    (fun q : ℂ[X] => (q.reflect m).eval w = w ^ m * q.eval w⁻¹)
    m ?_ ?_ ?_ p hp
  · simp
  · intro n r _hr hn
    rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hn]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    calc
      r * w ^ (m - n) = r * (w ^ (m - n) * (w ^ n * (w ^ n)⁻¹)) := by
        rw [mul_inv_cancel₀ (pow_ne_zero n hw), mul_one]
      _ = (w ^ (m - n) * w ^ n) * (r * (w ^ n)⁻¹) := by ring
      _ = w ^ m * (r * (w⁻¹) ^ n) := by
        rw [← pow_add, Nat.sub_add_cancel hn, inv_pow]
  · intro f g _hfg _hg ihf ihg
    rw [Polynomial.reflect_add, Polynomial.eval_add, Polynomial.eval_add,
      mul_add, ihf, ihg]

/-- The global section associated to a polynomial of degree at most `m`. -/
noncomputable def projLinePolynomialToSection (m : ℕ)
    (p : projLinePolynomialSpace m) : projLineSections (m : ℤ) :=
  ⟨(p.1.eval, (p.1.reflect m).eval),
    p.1.differentiable, (p.1.reflect m).differentiable,
    fun _w hw => projLine_eval_reflect_overlap p.1 p.2 hw⟩

@[simp] theorem projLinePolynomialToSection_first (m : ℕ)
    (p : projLinePolynomialSpace m) (z : ℂ) :
    (projLinePolynomialToSection m p).1.1 z = p.1.eval z := rfl

@[simp] theorem projLinePolynomialToSection_second (m : ℕ)
    (p : projLinePolynomialSpace m) (w : ℂ) :
    (projLinePolynomialToSection m p).1.2 w = (p.1.reflect m).eval w := rfl

/-- The polynomial model of `H⁰(P¹,O(m))`, mapped linearly to compatible
entire sections. -/
noncomputable def projLinePolynomialSectionMap (m : ℕ) :
    projLinePolynomialSpace m →ₗ[ℂ] projLineSections (m : ℤ) where
  toFun := projLinePolynomialToSection m
  map_add' := by
    intro p q
    apply Subtype.ext
    apply Prod.ext
    · funext z
      exact Polynomial.eval_add
    · funext w
      change ((p.1 + q.1).reflect m).eval w =
        (p.1.reflect m).eval w + (q.1.reflect m).eval w
      rw [Polynomial.reflect_add, Polynomial.eval_add]
  map_smul' := by
    intro c p
    apply Subtype.ext
    apply Prod.ext
    · funext z
      change (c • p.1).eval z = c * p.1.eval z
      simp [Polynomial.smul_eq_C_mul]
    · funext w
      change ((c • p.1).reflect m).eval w = c * (p.1.reflect m).eval w
      rw [Polynomial.smul_eq_C_mul, Polynomial.reflect_C_mul]
      simp

theorem projLinePolynomialSectionMap_injective (m : ℕ) :
    Function.Injective (projLinePolynomialSectionMap m) := by
  intro p q hpq
  apply Subtype.ext
  apply Polynomial.funext
  intro z
  have h := congrArg (fun s : projLineSections (m : ℤ) => s.1.1 z) hpq
  exact h

/-- Compatibility gives the polynomial-growth bound needed by Liouville's
theorem.  This proof uses both entire functions and the overlap at `z⁻¹`. -/
theorem projLineSections_first_isBigO (m : ℕ) (s : projLineSections (m : ℤ)) :
    s.1.1 =O[cobounded ℂ] (fun z : ℂ => z ^ m) := by
  have hs : Differentiable ℂ s.1.1 ∧ Differentiable ℂ s.1.2 ∧
      projLineOverlapRelation (m : ℤ) s.1.1 s.1.2 := s.2
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded
  have hbounded : (fun z : ℂ => s.1.2 z⁻¹) =O[cobounded ℂ]
      (fun _z : ℂ => (1 : ℂ)) := by
    have hc : s.1.2 =O[𝓝 (0 : ℂ)] (fun _z : ℂ => (1 : ℂ)) :=
      hs.2.1.continuous.continuousAt.isBigO
    have h := hc.comp_tendsto hinv
    simpa [Function.comp_def] using h
  have hmul := (isBigO_refl (fun z : ℂ => z ^ m) (cobounded ℂ)).mul hbounded
  apply hmul.congr'
  · filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    have h := hs.2.2 z⁻¹ (inv_ne_zero hz)
    rw [inv_inv, zpow_natCast] at h
    change z ^ m * s.1.2 z⁻¹ = s.1.1 z
    rw [h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]
  · exact Filter.Eventually.of_forall (fun z => by simp)

/-- Every compatible pair of entire sections in nonnegative degree comes from
one degree-bounded polynomial and its reflection. -/
theorem projLinePolynomialSectionMap_surjective (m : ℕ) :
    Function.Surjective (projLinePolynomialSectionMap m) := by
  intro s
  have hs : Differentiable ℂ s.1.1 ∧ Differentiable ℂ s.1.2 ∧
      projLineOverlapRelation (m : ℤ) s.1.1 s.1.2 := s.2
  obtain ⟨p, hp, hs0⟩ :=
    hs.1.isBigO_pow_iff_exists_eq_polynomial_eval.mp
      (projLineSections_first_isBigO m s)
  let P : projLinePolynomialSpace m := ⟨p, hp⟩
  refine ⟨P, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hs0.symm
  · apply Continuous.ext_on (dense_compl_singleton (0 : ℂ))
      (p.reflect m).differentiable.continuous hs.2.1.continuous
    intro w hw
    have hw0 : w ≠ 0 := by simpa using hw
    change (p.reflect m).eval w = s.1.2 w
    calc
      (p.reflect m).eval w = w ^ (m : ℤ) * p.eval w⁻¹ :=
        projLine_eval_reflect_overlap p hp hw0
      _ = w ^ (m : ℤ) * s.1.1 w⁻¹ := by rw [congrFun hs0 w⁻¹]
      _ = s.1.2 w := (hs.2.2 w hw0).symm

/-- The concrete linear classification `H⁰(P¹,O(m)) ≃ ℂ[z]_{≤m}` for `m ≥ 0`.
Both maps are proved linear; no dimension hypothesis or global-section postulate is
introduced. -/
noncomputable def projLinePolynomialSpaceEquivSections (m : ℕ) :
    projLinePolynomialSpace m ≃ₗ[ℂ] projLineSections (m : ℤ) :=
  LinearEquiv.ofBijective (projLinePolynomialSectionMap m)
    ⟨projLinePolynomialSectionMap_injective m,
      projLinePolynomialSectionMap_surjective m⟩

/-- A negative integral power tends to zero at infinity in `ℂ`. -/
theorem tendsto_zpow_cobounded_zero_of_neg {m : ℤ} (hm : m < 0) :
    Tendsto (fun z : ℂ => z ^ m) (cobounded ℂ) (𝓝 0) := by
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hm.le
  have hn : n ≠ 0 := by
    intro hn
    subst n
    simp at hm
  have hpow : Tendsto (fun z : ℂ => z ^ n) (𝓝 0) (𝓝 0) := by
    have h := continuousAt_pow (0 : ℂ) n
    simpa [hn] using h.tendsto
  have h := hpow.comp (Filter.tendsto_inv₀_cobounded (α := ℂ))
  simpa [Function.comp_def, zpow_neg, zpow_natCast, inv_pow] using h

/-- There are no nonzero global sections of `O(m)` for `m < 0`. -/
theorem projLineSections_eq_zero_of_neg {m : ℤ} (hm : m < 0)
    (s : projLineSections m) : s = 0 := by
  have hs : Differentiable ℂ s.1.1 ∧ Differentiable ℂ s.1.2 ∧
      projLineOverlapRelation m s.1.1 s.1.2 := s.2
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded
  have hs1 : Tendsto (fun z : ℂ => s.1.2 z⁻¹) (cobounded ℂ)
      (𝓝 (s.1.2 0)) := hs.2.1.continuous.continuousAt.tendsto.comp hinv
  have hprod := (tendsto_zpow_cobounded_zero_of_neg hm).mul hs1
  have htend : Tendsto s.1.1 (cobounded ℂ) (𝓝 0) := by
    have hprod0 : Tendsto (fun z : ℂ => z ^ m * s.1.2 z⁻¹)
        (cobounded ℂ) (𝓝 0) := by simpa using hprod
    apply hprod0.congr'
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    have h := hs.2.2 z⁻¹ (inv_ne_zero hz)
    rw [inv_inv] at h
    change z ^ m * s.1.2 z⁻¹ = s.1.1 z
    rw [h, ← mul_assoc, ← mul_zpow, mul_inv_cancel₀ hz, one_zpow, one_mul]
  have hconst : s.1.1 = Function.const ℂ 0 :=
    hs.1.eq_const_of_tendsto_cocompact (by
      simpa only [← Metric.cobounded_eq_cocompact] using htend)
  apply Subtype.ext
  apply Prod.ext
  · simpa [Function.const] using hconst
  · apply Continuous.ext_on (dense_compl_singleton (0 : ℂ))
      hs.2.1.continuous continuous_const
    intro w hw
    have hw0 : w ≠ 0 := by simpa using hw
    change s.1.2 w = 0
    rw [hs.2.2 w hw0, congrFun hconst w⁻¹]
    simp

theorem projLineSections_subsingleton_of_neg {m : ℤ} (hm : m < 0) :
    Subsingleton (projLineSections m) where
  allEq s t := by
    rw [projLineSections_eq_zero_of_neg hm s,
      projLineSections_eq_zero_of_neg hm t]

@[simp] theorem projLineSections_finrank_of_neg {m : ℤ} (hm : m < 0) :
    Module.finrank ℂ (projLineSections m) = 0 := by
  let _ := projLineSections_subsingleton_of_neg hm
  exact Module.finrank_zero_of_subsingleton

example (s : projLineSections (-1)) : s = 0 :=
  projLineSections_eq_zero_of_neg (by norm_num) s

/-- Reconstruct a degree-bounded polynomial from its coefficients in degrees
`0, ..., m`. -/
noncomputable def projLinePolynomialOfCoeff (m : ℕ) (a : Fin (m + 1) → ℂ) :
    projLinePolynomialSpace m where
  val := ∑ j : Fin (m + 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)
  property := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _hj
    exact (Polynomial.natDegree_C_mul_X_pow_le (a j) (j : ℕ)).trans
      (Nat.le_of_lt_succ j.isLt)

@[simp] theorem projLinePolynomialOfCoeff_coeff (m : ℕ)
    (a : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    (projLinePolynomialOfCoeff m a).1.coeff (i : ℕ) = a i := by
  classical
  simp only [projLinePolynomialOfCoeff, AddMonoidAlgebra.coeff_sum, sum_apply,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  change (∑ x : Fin (m + 1), if (i : ℕ) = (x : ℕ) then a x else 0) = a i
  refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_).trans ?_
  · intro b _hb hbi
    have hib : (i : ℕ) ≠ (b : ℕ) := by
      intro hval
      exact hbi (Fin.ext hval).symm
    simp [hib]
  · simp

/-- Coefficients in degrees `0, ..., m` as a linear map. -/
def projLinePolynomialCoeffMap (m : ℕ) :
    projLinePolynomialSpace m →ₗ[ℂ] (Fin (m + 1) → ℂ) where
  toFun p i := p.1.coeff (i : ℕ)
  map_add' := by
    intro p q
    funext i
    simp
  map_smul' := by
    intro c p
    funext i
    simp

theorem projLinePolynomialCoeffMap_injective (m : ℕ) :
    Function.Injective (projLinePolynomialCoeffMap m) := by
  intro p q hpq
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext n
  by_cases hn : n < m + 1
  · exact congrFun hpq ⟨n, hn⟩
  · have hmn : m < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p.2.trans_lt hmn),
      Polynomial.coeff_eq_zero_of_natDegree_lt (q.2.trans_lt hmn)]

theorem projLinePolynomialCoeffMap_surjective (m : ℕ) :
    Function.Surjective (projLinePolynomialCoeffMap m) := by
  intro a
  refine ⟨projLinePolynomialOfCoeff m a, ?_⟩
  funext i
  exact projLinePolynomialOfCoeff_coeff m a i

/-- Explicit coefficient coordinates on the polynomial model. -/
noncomputable def projLinePolynomialSpaceEquivCoeff (m : ℕ) :
    projLinePolynomialSpace m ≃ₗ[ℂ] (Fin (m + 1) → ℂ) :=
  LinearEquiv.ofBijective (projLinePolynomialCoeffMap m)
    ⟨projLinePolynomialCoeffMap_injective m,
      projLinePolynomialCoeffMap_surjective m⟩

@[simp] theorem projLinePolynomialSpace_finrank (m : ℕ) :
    Module.finrank ℂ (projLinePolynomialSpace m) = m + 1 := by
  calc
    Module.finrank ℂ (projLinePolynomialSpace m) =
        Module.finrank ℂ (Fin (m + 1) → ℂ) :=
      (projLinePolynomialSpaceEquivCoeff m).finrank_eq
    _ = m + 1 := Module.finrank_fin_fun ℂ

/-- Riemann–Roch on the projective line, in the concrete entire-section model:
`dim H⁰(P¹,O(m)) = m + 1` for `m ≥ 0`. -/
@[simp] theorem projLineSections_finrank_nat (m : ℕ) :
    Module.finrank ℂ (projLineSections (m : ℤ)) = m + 1 := by
  calc
    Module.finrank ℂ (projLineSections (m : ℤ)) =
        Module.finrank ℂ (projLinePolynomialSpace m) :=
      (projLinePolynomialSpaceEquivSections m).finrank_eq.symm
    _ = m + 1 := projLinePolynomialSpace_finrank m

/-- The monomial polynomial indexed by `j : Fin (m+1)`. -/
noncomputable def projLineMonomialPolynomial (m : ℕ) (j : Fin (m + 1)) :
    projLinePolynomialSpace m where
  val := Polynomial.C 1 * Polynomial.X ^ (j : ℕ)
  property := (Polynomial.natDegree_C_mul_X_pow_le 1 (j : ℕ)).trans
    (Nat.le_of_lt_succ j.isLt)

/-- The new classification map sends the monomial polynomial exactly to the
monomial section already defined in `ProjectiveLineBundle`. -/
theorem projLinePolynomialToSection_monomial (m : ℕ) (j : Fin (m + 1)) :
    projLinePolynomialToSection m (projLineMonomialPolynomial m j) =
      projLineMonomialSection m j := by
  apply Subtype.ext
  apply Prod.ext
  · funext z
    simp [projLineMonomialPolynomial, projLineMonomialSection]
  · funext w
    change ((Polynomial.C (1 : ℂ) * (Polynomial.X : ℂ[X]) ^ (j : ℕ)).reflect m).eval w =
      w ^ (m - j.val)
    rw [Polynomial.reflect_C_mul_X_pow,
      Polynomial.revAt_le (Nat.le_of_lt_succ j.isLt)]
    simp

@[simp] theorem projLinePolynomialCoeffMap_monomial (m : ℕ)
    (j i : Fin (m + 1)) :
    projLinePolynomialCoeffMap m (projLineMonomialPolynomial m j) i =
      if i = j then 1 else 0 := by
  classical
  change (Polynomial.C (1 : ℂ) * (Polynomial.X : ℂ[X]) ^ (j : ℕ)).coeff
    (i : ℕ) = if i = j then 1 else 0
  by_cases h : i = j
  · subst i
    simp
  · have hij : (i : ℕ) ≠ (j : ℕ) := by
      intro hij
      exact h (Fin.ext hij)
    simp [hij, h]

example : Module.finrank ℂ (projLineSections 1) = 2 := by
  simpa using projLineSections_finrank_nat 1

example (m : ℕ) (j : Fin (m + 1)) :
    projLinePolynomialSectionMap m (projLineMonomialPolynomial m j) =
      projLineMonomialSection m j :=
  projLinePolynomialToSection_monomial m j

end

end Mochizuki
