module

public import Mochizuki.Parabolic.Removable
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith

/-!
# Finite-coordinate monomial algebra for the removable-singularity argument

This file contains the coordinate-independent part of Plan D.  It proves the
product formulas, the mixed-domain differentiability of integral coordinate
monomials, their quantified real-power growth bounds, and the head/tail
identity used in an induction on `Fin k`.  It deliberately does not postulate
the analytic extension step: that step must separately supply the two factor
identities to which `factor_cons` or `factor_two` applies.

The full-disc conclusion uses the sup-norm ball on `Fin k → ℂ`.  Thus its
points are precisely tuples all of whose coordinates have norm less than `ρ`.
The growth predicate uses one common `C` and one common `δ` for each `ε > 0`.
-/

@[expose] public section

namespace Mochizuki

noncomputable section

open Filter Topology Metric Set
open scoped Topology BigOperators

/-- The integral coordinate monomial `∏ i, x i ^ n i`.  As usual for `zpow`,
its values on coordinate axes are irrelevant to the punctured-polydisc
statements below. -/
def coordinateMonomial {k : ℕ} (n : Fin k → ℤ) (x : Fin k → ℂ) : ℂ :=
  ∏ i, x i ^ n i

@[simp] theorem norm_coordinateMonomial {k : ℕ} (n : Fin k → ℤ) (x : Fin k → ℂ) :
    ‖coordinateMonomial n x‖ = ∏ i, ‖x i‖ ^ (n i : ℝ) := by
  simp [coordinateMonomial, Real.rpow_intCast]

/-- Split off coordinate zero.  This is the algebraic identity behind the
induction from `k` coordinates to `k + 1` coordinates. -/
@[simp] theorem coordinateMonomial_cons {k : ℕ} (n₀ : ℤ) (n : Fin k → ℤ)
    (x : Fin (k + 1) → ℂ) :
    coordinateMonomial (Fin.cons n₀ n) x =
      x 0 ^ n₀ * coordinateMonomial n (Fin.tail x) := by
  simp [coordinateMonomial, Fin.prod_univ_succ, Fin.tail]

@[simp] theorem coordinateMonomial_cons_apply {k : ℕ} (n₀ : ℤ) (n : Fin k → ℤ)
    (z : ℂ) (x : Fin k → ℂ) :
    coordinateMonomial (Fin.cons n₀ n) (Fin.cons z x) =
      z ^ n₀ * coordinateMonomial n x := by
  simp

@[simp] theorem coordinateMonomial_zero {k : ℕ} (x : Fin k → ℂ) :
    coordinateMonomial (fun _ => 0) x = 1 := by
  simp [coordinateMonomial]

/-- Addition of integral orders multiplies coordinate monomials away from the
coordinate axes. -/
theorem coordinateMonomial_add {k : ℕ} (m n : Fin k → ℤ) (x : Fin k → ℂ)
    (hx : ∀ i, x i ≠ 0) :
    coordinateMonomial (m + n) x = coordinateMonomial m x * coordinateMonomial n x := by
  classical
  unfold coordinateMonomial
  simp only [Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact zpow_add₀ (hx i) (m i) (n i)

/-- The two-coordinate monomial is `z ^ n * w ^ m`. -/
theorem coordinateMonomial_two (n m : ℤ) (z w : ℂ) :
    coordinateMonomial ![n, m] ![z, w] = z ^ n * w ^ m := by
  simp [coordinateMonomial, Fin.prod_univ_two]

/-- A complex integral coordinate monomial is jointly differentiable at a
point whenever every negative-power coordinate is nonzero there. -/
theorem differentiableAt_coordinateMonomial {k : ℕ} (n : Fin k → ℤ)
    {x : Fin k → ℂ} (hx : ∀ i, x i ≠ 0 ∨ 0 ≤ n i) :
    DifferentiableAt ℂ (coordinateMonomial n) x := by
  classical
  unfold coordinateMonomial
  have h := HasFDerivAt.finsetProd (u := Finset.univ)
    (g := fun i (x : Fin k → ℂ) => x i ^ n i)
    (g' := fun i => fderiv ℂ (fun x : Fin k → ℂ => x i ^ n i) x)
    (fun i hi => ((differentiableAt_apply i x).zpow (hx i)).hasFDerivAt)
  simpa using h.differentiableAt

/-- Joint differentiability of a coordinate monomial on a mixed domain. -/
theorem differentiableOn_coordinateMonomial {k : ℕ} (n : Fin k → ℤ)
    {s : Set (Fin k → ℂ)} (hs : ∀ x ∈ s, ∀ i, x i ≠ 0 ∨ 0 ≤ n i) :
    DifferentiableOn ℂ (coordinateMonomial n) s := by
  intro x hx
  exact (differentiableAt_coordinateMonomial n (hs x hx)).differentiableWithinAt

/-- The sup-norm ball of radius `ρ`, punctured in the coordinates satisfying
`p` and left full in all remaining coordinates. -/
def PuncturedPolyball {k : ℕ} (ρ : ℝ) (p : Fin k → Prop) : Set (Fin k → ℂ) :=
  ball 0 ρ ∩ {x | ∀ i, p i → x i ≠ 0}

@[simp] theorem mem_puncturedPolyball {k : ℕ} {ρ : ℝ} {p : Fin k → Prop}
    {x : Fin k → ℂ} :
    x ∈ PuncturedPolyball ρ p ↔ x ∈ ball 0 ρ ∧ ∀ i, p i → x i ≠ 0 :=
  Iff.rfl

/-- On a mixed polyball it suffices that every coordinate which is not
punctured carries a nonnegative exponent. -/
theorem differentiableOn_coordinateMonomial_puncturedPolyball {k : ℕ}
    (n : Fin k → ℤ) (ρ : ℝ) (p : Fin k → Prop)
    (hnp : ∀ i, p i ∨ 0 ≤ n i) :
    DifferentiableOn ℂ (coordinateMonomial n) (PuncturedPolyball ρ p) := by
  apply differentiableOn_coordinateMonomial
  intro x hx i
  rcases hnp i with hpi | hni
  · exact Or.inl (hx.2 i hpi)
  · exact Or.inr hni

/-- The `Fin k` growth condition at the origin, with one constant and one
common radius for each positive `ε`. -/
def FinGrowthBoundAtZero {k : ℕ} (f : (Fin k → ℂ) → ℂ) (q : Fin k → ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0,
    ∀ x : Fin k → ℂ, (∀ i, 0 < ‖x i‖) → (∀ i, ‖x i‖ < δ) →
      ‖f x‖ ≤ C * ∏ i, ‖x i‖ ^ (q i - ε)

/-- An integral coordinate monomial satisfies the growth condition for every
real exponent vector bounded above by its integral orders. -/
theorem finGrowthBoundAtZero_coordinateMonomial_of_le {k : ℕ}
    (n : Fin k → ℤ) (q : Fin k → ℝ) (hq : ∀ i, q i ≤ (n i : ℝ)) :
    FinGrowthBoundAtZero (coordinateMonomial n) q := by
  intro ε hε
  refine ⟨1, zero_le_one, 1, zero_lt_one, ?_⟩
  intro x hpos hδ
  have hx1 : ∀ i, ‖x i‖ ≤ 1 := fun i => (hδ i).le
  rw [one_mul, norm_coordinateMonomial]
  apply Finset.prod_le_prod₀
  · intro i hi
    exact Real.rpow_nonneg (hpos i).le _
  · intro i hi
    exact Real.rpow_le_rpow_of_exponent_ge (hpos i) (hx1 i) (by linarith [hq i])

/-- A joint holomorphic factor on a full sup-norm polyball, with the required
identity on the simultaneously punctured polyball. -/
def HasFinHolomorphicFactorAtZero {k : ℕ}
    (f : (Fin k → ℂ) → ℂ) (q : Fin k → ℝ) : Prop :=
  ∃ ρ > 0, ∃ g : (Fin k → ℂ) → ℂ,
    DifferentiableOn ℂ g (ball 0 ρ) ∧
      ∀ x ∈ ball 0 ρ, (∀ i, x i ≠ 0) →
        f x = coordinateMonomial (fun i => ⌈q i⌉) x * g x

/-- An integral coordinate monomial has the evident factor at its own orders. -/
theorem hasFinHolomorphicFactorAtZero_coordinateMonomial {k : ℕ} (n : Fin k → ℤ) :
    HasFinHolomorphicFactorAtZero (coordinateMonomial n) (fun i => (n i : ℝ)) := by
  refine ⟨1, zero_lt_one, fun _ => 1, differentiableOn_const _, ?_⟩
  intro x hx hne
  simp

/-- The same factorization at arbitrary real orders with prescribed ceilings. -/
theorem hasFinHolomorphicFactorAtZero_coordinateMonomial_of_ceil_eq {k : ℕ}
    (n : Fin k → ℤ) (q : Fin k → ℝ) (hq : ∀ i, ⌈q i⌉ = n i) :
    HasFinHolomorphicFactorAtZero (coordinateMonomial n) q := by
  refine ⟨1, zero_lt_one, fun _ => 1, differentiableOn_const _, ?_⟩
  intro x hx hne
  simp [hq]

/-- Compose a head-coordinate factorization with a tail-coordinate
factorization.  No values on coordinate axes occur in this identity. -/
theorem factor_cons {k : ℕ} {f g h : (Fin (k + 1) → ℂ) → ℂ}
    {s : Set (Fin (k + 1) → ℂ)} {n₀ : ℤ} {n : Fin k → ℤ}
    (hf : ∀ x ∈ s, f x = x 0 ^ n₀ * g x)
    (hg : ∀ x ∈ s, g x = coordinateMonomial n (Fin.tail x) * h x) :
    ∀ x ∈ s, f x = coordinateMonomial (Fin.cons n₀ n) x * h x := by
  intro x hx
  rw [hf x hx, hg x hx, coordinateMonomial_cons]
  ring

/-- Real-exponent form of `factor_cons`: induction preserves exactly the
coordinatewise ceilings, with no change to the quantified growth orders. -/
theorem factor_cons_ceil {k : ℕ} {f g h : (Fin (k + 1) → ℂ) → ℂ}
    {s : Set (Fin (k + 1) → ℂ)} {q₀ : ℝ} {q : Fin k → ℝ}
    (hf : ∀ x ∈ s, f x = x 0 ^ (⌈q₀⌉ : ℤ) * g x)
    (hg : ∀ x ∈ s,
      g x = coordinateMonomial (fun i => ⌈q i⌉) (Fin.tail x) * h x) :
    ∀ x ∈ s,
      f x = coordinateMonomial
        (fun i => ⌈(Fin.cons q₀ q : Fin (k + 1) → ℝ) i⌉) x * h x := by
  have hceil : (fun i => ⌈(Fin.cons q₀ q : Fin (k + 1) → ℝ) i⌉) =
      Fin.cons ⌈q₀⌉ (fun i => ⌈q i⌉) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hceil]
  exact factor_cons (n₀ := ⌈q₀⌉) (n := fun i => ⌈q i⌉) hf hg

/-- The two-variable instance of `factor_cons`, in product-space notation. -/
theorem factor_two {f g h : ℂ × ℂ → ℂ} {s : Set (ℂ × ℂ)} {n m : ℤ}
    (hf : ∀ p ∈ s, f p = p.1 ^ n * g p)
    (hg : ∀ p ∈ s, g p = p.2 ^ m * h p) :
    ∀ p ∈ s, f p = p.1 ^ n * p.2 ^ m * h p := by
  intro p hp
  rw [hf p hp, hg p hp]
  ring

/-- Replace all values on the union of the coordinate axes by an arbitrary
function `a`.  Off that union the original function is unchanged. -/
def updateCoordinateAxes {k : ℕ} (f a : (Fin k → ℂ) → ℂ)
    (x : Fin k → ℂ) : ℂ := by
  classical
  exact if ∃ i, x i = 0 then a x else f x

@[simp] theorem updateCoordinateAxes_of_ne {k : ℕ} {f a : (Fin k → ℂ) → ℂ}
    {x : Fin k → ℂ} (hx : ∀ i, x i ≠ 0) :
    updateCoordinateAxes f a x = f x := by
  classical
  have h : ¬ ∃ i, x i = 0 := by
    rintro ⟨i, hi⟩
    exact hx i hi
  simp [updateCoordinateAxes, h]

/-- Arbitrary axis values do not affect joint differentiability on any set
which avoids every coordinate axis. -/
theorem differentiableOn_updateCoordinateAxes {k : ℕ} {f a : (Fin k → ℂ) → ℂ}
    {s : Set (Fin k → ℂ)} (hs : ∀ x ∈ s, ∀ i, x i ≠ 0)
    (hf : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (updateCoordinateAxes f a) s := by
  apply hf.congr
  intro x hx
  exact updateCoordinateAxes_of_ne (hs x hx)

/-- Arbitrary axis values do not affect the quantified `Fin k` growth bound. -/
theorem finGrowthBoundAtZero_updateCoordinateAxes {k : ℕ}
    {f a : (Fin k → ℂ) → ℂ} {q : Fin k → ℝ}
    (hf : FinGrowthBoundAtZero f q) :
    FinGrowthBoundAtZero (updateCoordinateAxes f a) q := by
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hbound⟩ := hf ε hε
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro x hpos hxδ
  have hne : ∀ i, x i ≠ 0 := fun i => norm_pos_iff.mp (hpos i)
  rw [updateCoordinateAxes_of_ne hne]
  exact hbound x hpos hxδ

/-- Arbitrary axis values do not affect the full-polyball factor conclusion. -/
theorem hasFinHolomorphicFactorAtZero_updateCoordinateAxes {k : ℕ}
    {f a : (Fin k → ℂ) → ℂ} {q : Fin k → ℝ}
    (hf : HasFinHolomorphicFactorAtZero f q) :
    HasFinHolomorphicFactorAtZero (updateCoordinateAxes f a) q := by
  obtain ⟨ρ, hρ, g, hg, heq⟩ := hf
  refine ⟨ρ, hρ, g, hg, ?_⟩
  intro x hx hne
  rw [updateCoordinateAxes_of_ne hne]
  exact heq x hx hne

/-- The negative two-coordinate monomial is exactly `z⁻² * w⁻¹`. -/
theorem negative_coordinateMonomial_two (z w : ℂ) :
    coordinateMonomial ![-2, -1] ![z, w] =
      z ^ (-2 : ℤ) * w ^ (-1 : ℤ) := by
  exact coordinateMonomial_two (-2) (-1) z w

/-- Negative two-coordinate orders are nonvacuous. -/
theorem negative_coordinateMonomial_growth :
    FinGrowthBoundAtZero
      (coordinateMonomial ![-2, -1]) ![-2, -1] := by
  apply finGrowthBoundAtZero_coordinateMonomial_of_le
  intro i
  fin_cases i <;> norm_num

/-- The same negative monomial has the predicted full-polyball factor. -/
theorem negative_coordinateMonomial_factor :
    HasFinHolomorphicFactorAtZero
      (coordinateMonomial ![-2, -1]) ![-2, -1] := by
  have h := hasFinHolomorphicFactorAtZero_coordinateMonomial (n := ![-2, -1])
  have hq : (fun i : Fin 2 => ((![-2, -1] : Fin 2 → ℤ) i : ℝ)) = ![-2, -1] := by
    funext i
    fin_cases i <;> norm_num
  rw [hq] at h
  exact h

/-- The order-one two-coordinate monomial is exactly `z * w`. -/
theorem coordinateMonomial_two_one_one (z w : ℂ) :
    coordinateMonomial ![1, 1] ![z, w] = z * w := by
  simpa using coordinateMonomial_two 1 1 z w

/-- The monomial `z * w` satisfies the fractional orders `1/2, 1/2`. -/
theorem fractional_coordinateMonomial_growth :
    FinGrowthBoundAtZero
      (coordinateMonomial ![1, 1]) ![1 / 2, 1 / 2] := by
  apply finGrowthBoundAtZero_coordinateMonomial_of_le
  intro i
  fin_cases i <;> norm_num

/-- Fractional real orders `1/2, 1/2` give the integral factor `z * w`. -/
theorem fractional_coordinateMonomial_factor :
    HasFinHolomorphicFactorAtZero
      (coordinateMonomial ![1, 1]) ![1 / 2, 1 / 2] := by
  apply hasFinHolomorphicFactorAtZero_coordinateMonomial_of_ceil_eq
  intro i
  fin_cases i <;> norm_num


end
end Mochizuki
