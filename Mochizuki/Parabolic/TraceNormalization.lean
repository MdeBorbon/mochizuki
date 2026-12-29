module

public import Mochizuki.Parabolic.SurfaceEnergy
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Trace normalization for the zero-Higgs surface metric (M06, Lemmas 6.2–6.3).

The source normalization is
`Δ g = i Λ tr F(h₀) - i rank(E) a`, followed by
`g' = g / rank(E)` and `hᵢₙ = h₀ exp(-g')`.  The conformal curvature law is
`F(hᵢₙ) = F(h₀) + ∂∂̄g' • id`, and the Kähler contraction identity used here is
`i Λ∂∂̄u = -Δu`.  M06 §2.4.1, printed p. 16, writes this as
`Δ'' = -i Λω ∂∂̄ = -2 ∂z ∂̄z`.

`ScalarContraction` isolates exactly the linearity and contraction laws needed
for the algebraic reduction.  No scalar Poisson solution is asserted to exist.
The main normalization theorem takes such a solution as an explicit hypothesis.
It also proves that the correction leaves the trace-free contracted curvature
unchanged; consequently the scalar step alone does not prove the full
Hermitian–Einstein condition when that trace-free part is nonzero.
-/

@[expose] public section

namespace Mochizuki

open Complex

noncomputable section

variable {X G : Type*} [AddCommGroup G] [Module ℝ G]

/-- The scalar operators needed for M06's trace normalization.  `toFun` evaluates
an abstract correction on the base, `laplacian` is Δ, and `contractedDDbar` is
the complex scalar obtained by contracting `∂∂̄` of the correction.  The last
field records the normalization `i Λ∂∂̄u = -Δu`. -/
structure ScalarContraction (X G : Type*) [AddCommGroup G] [Module ℝ G] where
  toFun : G → X → ℝ
  laplacian : G → X → ℝ
  contractedDDbar : G → X → ℂ
  toFun_add : ∀ u v, toFun (u + v) = toFun u + toFun v
  toFun_smul : ∀ (c : ℝ) u, toFun (c • u) = c • toFun u
  laplacian_add : ∀ u v, laplacian (u + v) = laplacian u + laplacian v
  laplacian_smul : ∀ (c : ℝ) u, laplacian (c • u) = c • laplacian u
  contractedDDbar_add : ∀ u v,
    contractedDDbar (u + v) = contractedDDbar u + contractedDDbar v
  contractedDDbar_smul : ∀ (c : ℝ) u,
    contractedDDbar (c • u) = (c : ℂ) • contractedDDbar u
  laplacian_contractedDDbar : ∀ u x,
    Complex.I * contractedDDbar u x = -(laplacian u x : ℂ)

/-- The normalized correction `g' = g / rank(E)`, written as inverse scalar
multiplication so that the linearity laws apply directly. -/
def rankNormalized (r : ℕ) (g : G) : G := (r : ℝ)⁻¹ • g

/-- The scalar endomorphism added to the contracted curvature by the conformal
change `h₀ ↦ h₀ exp(-g')`. -/
def scalarCorrection (S : ScalarContraction X G) (r : ℕ) (g : G) (x : X) :
    Matrix (Fin r) (Fin r) ℂ :=
  S.contractedDDbar (rankNormalized r g) x • (1 : Matrix (Fin r) (Fin r) ℂ)

/-- The contracted curvature after the scalar conformal correction. -/
def correctedContraction (S : ScalarContraction X G) (r : ℕ)
    (A : X → Matrix (Fin r) (Fin r) ℂ) (g : G) (x : X) :
    Matrix (Fin r) (Fin r) ℂ :=
  A x + scalarCorrection S r g x

/-- The trace-free part of a finite-rank contracted curvature endomorphism. -/
def traceFree {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  A - ((A.trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ))

@[simp] theorem trace_traceFree {r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin r) (Fin r) ℂ) : (traceFree A).trace = 0 := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  simp [traceFree, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, hrC]

/-- M06 Lemma 6.2(i), with `A x = Λ F(h₀) x` and `a` the constant in (43).
This is a predicate on a proposed correction, not an existence theorem. -/
def SolvesTracePoisson (S : ScalarContraction X G) (r : ℕ)
    (A : X → Matrix (Fin r) (Fin r) ℂ) (a : ℂ) (g : G) : Prop :=
  ∀ x, (S.laplacian g x : ℂ) =
    Complex.I * (A x).trace - Complex.I * (r : ℂ) * a

@[simp] theorem trace_scalarCorrection (S : ScalarContraction X G) (r : ℕ)
    (g : G) (x : X) :
    (scalarCorrection S r g x).trace =
      (r : ℂ) * S.contractedDDbar (rankNormalized r g) x := by
  simp [scalarCorrection, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]

@[simp] theorem trace_correctedContraction (S : ScalarContraction X G) (r : ℕ)
    (A : X → Matrix (Fin r) (Fin r) ℂ) (g : G) (x : X) :
    (correctedContraction S r A g x).trace =
      (A x).trace + (r : ℂ) * S.contractedDDbar (rankNormalized r g) x := by
  rw [correctedContraction, Matrix.trace_add, trace_scalarCorrection]

/-- Adding a scalar endomorphism does not change the trace-free part. -/
theorem traceFree_add_scalar {r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin r) (Fin r) ℂ) (c : ℂ) :
    traceFree (A + c • (1 : Matrix (Fin r) (Fin r) ℂ)) = traceFree A := by
  have htrace : (A + c • (1 : Matrix (Fin r) (Fin r) ℂ)).trace =
      A.trace + (r : ℂ) * c := by
    simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      mul_comm]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hdiv : (A.trace + (r : ℂ) * c) / (r : ℂ) = A.trace / (r : ℂ) + c := by
    field_simp [hrC]
  unfold traceFree
  rw [htrace, hdiv, add_smul]
  abel

/-- The scalar conformal correction leaves the trace-free contracted curvature
unchanged.  This is the precise reason that Lemma 6.2 alone cannot remove a
nonzero trace-free part. -/
theorem traceFree_correctedContraction (S : ScalarContraction X G) {r : ℕ}
    (hr : 0 < r) (A : X → Matrix (Fin r) (Fin r) ℂ) (g : G) (x : X) :
    traceFree (correctedContraction S r A g x) = traceFree (A x) := by
  exact traceFree_add_scalar hr (A x) (S.contractedDDbar (rankNormalized r g) x)

/-- The contraction identity and the two linearity laws give the exact change
of `i tr ΛF` under the rank-normalized scalar correction. -/
theorem I_mul_trace_correctedContraction (S : ScalarContraction X G) {r : ℕ}
    (hr : 0 < r) (A : X → Matrix (Fin r) (Fin r) ℂ) (g : G) (x : X) :
    Complex.I * (correctedContraction S r A g x).trace =
      Complex.I * (A x).trace - (S.laplacian g x : ℂ) := by
  rw [trace_correctedContraction]
  have hC := S.laplacian_contractedDDbar (rankNormalized r g) x
  simp only [rankNormalized] at hC
  have hL := congrFun (S.laplacian_smul (r : ℝ)⁻¹ g) x
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  change Complex.I * ((A x).trace +
    (r : ℂ) * S.contractedDDbar ((r : ℝ)⁻¹ • g) x) = _
  rw [show Complex.I * ((A x).trace +
      (r : ℂ) * S.contractedDDbar ((r : ℝ)⁻¹ • g) x) =
      Complex.I * (A x).trace +
        (r : ℂ) * (Complex.I * S.contractedDDbar ((r : ℝ)⁻¹ • g) x) by ring]
  rw [hC]
  rw [hL]
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp [hrR, hrC] ; ring

/-- **Conditional trace normalization.**  If `g` satisfies the exact scalar
equation of M06 Lemma 6.2(i), then the corrected metric has
`tr ΛF(hᵢₙ) = rank(E) • a`.  Existence of `g` is not assumed or proved here. -/
theorem trace_correctedContraction_of_solvesTracePoisson
    (S : ScalarContraction X G) {r : ℕ} (hr : 0 < r)
    (A : X → Matrix (Fin r) (Fin r) ℂ) (a : ℂ) (g : G)
    (hg : SolvesTracePoisson S r A a g) (x : X) :
    (correctedContraction S r A g x).trace = (r : ℂ) * a := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [I_mul_trace_correctedContraction S hr A g x, hg x]
  ring

/-- The real form of the scalar Poisson equation.  This is the equation to
integrate in the compatibility condition for the Einstein constant. -/
theorem laplacian_eq_real_of_solvesTracePoisson
    (S : ScalarContraction X G) (r : ℕ)
    (A : X → Matrix (Fin r) (Fin r) ℂ) (a : ℂ) (g : G)
    (hg : SolvesTracePoisson S r A a g) (x : X) :
    S.laplacian g x = (Complex.I * (A x).trace).re -
      (r : ℝ) * (Complex.I * a).re := by
  have h := congrArg Complex.re (hg x)
  have hreal : (Complex.I * (r : ℂ) * a).re =
      (r : ℝ) * (Complex.I * a).re := by
    rw [show Complex.I * (r : ℂ) * a = (r : ℂ) * (Complex.I * a) by ring]
    simp [Complex.mul_re]
  rw [Complex.sub_re, hreal] at h
  simpa using h

/-- **Necessary integral compatibility.**  On a finite-measure base, if the
Laplacian has zero integral (for example on a closed manifold, which is an
explicit analytic input here), the real scalar equation forces the source to
have integral `rank * (i*a).re * volume`.  All integrability hypotheses are
retained; nonintegrable functions are not silently assigned an integral.  For
the volume measure this is the real form of M06's compatibility integral
`(tr ΛF(h₀) - rank(E) * a) ωε² = 0`. -/
theorem integral_real_trace_eq_of_solvesTracePoisson
    [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] (S : ScalarContraction X G) (r : ℕ)
    (A : X → Matrix (Fin r) (Fin r) ℂ) (a : ℂ) (g : G)
    (hg : SolvesTracePoisson S r A a g)
    (hIntΔ : MeasureTheory.Integrable (fun x => S.laplacian g x) μ)
    (hΔ : ∫ x, S.laplacian g x ∂μ = 0) :
    (∫ x, (Complex.I * (A x).trace).re ∂μ) =
      (r : ℝ) * (Complex.I * a).re * μ.real Set.univ := by
  have hpoint : (fun x => S.laplacian g x) =
      (fun x => (Complex.I * (A x).trace).re -
        (r : ℝ) * (Complex.I * a).re) := by
    funext x
    exact laplacian_eq_real_of_solvesTracePoisson S r A a g hg x
  have hIntConst : MeasureTheory.Integrable
      (fun _ : X => (r : ℝ) * (Complex.I * a).re) μ :=
    MeasureTheory.integrable_const _
  have hIntA : MeasureTheory.Integrable
      (fun x => (Complex.I * (A x).trace).re) μ := by
    have hsource : (fun x => (Complex.I * (A x).trace).re) =
        (fun x => S.laplacian g x + (r : ℝ) * (Complex.I * a).re) := by
      funext x
      have hx := laplacian_eq_real_of_solvesTracePoisson S r A a g hg x
      linarith
    rw [hsource]
    exact hIntΔ.add hIntConst
  have hi := congrArg (fun f : X → ℝ => ∫ x, f x ∂μ) hpoint
  rw [hΔ, MeasureTheory.integral_sub hIntA hIntConst,
    MeasureTheory.integral_const] at hi
  simp only [smul_eq_mul] at hi
  have hs : (∫ x, (Complex.I * (A x).trace).re ∂μ) =
      μ.real Set.univ * ((r : ℝ) * (Complex.I * a).re) := by
    linarith
  rw [hs]
  ring

/-- If the initial contracted curvature is already scalar, the same explicit
scalar equation gives the full Hermitian–Einstein normalization.  For general
initial data, use `traceFree_correctedContraction`: the remaining trace-free
problem is separate analytic input. -/
theorem correctedContraction_eq_scalar_of_solvesTracePoisson_of_traceFree_eq_zero
    (S : ScalarContraction X G) {r : ℕ} (hr : 0 < r)
    (A : X → Matrix (Fin r) (Fin r) ℂ) (a : ℂ) (g : G)
    (hg : SolvesTracePoisson S r A a g)
    (hA : ∀ x, traceFree (A x) = 0) (x : X) :
    correctedContraction S r A g x = a • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  have htf := traceFree_correctedContraction S hr A g x
  rw [hA x] at htf
  have hEq : correctedContraction S r A g x =
      ((correctedContraction S r A g x).trace / (r : ℂ)) •
        (1 : Matrix (Fin r) (Fin r) ℂ) :=
    sub_eq_zero.mp htf
  rw [hEq, trace_correctedContraction_of_solvesTracePoisson S hr A a g hg x]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hdiv : (r : ℂ) * a / (r : ℂ) = a := by field_simp [hrC]
  rw [hdiv]

/-- A uniform bound on a real scalar function. -/
def BoundedScalar {X : Type*} (u : X → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |u x| ≤ B

/-- The value of `g' = g / rank(E)` on the base. -/
def correctionValue (S : ScalarContraction X G) (r : ℕ) (g : G) (x : X) : ℝ :=
  S.toFun (rankNormalized r g) x

/-- The conformally corrected positive scalar metric density
`hᵢₙ = h₀ exp(-g')`.  For a Hermitian metric this is the scalar factor on each
fibre; the present definition is the corresponding rank-one density model. -/
def scaledMetric (S : ScalarContraction X G) (r : ℕ)
    (h : X → ℝ) (g : G) (x : X) : ℝ :=
  h x * Real.exp (-(correctionValue S r g x))

/-- Pointwise mutual boundedness with explicit positive constants. -/
def PointwiseMutuallyBounded {X : Type*} (h k : X → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, c * h x ≤ k x ∧ k x ≤ C * h x

theorem correctionValue_eq (S : ScalarContraction X G) (r : ℕ) (g : G) (x : X) :
    correctionValue S r g x = (r : ℝ)⁻¹ * S.toFun g x := by
  have h := congrFun (S.toFun_smul (r : ℝ)⁻¹ g) x
  exact h

/-- A bounded scalar correction gives explicit two-sided bounds for the
conformal metric factor.  The constants are `exp(∓B/rank)`, so all dependence
on the bound and rank is visible. -/
theorem scaledMetric_bounds_of_boundedScalar
    (S : ScalarContraction X G) {r : ℕ} (hr : 0 < r)
    (h : X → ℝ) (hh : ∀ x, 0 < h x) (g : G) {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ x, |S.toFun g x| ≤ B) (x : X) :
    Real.exp (-(B / (r : ℝ))) * h x ≤ scaledMetric S r h g x ∧
      scaledMetric S r h g x ≤ Real.exp (B / (r : ℝ)) * h x := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hu : |correctionValue S r g x| ≤ B / (r : ℝ) := by
    rw [correctionValue_eq, abs_mul, abs_inv, abs_of_pos hrR]
    calc
      (r : ℝ)⁻¹ * |S.toFun g x| ≤ (r : ℝ)⁻¹ * B :=
        mul_le_mul_of_nonneg_left (hB x) (inv_nonneg.mpr hrR.le)
      _ = B / (r : ℝ) := by ring
  have hu' := abs_le.mp hu
  have hlow : Real.exp (-(B / (r : ℝ))) ≤
      Real.exp (-(correctionValue S r g x)) := by
    apply Real.exp_le_exp.mpr
    linarith [hu'.2]
  have hhigh : Real.exp (-(correctionValue S r g x)) ≤
      Real.exp (B / (r : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith [hu'.1]
  constructor
  · simpa only [scaledMetric, mul_comm] using
      mul_le_mul_of_nonneg_left hlow (hh x).le
  · simpa only [scaledMetric, mul_comm] using
      mul_le_mul_of_nonneg_left hhigh (hh x).le

/-- The explicit bounds package as pointwise mutual boundedness. -/
theorem pointwiseMutuallyBounded_scaledMetric_of_boundedScalar
    (S : ScalarContraction X G) {r : ℕ} (hr : 0 < r)
    (h : X → ℝ) (hh : ∀ x, 0 < h x) (g : G)
    (hB : BoundedScalar (S.toFun g)) :
    PointwiseMutuallyBounded h (scaledMetric S r h g) := by
  rcases hB with ⟨B, hB0, hB⟩
  refine ⟨Real.exp (-(B / (r : ℝ))), Real.exp (B / (r : ℝ)),
    Real.exp_pos _, Real.exp_pos _, ?_⟩
  exact scaledMetric_bounds_of_boundedScalar S hr h hh g hB0 hB


/-- The corrected rank-one density remains positive when the original density
is positive. -/
theorem scaledMetric_pos (S : ScalarContraction X G) (r : ℕ)
    (h : X → ℝ) (hh : ∀ x, 0 < h x) (g : G) (x : X) :
    0 < scaledMetric S r h g x :=
  mul_pos (hh x) (Real.exp_pos _)

/-- A concrete scalar model pulled back along a real coordinate.  Corrections
are real polynomials, `toFun` is polynomial evaluation, and `laplacian` is the
formal second derivative.  Thus every law in `ScalarContraction` is proved here;
in particular this is not an empty interface. -/
def polynomialScalarContraction {X : Type*} (coord : X → ℝ) :
    ScalarContraction X (Polynomial ℝ) where
  toFun p x := p.eval (coord x)
  laplacian p x :=
    (Polynomial.derivative (Polynomial.derivative p)).eval (coord x)
  contractedDDbar p x := Complex.I *
    (((Polynomial.derivative (Polynomial.derivative p)).eval (coord x) : ℝ) : ℂ)
  toFun_add := by
    intro u v
    funext x
    simp
  toFun_smul := by
    intro c u
    funext x
    simp [Polynomial.eval_smul]
  laplacian_add := by
    intro u v
    funext x
    simp [Polynomial.derivative_add]
  laplacian_smul := by
    intro c u
    funext x
    simp [Polynomial.eval_smul]
  contractedDDbar_add := by
    intro u v
    funext x
    simp [Polynomial.derivative_add]
    ring
  contractedDDbar_smul := by
    intro c u
    funext x
    simp [Polynomial.eval_smul]
    ring
  laplacian_contractedDDbar := by
    intro u x
    rw [← mul_assoc, Complex.I_mul_I]
    simp

/-- The polynomial model on the real line, using the identity coordinate. -/
def realPolynomialScalarContraction :
    ScalarContraction ℝ (Polynomial ℝ) :=
  polynomialScalarContraction id

@[simp] theorem secondDerivative_X_sq :
    Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ 2)) =
      Polynomial.C (2 : ℝ) := by
  norm_num [Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_mul]

@[simp] theorem realPolynomialScalarContraction_laplacian_X_sq (x : ℝ) :
    realPolynomialScalarContraction.laplacian (Polynomial.X ^ 2) x = 2 := by
  change (Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ 2))).eval x = 2
  rw [secondDerivative_X_sq]
  norm_num

/-- A nonzero rank-one solution of the normalized scalar equation.  Here
`A = 0`, `g = X²`, `Δg = 2`, and `a = 2i`, so
`Δg = i tr A - i·1·a = 2`. -/
theorem realPolynomial_rankOne_solvesTracePoisson :
    SolvesTracePoisson realPolynomialScalarContraction 1
      (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) (2 * Complex.I)
      (Polynomial.X ^ 2) := by
  intro x
  rw [realPolynomialScalarContraction_laplacian_X_sq]
  simp only [Matrix.trace_zero, mul_zero, zero_sub, Nat.cast_one, mul_one]
  have hI : Complex.I * (2 * Complex.I) = (-2 : ℂ) := by
    calc
      Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
      _ = -2 := by rw [Complex.I_mul_I]; norm_num
  rw [hI]
  norm_num

/-- The nonzero polynomial example instantiates the conditional normalization
result and gives the expected corrected scalar contracted curvature `2i`. -/
theorem realPolynomial_rankOne_correctedContraction (x : ℝ) :
    correctedContraction realPolynomialScalarContraction 1
      (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) (Polynomial.X ^ 2) x =
        (2 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  apply correctedContraction_eq_scalar_of_solvesTracePoisson_of_traceFree_eq_zero
    realPolynomialScalarContraction (by norm_num) _ (2 * Complex.I) _
    realPolynomial_rankOne_solvesTracePoisson
  intro y
  simp [traceFree]

/-- The coordinate inclusion of the compact interval `[0,1]`. -/
def unitIntervalCoord (x : Set.Icc (0 : ℝ) 1) : ℝ := x.1

/-- The polynomial model on `[0,1]`. -/
def unitIntervalPolynomialScalarContraction :
    ScalarContraction (Set.Icc (0 : ℝ) 1) (Polynomial ℝ) :=
  polynomialScalarContraction unitIntervalCoord

/-- The endpoints of the model interval. -/
def unitIntervalZero : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩

def unitIntervalOne : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

@[simp] theorem unitInterval_toFun_X_sq_zero :
    unitIntervalPolynomialScalarContraction.toFun (Polynomial.X ^ 2) unitIntervalZero = 0 := by
  norm_num [unitIntervalPolynomialScalarContraction, polynomialScalarContraction,
    unitIntervalCoord, unitIntervalZero]

@[simp] theorem unitInterval_toFun_X_sq_one :
    unitIntervalPolynomialScalarContraction.toFun (Polynomial.X ^ 2) unitIntervalOne = 1 := by
  norm_num [unitIntervalPolynomialScalarContraction, polynomialScalarContraction,
    unitIntervalCoord, unitIntervalOne]

/-- The bounded interval correction is nonconstant, not a trivial zero example. -/
theorem unitInterval_toFun_X_sq_nonconstant :
    unitIntervalPolynomialScalarContraction.toFun (Polynomial.X ^ 2) unitIntervalZero ≠
      unitIntervalPolynomialScalarContraction.toFun (Polynomial.X ^ 2) unitIntervalOne := by
  simp

/-- The sharp pointwise bound for `X²` on `[0,1]`. -/
theorem unitInterval_abs_toFun_X_sq_le_one (x : Set.Icc (0 : ℝ) 1) :
    |unitIntervalPolynomialScalarContraction.toFun (Polynomial.X ^ 2) x| ≤ 1 := by
  change |(Polynomial.X ^ 2).eval x.1| ≤ 1
  rw [Polynomial.eval_pow, Polynomial.eval_X, abs_of_nonneg (sq_nonneg x.1)]
  nlinarith [x.property.1, x.property.2]

/-- `X²` is a nonconstant bounded correction on `[0,1]`, with sharp bound one. -/
theorem unitInterval_boundedScalar_X_sq :
    BoundedScalar (unitIntervalPolynomialScalarContraction.toFun (Polynomial.X ^ 2)) :=
  ⟨1, zero_le_one, unitInterval_abs_toFun_X_sq_le_one⟩

/-- Explicit `exp(-1)` and `exp(1)` bounds for a nonconstant bounded polynomial
correction on `[0,1]`.  The original density is `2` and the rank is one. -/
theorem unitInterval_scaledMetric_bounds (x : Set.Icc (0 : ℝ) 1) :
    Real.exp (-1) * (2 : ℝ) ≤
        scaledMetric unitIntervalPolynomialScalarContraction 1
          (fun _ => (2 : ℝ)) (Polynomial.X ^ 2) x ∧
      scaledMetric unitIntervalPolynomialScalarContraction 1
          (fun _ => (2 : ℝ)) (Polynomial.X ^ 2) x ≤ Real.exp 1 * (2 : ℝ) := by
  simpa using scaledMetric_bounds_of_boundedScalar
    unitIntervalPolynomialScalarContraction (r := 1) (by norm_num)
    (fun _ : Set.Icc (0 : ℝ) 1 => (2 : ℝ)) (by intro y; norm_num)
    (Polynomial.X ^ 2) (B := 1) zero_le_one
    unitInterval_abs_toFun_X_sq_le_one x

/-- The explicit interval bounds package as mutual boundedness. -/
theorem unitInterval_scaledMetric_mutuallyBounded :
    PointwiseMutuallyBounded (fun _ : Set.Icc (0 : ℝ) 1 => (2 : ℝ))
      (scaledMetric unitIntervalPolynomialScalarContraction 1
        (fun _ => (2 : ℝ)) (Polynomial.X ^ 2)) :=
  ⟨Real.exp (-1), Real.exp 1, Real.exp_pos _, Real.exp_pos _,
    unitInterval_scaledMetric_bounds⟩


end

end Mochizuki
