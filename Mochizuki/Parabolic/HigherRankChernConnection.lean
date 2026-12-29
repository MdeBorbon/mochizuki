module

public import Mochizuki.Parabolic.VectorBundleSheaf
public import Mochizuki.Parabolic.ChernChart
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FinCases

/-!
# Higher-rank chart connections and their gauge laws

Source correspondence: Plan B, items 3--5, and the local-frame part of
PK Definition 5.1.  The connection convention is the one in `ChernChart`:
`∇ = d - Ω`.  If `g` changes a frame and `g⁻¹` is its inverse, the coefficient
in the new frame is

`gaugeTransform D g Ω = Dg * g⁻¹ + g * Ω * g⁻¹`.

For two commuting derivations `D,E`, the curvature operator of
`(D - Ω_X, E - Ω_Y)` has matrix

`E Ω_X - D Ω_Y + Ω_X Ω_Y - Ω_Y Ω_X`.

We prove the composition/cocycle law and covariance of this curvature under an
arbitrary invertible matrix gauge.  `ChartDerivation` is a small
mathlib-independent additive-derivation interface (only the operations needed
here); it is instantiated by the genuine formal derivative on `ℂ[X]`.

This is an algebraic affine-chart model, not a compact manifold or a sheaf
existence theorem.  The final analytic test uses an explicit holomorphic
`MatrixFrameChange` on `ℂ` and checks the same sign convention on sections.
No logarithmic extension, global Chern--Weil comparison, or analytic existence
result is asserted.
-/

@[expose] public section

namespace Mochizuki

/-- An additive derivation on a commutative ring, with the product rule in the
same order as `Polynomial.derivative_mul`. -/
structure ChartDerivation (A : Type*) [CommRing A] where
  d : A →+ A
  map_one : d 1 = 0
  leibniz : ∀ a b : A, d (a * b) = d a * b + a * d b

namespace ChartDerivation

variable {A : Type*} [CommRing A]

/-- The zero derivation. -/
def zero : ChartDerivation A where
  d := 0
  map_one := rfl
  leibniz := by intros; simp

end ChartDerivation

/-- An invertible matrix with a specified two-sided inverse. -/
structure MatrixGauge (r : ℕ) (A : Type*) [CommRing A] where
  G : Matrix (Fin r) (Fin r) A
  inv : Matrix (Fin r) (Fin r) A
  inv_mul : inv * G = 1
  mul_inv : G * inv = 1

namespace MatrixGauge

variable {r : ℕ} {A : Type*} [CommRing A]

/-- The identity gauge. -/
def identity : MatrixGauge r A where
  G := 1
  inv := 1
  inv_mul := Matrix.one_mul 1
  mul_inv := Matrix.one_mul 1

/-- Composition in the same order as `MatrixFrameChange.comp`: first `g`, then
`k`, with forward matrix `k.G * g.G`. -/
def comp (g k : MatrixGauge r A) : MatrixGauge r A where
  G := k.G * g.G
  inv := g.inv * k.inv
  inv_mul := by
    have hQK : ∀ M, k.inv * (k.G * M) = M := by
      intro M
      rw [← Matrix.mul_assoc, k.inv_mul, Matrix.one_mul]
    have hPG : ∀ M, g.inv * (g.G * M) = M := by
      intro M
      rw [← Matrix.mul_assoc, g.inv_mul, Matrix.one_mul]
    noncomm_ring [hQK, hPG, g.inv_mul]
  mul_inv := by
    have hGP : ∀ M, g.G * (g.inv * M) = M := by
      intro M
      rw [← Matrix.mul_assoc, g.mul_inv, Matrix.one_mul]
    have hKQ : ∀ M, k.G * (k.inv * M) = M := by
      intro M
      rw [← Matrix.mul_assoc, k.mul_inv, Matrix.one_mul]
    noncomm_ring [hGP, hKQ, k.mul_inv]

@[simp] theorem comp_G (g k : MatrixGauge r A) : (g.comp k).G = k.G * g.G := rfl
@[simp] theorem comp_inv (g k : MatrixGauge r A) : (g.comp k).inv = g.inv * k.inv := rfl

end MatrixGauge

/-- Entrywise extension of a scalar derivation to square matrices. -/
def matrixDer {r : ℕ} {A : Type*} [CommRing A] (D : ChartDerivation A)
    (M : Matrix (Fin r) (Fin r) A) : Matrix (Fin r) (Fin r) A :=
  fun i j => D.d (M i j)

variable {r : ℕ} {A : Type*} [CommRing A]

@[simp] theorem matrixDer_zero (D : ChartDerivation A) :
    matrixDer D (0 : Matrix (Fin r) (Fin r) A) = 0 := by
  ext i j
  simp [matrixDer]

@[simp] theorem matrixDer_zeroDerivation (M : Matrix (Fin r) (Fin r) A) :
    matrixDer (ChartDerivation.zero (A := A)) M = 0 := by
  ext i j
  rfl

@[simp] theorem matrixDer_one (D : ChartDerivation A) :
    matrixDer D (1 : Matrix (Fin r) (Fin r) A) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [matrixDer, Matrix.one_apply, h, D.map_one]

@[simp] theorem matrixDer_add (D : ChartDerivation A)
    (M N : Matrix (Fin r) (Fin r) A) :
    matrixDer D (M + N) = matrixDer D M + matrixDer D N := by
  ext i j
  simp [matrixDer]

/-- Entrywise derivatives satisfy the noncommutative matrix product rule. -/
theorem matrixDer_mul (D : ChartDerivation A)
    (M N : Matrix (Fin r) (Fin r) A) :
    matrixDer D (M * N) = matrixDer D M * N + M * matrixDer D N := by
  ext i j
  simp only [matrixDer, Matrix.mul_apply, Matrix.add_apply, map_sum]
  simp_rw [D.leibniz]
  rw [Finset.sum_add_distrib]

/-- Derivative of a specified matrix inverse. -/
theorem matrixDer_inv (D : ChartDerivation A) (g : MatrixGauge r A) :
    matrixDer D g.inv = -(g.inv * matrixDer D g.G * g.inv) := by
  have h := congrArg (matrixDer D) g.mul_inv
  rw [matrixDer_mul, matrixDer_one] at h
  have hG : g.G * matrixDer D g.inv = -(matrixDer D g.G * g.inv) :=
    eq_neg_of_add_eq_zero_right h
  calc
    matrixDer D g.inv = (g.inv * g.G) * matrixDer D g.inv := by
      rw [g.inv_mul, Matrix.one_mul]
    _ = g.inv * (g.G * matrixDer D g.inv) := by rw [Matrix.mul_assoc]
    _ = g.inv * (-(matrixDer D g.G * g.inv)) := by rw [hG]
    _ = -(g.inv * matrixDer D g.G * g.inv) := by noncomm_ring

/-- Gauge transformation of a connection coefficient for `∇ = d - Ω`. -/
def gaugeTransform (D : ChartDerivation A) (g : MatrixGauge r A)
    (Ω : Matrix (Fin r) (Fin r) A) : Matrix (Fin r) (Fin r) A :=
  matrixDer D g.G * g.inv + g.G * Ω * g.inv

@[simp] theorem gaugeTransform_identity (D : ChartDerivation A)
    (Ω : Matrix (Fin r) (Fin r) A) :
    gaugeTransform D (MatrixGauge.identity (r := r) (A := A)) Ω = Ω := by
  simp [gaugeTransform, MatrixGauge.identity]

/-- Gauge transformations compose with the same cocycle order as holomorphic
frame changes. -/
theorem gaugeTransform_comp (D : ChartDerivation A) (g k : MatrixGauge r A)
    (Ω : Matrix (Fin r) (Fin r) A) :
    gaugeTransform D k (gaugeTransform D g Ω) = gaugeTransform D (g.comp k) Ω := by
  have hGP : ∀ M, g.G * (g.inv * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, g.mul_inv, Matrix.one_mul]
  simp only [gaugeTransform, MatrixGauge.comp_G, MatrixGauge.comp_inv,
    matrixDer_mul]
  noncomm_ring [hGP]

/-- Matrix curvature for the operator convention `∇ = d - Ω`. -/
def curvature (D E : ChartDerivation A)
    (X Y : Matrix (Fin r) (Fin r) A) : Matrix (Fin r) (Fin r) A :=
  matrixDer E X - matrixDer D Y + X * Y - Y * X

/-- **Curvature covariance.**  Mixed derivatives commute, and no commutativity
of the matrix coefficients is assumed. -/
theorem curvature_gauge (D E : ChartDerivation A) (g : MatrixGauge r A)
    (X Y : Matrix (Fin r) (Fin r) A)
    (hcomm : ∀ a : A, D.d (E.d a) = E.d (D.d a)) :
    curvature D E (gaugeTransform D g X) (gaugeTransform E g Y) =
      g.G * curvature D E X Y * g.inv := by
  have hDE : matrixDer E (matrixDer D g.G) = matrixDer D (matrixDer E g.G) := by
    ext i j
    exact (hcomm (g.G i j)).symm
  have hD := matrixDer_inv D g
  have hE := matrixDer_inv E g
  have hPG : ∀ M, g.inv * (g.G * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, g.inv_mul, Matrix.one_mul]
  have hGP : ∀ M, g.G * (g.inv * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, g.mul_inv, Matrix.one_mul]
  simp only [curvature, gaugeTransform, matrixDer_add, matrixDer_mul, hDE]
  noncomm_ring [hD, hE, hPG, hGP]

/-- In particular flatness is invariant under every invertible matrix gauge. -/
theorem curvature_gauge_eq_zero (D E : ChartDerivation A) (g : MatrixGauge r A)
    (X Y : Matrix (Fin r) (Fin r) A)
    (hcomm : ∀ a : A, D.d (E.d a) = E.d (D.d a))
    (hflat : curvature D E X Y = 0) :
    curvature D E (gaugeTransform D g X) (gaugeTransform E g Y) = 0 := by
  rw [curvature_gauge D E g X Y hcomm, hflat, Matrix.mul_zero, Matrix.zero_mul]

end Mochizuki

namespace Mochizuki

/-- Equality of matrix gauges is determined by the forward and inverse
matrices; the inverse identities are proof fields. -/
@[ext] theorem MatrixGauge.ext {r : ℕ} {A : Type*} [CommRing A]
    {g k : MatrixGauge r A} (hG : g.G = k.G) (hinv : g.inv = k.inv) : g = k := by
  cases g
  cases k
  simp_all

/-- A point of an existing holomorphic frame change is an invertible matrix in
the sense used by the algebraic connection laws. -/
def MatrixFrameChange.gaugeAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ} {U : Set E} (T : MatrixFrameChange r U) {x : E} (hx : x ∈ U) :
    MatrixGauge r ℂ where
  G := matrixAt T.G x
  inv := matrixAt T.Ginv x
  inv_mul := T.left_inv x hx
  mul_inv := T.right_inv x hx

/-- The pointwise adapter preserves the composition order of frame changes. -/
theorem MatrixFrameChange.gaugeAt_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {r : ℕ} {U : Set E}
    (G K : MatrixFrameChange r U) {x : E} (hx : x ∈ U) :
    (G.comp K).gaugeAt hx = (G.gaugeAt hx).comp (K.gaugeAt hx) := by
  apply MatrixGauge.ext
  · ext i j
    simp [MatrixFrameChange.gaugeAt, MatrixGauge.comp, MatrixFrameChange.comp,
      matrixAt, Matrix.mul_apply]
  · ext i j
    simp [MatrixFrameChange.gaugeAt, MatrixGauge.comp, MatrixFrameChange.comp,
      matrixAt, Matrix.mul_apply]

variable {r : ℕ} {A : Type*} [CommRing A] [StarRing A]

/-- Real-direction metric compatibility for `∇ = d - Ω`:
`dH = ΩᴴH + HΩ`.  For the constant standard metric this is precisely the
skew-Hermitian condition. -/
def MetricCompatible (D : ChartDerivation A)
    (H Ω : Matrix (Fin r) (Fin r) A) : Prop :=
  matrixDer D H = Ω.conjTranspose * H + H * Ω

/-- Coefficients preserving the standard Hermitian metric. -/
def SkewHermitian (Ω : Matrix (Fin r) (Fin r) A) : Prop :=
  Ω.conjTranspose + Ω = 0

theorem metricCompatible_identity (D : ChartDerivation A)
    (Ω : Matrix (Fin r) (Fin r) A) (hΩ : SkewHermitian Ω) :
    MetricCompatible D 1 Ω := by
  unfold MetricCompatible
  rw [matrixDer_one]
  change Ω.conjTranspose + Ω = 0 at hΩ
  simpa using hΩ.symm

/-- Conjugation preserves skew-Hermitian coefficients.  Combined with a
constant unitary gauge (`Dg = 0`, `g.inv = g.Gᴴ`), this says that gauge
transformation preserves compatibility with the identity metric. -/
theorem skewHermitian_conjugate
    (U Ω : Matrix (Fin r) (Fin r) A) (hΩ : SkewHermitian Ω) :
    SkewHermitian (U * Ω * U.conjTranspose) := by
  unfold SkewHermitian at *
  have h := congrArg (fun M => U * M * U.conjTranspose) hΩ
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simpa [Matrix.mul_assoc] using h

/-- A constant unitary gauge preserves compatibility with the standard
Hermitian metric. -/
theorem metricCompatible_constant_unitary_gauge (D : ChartDerivation A)
    (g : MatrixGauge r A) (Ω : Matrix (Fin r) (Fin r) A)
    (hD : matrixDer D g.G = 0) (hunit : g.inv = g.G.conjTranspose)
    (hΩ : SkewHermitian Ω) :
    MetricCompatible D 1 (gaugeTransform D g Ω) := by
  apply metricCompatible_identity
  rw [gaugeTransform, hD, Matrix.zero_mul, zero_add, hunit]
  exact skewHermitian_conjugate _ _ hΩ

/-- Squared norm for the standard Hermitian metric on `ℂ^r`. -/
def standardNormSq (v : Fin r → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

/-- The standard Hermitian metric is positive: every nonzero vector has
strictly positive squared norm. -/
theorem standardNormSq_pos {v : Fin r → ℂ} (hv : v ≠ 0) : 0 < standardNormSq v := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  unfold standardNormSq
  refine Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ?_
  exact ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

/-- A diagonal matrix with purely imaginary diagonal entries. -/
def imaginaryDiagonal (a : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun i => (a i : ℂ) * Complex.I)

theorem skewHermitian_imaginaryDiagonal (a : Fin r → ℝ) :
    SkewHermitian (imaginaryDiagonal a) := by
  unfold SkewHermitian imaginaryDiagonal
  rw [Matrix.diagonal_conjTranspose]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.add_apply,
      Matrix.zero_apply]
    apply Complex.ext <;> simp
  · simp [Matrix.diagonal, h]

/-- A two-parameter family of diagonal rank-two coefficients. -/
def unitaryFlatX (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  imaginaryDiagonal ![a, b]

/-- A second diagonal coefficient, commuting with `unitaryFlatX`. -/
def unitaryFlatY (c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  imaginaryDiagonal ![c, d]

theorem skewHermitian_unitaryFlatX (a b : ℝ) : SkewHermitian (unitaryFlatX a b) :=
  skewHermitian_imaginaryDiagonal _

theorem skewHermitian_unitaryFlatY (c d : ℝ) : SkewHermitian (unitaryFlatY c d) :=
  skewHermitian_imaginaryDiagonal _

/-- The diagonal coefficients give a flat unitary formal connection. -/
theorem curvature_unitaryFlat (a b c d : ℝ) :
    curvature (ChartDerivation.zero (A := ℂ)) ChartDerivation.zero
      (unitaryFlatX a b) (unitaryFlatY c d) = 0 := by
  simp [curvature, unitaryFlatX, unitaryFlatY, imaginaryDiagonal,
    Matrix.diagonal_mul_diagonal, mul_comm]

/-- Concrete nonzero compatibility regression: the identity metric is positive
and the coefficient with parameters `(1,2)` is skew-Hermitian. -/
example : MetricCompatible (ChartDerivation.zero (A := ℂ)) 1 (unitaryFlatX 1 2) :=
  metricCompatible_identity _ _ (skewHermitian_unitaryFlatX 1 2)

end Mochizuki

namespace Mochizuki

/-- The genuine formal derivative on the polynomial affine line over `ℂ`. -/
noncomputable def polyDeriv : ChartDerivation (Polynomial ℂ) where
  d := Polynomial.derivative.toAddMonoidHom
  map_one := by simp
  leibniz := by
    intro a b
    exact Polynomial.derivative_mul

/-- The nonconstant unipotent gauge `[[1, X], [0, 1]]`. -/
noncomputable def unipotentPolyGauge : MatrixGauge 2 (Polynomial ℂ) where
  G := !![1, Polynomial.X; 0, 1]
  inv := !![1, -Polynomial.X; 0, 1]
  inv_mul := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  mul_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The nonzero constant elementary matrix `E₁₂`. -/
noncomputable def polyE12 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := !![0, 1; 0, 0]

/-- The constant elementary matrix `E₂₁`. -/
noncomputable def polyE21 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := !![0, 0; 1, 0]

theorem matrixDer_unipotentPolyGauge :
    matrixDer polyDeriv unipotentPolyGauge.G = polyE12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotentPolyGauge, polyE12, matrixDer, polyDeriv,
      Polynomial.derivative_X]

/-- Transforming the zero connection by the nonconstant gauge produces `E₁₂`,
not the zero matrix. -/
theorem gaugeTransform_unipotentPolyGauge_zero :
    gaugeTransform polyDeriv unipotentPolyGauge 0 = polyE12 := by
  rw [gaugeTransform, matrixDer_unipotentPolyGauge]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotentPolyGauge, polyE12, Matrix.mul_apply, Fin.sum_univ_two]

/-- The transformed coefficient is non-vacuous. -/
theorem gaugeTransform_unipotentPolyGauge_ne_zero :
    gaugeTransform polyDeriv unipotentPolyGauge 0 ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) => M 0 1) h
  rw [gaugeTransform_unipotentPolyGauge_zero] at h01
  norm_num [polyE12] at h01

/-- Flatness persists even though the transformed coefficient is nonzero. -/
theorem curvature_unipotentPolyGauge :
    curvature polyDeriv polyDeriv
      (gaugeTransform polyDeriv unipotentPolyGauge 0)
      (gaugeTransform polyDeriv unipotentPolyGauge 0) = 0 := by
  apply curvature_gauge_eq_zero polyDeriv polyDeriv unipotentPolyGauge 0 0
  · intro a
    rfl
  · simp [curvature]

/-- Direct calculation of the same flatness result, independently of the
covariance theorem. -/
theorem curvature_unipotentPolyGauge_direct :
    curvature polyDeriv polyDeriv
      (gaugeTransform polyDeriv unipotentPolyGauge 0)
      (gaugeTransform polyDeriv unipotentPolyGauge 0) = 0 := by
  rw [gaugeTransform_unipotentPolyGauge_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [curvature, matrixDer, polyDeriv, polyE12, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The commutator term in the curvature is not identically zero:
`[E₁₂,E₂₁] = diag(1,-1)`. -/
theorem curvature_polyE12_polyE21 :
    curvature polyDeriv polyDeriv polyE12 polyE21 = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [curvature, matrixDer, polyDeriv, polyE12, polyE21,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem curvature_polyE12_polyE21_ne_zero :
    curvature polyDeriv polyDeriv polyE12 polyE21 ≠ 0 := by
  rw [curvature_polyE12_polyE21]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) => M 0 0) h
  norm_num at h00

/-- Diagonal higher-rank Chern coefficients obtained from a family of positive
Hermitian line metrics in a holomorphic product frame. -/
noncomputable def diagonalChernCoeff {r : ℕ} (h : Fin r → ℂ → ℝ) : Fin r → Fin r → ℂ → ℂ :=
  fun i j => if i = j then chernCoeff (h i) else 0

@[simp] theorem matrixAt_diagonalChernCoeff {r : ℕ} (h : Fin r → ℂ → ℝ) (z : ℂ) :
    matrixAt (diagonalChernCoeff h) z =
      Matrix.diagonal (fun i => chernCoeff (h i) z) := by
  ext i j
  by_cases hij : i = j <;> simp [matrixAt, diagonalChernCoeff, Matrix.diagonal, hij]

/-- The diagonal logarithmic metrics `|z|^{-2a_i}` have Chern coefficient with
 diagonal entries `a_i/z`, extending `chernCoeff_rankOneMetric` to rank `r`. -/
theorem matrixAt_diagonalChernCoeff_rankOneMetric {r : ℕ} (a : Fin r → ℝ)
    {z : ℂ} (hz : z ≠ 0) :
    matrixAt (diagonalChernCoeff (fun i => rankOneMetric (a i))) z =
      Matrix.diagonal (fun i => (a i : ℂ) / z) := by
  rw [matrixAt_diagonalChernCoeff]
  congr 1
  funext i
  exact chernCoeff_rankOneMetric hz

/-- Constant diagonal metrics give the flat diagonal Chern connection. -/
@[simp] theorem matrixAt_diagonalChernCoeff_const {r : ℕ} (c : Fin r → ℝ) (z : ℂ) :
    matrixAt (diagonalChernCoeff (fun i _ => c i)) z = 0 := by
  simp [Matrix.diagonal_zero]

/-- A non-vacuous rank-two diagonal Chern coefficient at `z = 1`. -/
example :
    matrixAt (diagonalChernCoeff (fun i => rankOneMetric (![1, 2] i))) 1 =
      Matrix.diagonal ![(1 : ℂ), 2] := by
  rw [matrixAt_diagonalChernCoeff_rankOneMetric _ (by norm_num : (1 : ℂ) ≠ 0)]
  congr 1
  funext i
  fin_cases i <;> norm_num

end Mochizuki

namespace Mochizuki

/-- Derivative of a vector of holomorphic functions in a chart. -/
noncomputable def vectorDeriv {r : ℕ} (s : Fin r → ℂ → ℂ) (z : ℂ) : Fin r → ℂ :=
  fun i => deriv (s i) z

/-- The higher-rank chart Leibniz operator for `∇ = d - Ω`. -/
noncomputable def chartConnection {r : ℕ} (Ω : Fin r → Fin r → ℂ → ℂ)
    (s : Fin r → ℂ → ℂ) (z : ℂ) : Fin r → ℂ :=
  vectorDeriv s z - (matrixAt Ω z).mulVec (fun i => s i z)

/-- Apply a holomorphic frame change to vector-valued chart sections. -/
def applyFrameChange {r : ℕ} {U : Set ℂ} (T : MatrixFrameChange r U)
    (s : Fin r → ℂ → ℂ) : Fin r → ℂ → ℂ :=
  fun i z => ((matrixAt T.G z).mulVec (fun j => s j z)) i

/-- Additivity of the chart connection on differentiable sections. -/
theorem chartConnection_add {r : ℕ} {Ω : Fin r → Fin r → ℂ → ℂ}
    {s t : Fin r → ℂ → ℂ} {z : ℂ}
    (hs : ∀ i, DifferentiableAt ℂ (s i) z)
    (ht : ∀ i, DifferentiableAt ℂ (t i) z) :
    chartConnection Ω (fun i w => s i w + t i w) z =
      chartConnection Ω s z + chartConnection Ω t z := by
  unfold chartConnection
  have hvec : (fun i => s i z + t i z) = (fun i => s i z) + (fun i => t i z) := rfl
  rw [hvec, Matrix.mulVec_add]
  ext i
  simp only [vectorDeriv, Pi.sub_apply, Pi.add_apply]
  rw [deriv_fun_add (hs i) (ht i)]
  ring

/-- The full Leibniz rule for multiplication by a holomorphic scalar. -/
theorem chartConnection_mul {r : ℕ} {Ω : Fin r → Fin r → ℂ → ℂ}
    {φ : ℂ → ℂ} {s : Fin r → ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℂ φ z) (hs : ∀ i, DifferentiableAt ℂ (s i) z) :
    chartConnection Ω (fun i w => φ w * s i w) z =
      deriv φ z • (fun i => s i z) + φ z • chartConnection Ω s z := by
  unfold chartConnection
  have hvec : (fun i => φ z * s i z) = φ z • (fun i => s i z) := rfl
  rw [hvec, Matrix.mulVec_smul]
  ext i
  simp only [vectorDeriv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    smul_sub]
  rw [deriv_fun_mul hφ (hs i)]
  ring

@[simp] theorem chartConnection_zero {r : ℕ} (s : Fin r → ℂ → ℂ) (z : ℂ) :
    chartConnection (0 : Fin r → Fin r → ℂ → ℂ) s z = vectorDeriv s z := by
  ext i
  simp [chartConnection, matrixAt, Matrix.mulVec, dotProduct]

/-- The explicit holomorphic unipotent frame change on the whole complex
chart.  Its inverse is `[[1,-z],[0,1]]`. -/
noncomputable def unipotentHolomorphic : MatrixFrameChange 2 (Set.univ : Set ℂ) where
  G := !![(fun _ : ℂ => (1 : ℂ)), (fun z : ℂ => z);
    (fun _ : ℂ => (0 : ℂ)), (fun _ : ℂ => (1 : ℂ))]
  Ginv := !![(fun _ : ℂ => (1 : ℂ)), (fun z : ℂ => -z);
    (fun _ : ℂ => (0 : ℂ)), (fun _ : ℂ => (1 : ℂ))]
  holo_G := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
    exact differentiable_id.differentiableOn
  holo_Ginv := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
    exact DifferentiableOn.neg differentiable_id.differentiableOn
  left_inv := by
    intro z hz
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixAt, Matrix.mul_apply, Fin.sum_univ_two]
  right_inv := by
    intro z hz
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixAt, Matrix.mul_apply, Fin.sum_univ_two]

/-- Constant matrix entries for the transformed connection `E₁₂`. -/
def analyticE12 : Fin 2 → Fin 2 → ℂ → ℂ :=
  !![(fun _ : ℂ => (0 : ℂ)), (fun _ : ℂ => (1 : ℂ));
    (fun _ : ℂ => (0 : ℂ)), (fun _ : ℂ => (0 : ℂ))]

@[simp] theorem applyUnipotentHolomorphic_zero (s : Fin 2 → ℂ → ℂ) (z : ℂ) :
    applyFrameChange unipotentHolomorphic s 0 z = s 0 z + z * s 1 z := by
  simp [applyFrameChange, unipotentHolomorphic, matrixAt, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

@[simp] theorem applyUnipotentHolomorphic_one (s : Fin 2 → ℂ → ℂ) (z : ℂ) :
    applyFrameChange unipotentHolomorphic s 1 z = s 1 z := by
  simp [applyFrameChange, unipotentHolomorphic, matrixAt, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

@[simp] theorem chartConnection_analyticE12_zero (s : Fin 2 → ℂ → ℂ) (z : ℂ) :
    chartConnection analyticE12 s z 0 = deriv (s 0) z - s 1 z := by
  simp [chartConnection, vectorDeriv, analyticE12, matrixAt, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

@[simp] theorem chartConnection_analyticE12_one (s : Fin 2 → ℂ → ℂ) (z : ℂ) :
    chartConnection analyticE12 s z 1 = deriv (s 1) z := by
  simp [chartConnection, vectorDeriv, analyticE12, matrixAt, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

@[simp] theorem unipotentHolomorphic_mulVec_zero (v : Fin 2 → ℂ) (z : ℂ) :
    (matrixAt unipotentHolomorphic.G z).mulVec v 0 = v 0 + z * v 1 := by
  simp [unipotentHolomorphic, matrixAt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem unipotentHolomorphic_mulVec_one (v : Fin 2 → ℂ) (z : ℂ) :
    (matrixAt unipotentHolomorphic.G z).mulVec v 1 = v 1 := by
  simp [unipotentHolomorphic, matrixAt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Analytic overlap/gauge check.**  The explicit coefficient `E₁₂` is
exactly the transform of zero by `[[1,z],[0,1]]`: on every differentiable
section, the transformed operator equals the frame change applied to the
original flat operator. -/
theorem chartConnection_unipotentHolomorphic_gauge
    (s : Fin 2 → ℂ → ℂ) (z : ℂ) (hs : ∀ i, DifferentiableAt ℂ (s i) z) :
    chartConnection analyticE12 (applyFrameChange unipotentHolomorphic s) z =
      (matrixAt unipotentHolomorphic.G z).mulVec (chartConnection 0 s z) := by
  have h0 : applyFrameChange unipotentHolomorphic s 0 =
      (fun w => s 0 w + w * s 1 w) := by
    funext w
    exact applyUnipotentHolomorphic_zero s w
  have h1 : applyFrameChange unipotentHolomorphic s 1 = s 1 := by
    funext w
    exact applyUnipotentHolomorphic_one s w
  ext i
  fin_cases i
  · change chartConnection analyticE12 (applyFrameChange unipotentHolomorphic s) z 0 =
      (matrixAt unipotentHolomorphic.G z).mulVec (chartConnection 0 s z) 0
    rw [chartConnection_analyticE12_zero, chartConnection_zero]
    simp only [applyUnipotentHolomorphic_one,
      unipotentHolomorphic_mulVec_zero, vectorDeriv]
    have hs01 : DifferentiableAt ℂ (fun w => w * s 1 w) z :=
      differentiableAt_id.mul (hs 1)
    have hmul : deriv (fun w => w * s 1 w) z = s 1 z + z * deriv (s 1) z := by
      simpa using (deriv_fun_mul (c := fun w : ℂ => w) (d := s 1)
        differentiableAt_id (hs 1))
    rw [h0, deriv_fun_add (hs 0) hs01, hmul]
    ring
  · change chartConnection analyticE12 (applyFrameChange unipotentHolomorphic s) z 1 =
      (matrixAt unipotentHolomorphic.G z).mulVec (chartConnection 0 s z) 1
    rw [chartConnection_analyticE12_one, chartConnection_zero, h1]
    simp [vectorDeriv]

/-- The analytic transformed coefficient is nonzero at every point. -/
example (z : ℂ) : matrixAt analyticE12 z 0 1 = 1 := by
  simp [analyticE12, matrixAt]

/-- The existing holomorphic frame change really does evaluate to the same
unipotent matrix used in the algebraic gauge calculation. -/
example (z : ℂ) : (unipotentHolomorphic.gaugeAt (Set.mem_univ z)).G 0 1 = z := by
  simp [MatrixFrameChange.gaugeAt, unipotentHolomorphic, matrixAt]

end Mochizuki
