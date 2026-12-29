module

public import Mochizuki.Parabolic.ChernData
public import Mochizuki.Parabolic.ChernLaws
public import Mochizuki.Parabolic.FlagChernDatum
public import Mathlib.Data.Matrix.Basic

/-!
# Explicit finite cohomology models for complex surfaces

This module supplies genuine graded-ring models of the real cohomology of two
compact complex surfaces, and instantiates the repository's parabolic Chern
arithmetic on them.

* **Projective plane `ℙ²`**: the truncated polynomial ring `ℝ[h]/(h³)` is
  represented on the graded carrier `Fin 3 → ℝ` (degrees `0,2,4`).  The
  degree-two part `H²(ℙ²;ℝ)` and degree-four part `H⁴(ℙ²;ℝ)` are the
  one-dimensional coefficient spaces of `h` and `h²`, with `h² ≠ 0` and
  `h³ = 0`.  The hyperplane class satisfies `h · h = [pt]` and evaluation on
  the fundamental class is normalized by `∫ h² = 1`.

* **Quadric surface `ℙ¹ × ℙ¹`**: the ring `ℝ[x,y]/(x²,y²)` is represented
  on `Matrix (Fin 2) (Fin 2) ℝ` with basis `1, x, y, xy`.  Its degree-two
  part has dimension two, `H²(ℙ¹×ℙ¹;ℝ) = ℝ x ⊕ ℝ y`, with
  `x² = y² = 0` (disjoint parallel divisors) and `x · y = [pt]` (a
  transverse intersection).  The intersection form `(a,b) · (c,d) = ad + bc`
  is nondegenerate with matrix `[[0,1],[1,0]]`.

Both models are honest commutative associative graded algebras, not merely
arbitrary real carriers: the ring laws, grading, truncation and Poincaré
duality (nondegeneracy of the intersection form) are proved below.  They
instantiate both `ChernData.CohomologyArithmeticInterface` and
`ChernLaws.Datum` with all `ChernLaws.Laws` fields discharged.  Finally,
actual two-step fibre flags on `ℂ` are fed through `flagChernDatum` and their
graded/double-graded ranks are evaluated in the `ℙ²` cohomology model.

The numerical line-bundle, direct-sum, rank-one `B = C²/2`, twist-invariance
and nonzero-evaluation regressions are then proved in these models.

**Scope and source correspondence.**  This is a finite cohomology-ring layer.
It does not construct `ℙ²` or `ℙ¹×ℙ¹` as complex manifolds, nor prove a
Chern–Weil comparison from a connection.  The correspondence is the standard
one: `H*(ℙ²;ℝ) ≅ ℝ[h]/(h³)` with `∫ h² = 1`, `H*(ℙ¹×ℙ¹;ℝ) ≅
ℝ[x,y]/(x²,y²)` with `∫ xy = 1`; for a line bundle `O(m)` on `ℙ²`,
`c₁ = m h` and `ch₂ = m² h² / 2`, while for `O(p,q)` on `ℙ¹×ℙ¹`,
`c₁ = p x + q y` and `ch₂ = p q · xy`.
-/

@[expose] public section

open scoped BigOperators
open Matrix

namespace Mochizuki
namespace Parabolic
namespace ExplicitCohomology

/-! ## A bundled surface cohomology model -/

/-- A finite-dimensional surface cohomology model in degrees two and four:
a commutative cup product, a degree-four evaluation normalized on a
fundamental class `[pt]`, and nondegeneracy of the intersection form
(`x = 0` if `∫ x · y = 0` for all `y`). -/
structure SurfaceCohomologyModel (H2 H4 : Type*) [AddCommGroup H2]
    [Module ℝ H2] [AddCommGroup H4] [Module ℝ H4] where
  cup : Cup H2 H4
  eval4 : Eval4 H4
  /-- The fundamental class `[pt] ∈ H⁴`. -/
  fundamental : H4
  /-- Evaluation on the fundamental class is normalized to `1`. -/
  eval_fundamental : eval4.eval fundamental = 1
  /-- Left nondegeneracy of the intersection pairing. -/
  nondegenerate_left : ∀ x : H2,
    (∀ y : H2, eval4.eval (cup.cup x y) = 0) → x = 0

namespace SurfaceCohomologyModel

variable {H2 H4 : Type*} [AddCommGroup H2] [Module ℝ H2]
  [AddCommGroup H4] [Module ℝ H4]

/-- The intersection pairing `H² × H² → ℝ`, `(x,y) ↦ ∫_X x · y`. -/
noncomputable def intersectionPairing (M : SurfaceCohomologyModel H2 H4) :
    H2 →ₗ[ℝ] H2 →ₗ[ℝ] ℝ where
  toFun x := M.eval4.eval.comp (M.cup.cup x)
  map_add' x y := by
    ext z
    simp [map_add]
  map_smul' r x := by
    ext z
    simp [map_smul]

@[simp] theorem intersectionPairing_apply (M : SurfaceCohomologyModel H2 H4)
    (x y : H2) :
    M.intersectionPairing x y = M.eval4.eval (M.cup.cup x y) := rfl

/-- Symmetry of the intersection pairing. -/
theorem intersectionPairing_comm (M : SurfaceCohomologyModel H2 H4) (x y : H2) :
    M.intersectionPairing x y = M.intersectionPairing y x := by
  simp [M.cup.comm x y]

/-- Right nondegeneracy follows from left nondegeneracy and symmetry. -/
theorem nondegenerate_right (M : SurfaceCohomologyModel H2 H4) :
    ∀ y : H2, (∀ x : H2, M.eval4.eval (M.cup.cup x y) = 0) → y = 0 := by
  intro y hy
  apply M.nondegenerate_left y
  intro x
  rw [M.cup.comm y x]
  exact hy x

/-- The intersection pairing is nondegenerate on both sides. -/
theorem nondegenerate (M : SurfaceCohomologyModel H2 H4) :
    (∀ x : H2, (∀ y : H2, M.intersectionPairing x y = 0) → x = 0) ∧
      (∀ y : H2, (∀ x : H2, M.intersectionPairing x y = 0) → y = 0) :=
  ⟨M.nondegenerate_left, M.nondegenerate_right⟩

end SurfaceCohomologyModel

/-! ## The projective plane graded ring `ℝ[h]/(h³)` -/

/-- Homogeneous components of degrees `0, 2, 4` in `ℝ[h]/(h³)`. -/
abbrev P2Graded := Fin 3 → ℝ

/-- Multiplication in the truncated polynomial ring `ℝ[h]/(h³)`. -/
def p2Mul (a b : P2Graded) : P2Graded :=
  ![
    a (0 : Fin 3) * b (0 : Fin 3),
    a (0 : Fin 3) * b (1 : Fin 3) + a (1 : Fin 3) * b (0 : Fin 3),
    a (0 : Fin 3) * b (2 : Fin 3) + a (1 : Fin 3) * b (1 : Fin 3) +
      a (2 : Fin 3) * b (0 : Fin 3)
  ]

/-- The multiplicative unit `1 ∈ ℝ[h]/(h³)`. -/
def p2One : P2Graded := ![1, 0, 0]

/-- The homogeneous element `a h` of degree two. -/
def p2OfH2 (a : ℝ) : P2Graded := ![0, a, 0]

/-- The homogeneous element `b h²` of degree four. -/
def p2OfH4 (b : ℝ) : P2Graded := ![0, 0, b]

theorem p2Mul_comm (a b : P2Graded) : p2Mul a b = p2Mul b a := by
  ext k
  fin_cases k <;> simp [p2Mul] <;> ring

theorem p2Mul_assoc (a b c : P2Graded) :
    p2Mul (p2Mul a b) c = p2Mul a (p2Mul b c) := by
  ext k
  fin_cases k <;> simp [p2Mul] <;> ring

theorem p2Mul_add_left (a b c : P2Graded) :
    p2Mul (a + b) c = p2Mul a c + p2Mul b c := by
  ext k
  fin_cases k <;> simp [p2Mul] <;> ring

theorem p2Mul_add_right (a b c : P2Graded) :
    p2Mul a (b + c) = p2Mul a b + p2Mul a c := by
  ext k
  fin_cases k <;> simp [p2Mul] <;> ring

theorem p2Mul_zero_left (a : P2Graded) : p2Mul 0 a = 0 := by
  ext k
  fin_cases k <;> simp [p2Mul]

theorem p2Mul_zero_right (a : P2Graded) : p2Mul a 0 = 0 := by
  ext k
  fin_cases k <;> simp [p2Mul]

theorem p2Mul_one (a : P2Graded) : p2Mul a p2One = a := by
  ext k
  fin_cases k <;> simp [p2Mul, p2One]

theorem p2One_mul (a : P2Graded) : p2Mul p2One a = a := by
  rw [p2Mul_comm, p2Mul_one]

/-- Degree-two times degree-two lands in the degree-four line, giving the
ring product `H² × H² → H⁴`. -/
theorem p2OfH2_mul (a b : ℝ) :
    p2Mul (p2OfH2 a) (p2OfH2 b) = p2OfH4 (a * b) := by
  ext k
  fin_cases k <;> simp [p2Mul, p2OfH2, p2OfH4]

/-- Degree-six terms vanish: `h · h² = 0`. -/
theorem p2OfH2_mul_H4 (a b : ℝ) :
    p2Mul (p2OfH2 a) (p2OfH4 b) = 0 := by
  ext k
  fin_cases k <;> simp [p2Mul, p2OfH2, p2OfH4]

/-- Degree-eight terms vanish: `h² · h² = 0`. -/
theorem p2OfH4_mul_H4 (a b : ℝ) :
    p2Mul (p2OfH4 a) (p2OfH4 b) = 0 := by
  ext k
  fin_cases k <;> simp [p2Mul, p2OfH4]

/-- The hyperplane-class square in `H⁴(ℙ²)`. -/
theorem p2H_sq : p2Mul (p2OfH2 1) (p2OfH2 1) = p2OfH4 1 := by
  simpa using p2OfH2_mul (1 : ℝ) 1

/-- The fundamental truncated relation `h³ = 0`. -/
theorem p2H_cube_eq_zero :
    p2Mul (p2Mul (p2OfH2 1) (p2OfH2 1)) (p2OfH2 1) = 0 := by
  rw [p2H_sq, p2Mul_comm, p2OfH2_mul_H4]

theorem p2OfH2_injective : Function.Injective p2OfH2 := by
  intro a b h
  have := congrFun h (1 : Fin 3)
  simpa [p2OfH2] using this

theorem p2OfH4_injective : Function.Injective p2OfH4 := by
  intro a b h
  have := congrFun h (2 : Fin 3)
  simpa [p2OfH4] using this

/-! ### `H²` and `H⁴` of `ℙ²` and its cup product -/

/-- Degree-two real cohomology `H²(ℙ²;ℝ)`, the coefficient of `h`. -/
abbrev P2H2 := ℝ

/-- Degree-four real cohomology `H⁴(ℙ²;ℝ)`, the coefficient of `h²`. -/
abbrev P2H4 := ℝ

/-- Cup product on `ℙ²`: multiplication of coefficients. -/
noncomputable def p2Cup : Cup P2H2 P2H4 where
  cup :=
    { toFun := fun x =>
        { toFun := fun y : ℝ => x * y
          map_add' := by intro y z; simp [mul_add]
          map_smul' := by intro r y; simp; ring }
      map_add' := by
        intro x z
        apply LinearMap.ext
        intro y
        simp
        ring
      map_smul' := by
        intro r x
        apply LinearMap.ext
        intro y
        simp
        ring }
  comm := by intro x y; simp [mul_comm]

/-- Evaluation against the fundamental class `[pt] = h²`, normalized by
`∫ h² = 1`. -/
noncomputable def p2Eval4 : Eval4 P2H4 where
  eval := LinearMap.id

/-- The projective-plane cohomology model. -/
noncomputable def p2Model : SurfaceCohomologyModel P2H2 P2H4 where
  cup := p2Cup
  eval4 := p2Eval4
  fundamental := 1
  eval_fundamental := rfl
  nondegenerate_left := by
    intro x hx
    have h1 := hx 1
    simpa [p2Cup, p2Eval4] using h1

@[simp] theorem p2Cup_apply (x y : P2H2) : p2Cup.cup x y = x * y := rfl

@[simp] theorem p2Eval4_apply (x : P2H4) : p2Eval4.eval x = x := rfl

/-- The cup product agrees with the graded truncated polynomial product: the
embedding of `H² * H²` into `ℝ[h]/(h³)` is `p2Mul`. -/
theorem p2OfH4_cup (x y : P2H2) :
    p2OfH4 (p2Cup.cup x y) = p2Mul (p2OfH2 x) (p2OfH2 y) := by
  rw [p2Cup_apply, p2OfH2_mul]

/-- `h · h = [pt]` in the cohomology degrees. -/
theorem p2_h_sq_eq_fundamental :
    p2Cup.cup 1 1 = p2Model.fundamental := by
  simp [p2Model, p2Cup]

/-- The normalized fundamental-class evaluation. -/
theorem p2Eval4_fundamental : p2Eval4.eval p2Model.fundamental = 1 :=
  p2Model.eval_fundamental

/-- Nondegeneracy of the intersection form on `ℙ²`: the `1 × 1` matrix is
`[1]`. -/
theorem p2_intersection_nondegenerate :
    (∀ x : P2H2, (∀ y : P2H2, p2Model.intersectionPairing x y = 0) → x = 0) ∧
      (∀ y : P2H2, (∀ x : P2H2, p2Model.intersectionPairing x y = 0) → y = 0) :=
  p2Model.nondegenerate

/-- The intersection matrix of `ℙ²` in the hyperplane basis. -/
def p2IntersectionMatrix : Matrix (Fin 1) (Fin 1) ℝ := !![1]

theorem p2IntersectionMatrix_apply (i j : Fin 1) :
    p2IntersectionMatrix i j =
      p2Model.intersectionPairing 1 1 := by
  fin_cases i
  fin_cases j
  simp [p2IntersectionMatrix, p2Model, p2Cup, p2Eval4]

/-- The intersection matrix of `ℙ²` is `[1]`, with determinant `1 ≠ 0`. -/
theorem p2IntersectionMatrix_det : Matrix.det p2IntersectionMatrix = 1 := by
  simp [p2IntersectionMatrix]

theorem p2IntersectionMatrix_det_ne_zero :
    Matrix.det p2IntersectionMatrix ≠ 0 := by
  rw [p2IntersectionMatrix_det]
  norm_num

/-! ## The quadric surface graded ring `ℝ[x,y]/(x²,y²)` -/

/-- The graded ring `ℝ[x,y]/(x²,y²)` of `ℙ¹ × ℙ¹`, indexed by bidegree
`(i,j) ∈ {0,1}²`; $(i,j)$ represents $x^i y^j$. -/
abbrev QuadricGraded := Matrix (Fin 2) (Fin 2) ℝ

/-- Multiplication in `ℝ[x,y]/(x²,y²)`. -/
def quadricMul (a b : QuadricGraded) : QuadricGraded :=
  !![a 0 0 * b 0 0,
     a 0 0 * b 0 1 + a 0 1 * b 0 0;
     a 0 0 * b 1 0 + a 1 0 * b 0 0,
     a 0 0 * b 1 1 + a 0 1 * b 1 0 + a 1 0 * b 0 1 + a 1 1 * b 0 0]

/-- The unit `1 ∈ ℝ[x,y]/(x²,y²)`. -/
def quadricOne : QuadricGraded := !![1, 0; 0, 0]

/-- The divisor class `x ∈ H²(ℙ¹×ℙ¹)`. -/
def quadricX : QuadricGraded := !![0, 1; 0, 0]

/-- The divisor class `y ∈ H²(ℙ¹×ℙ¹)`. -/
def quadricY : QuadricGraded := !![0, 0; 1, 0]

/-- The fundamental class `xy ∈ H⁴(ℙ¹×ℙ¹)`. -/
def quadricXY : QuadricGraded := !![0, 0; 0, 1]

/-- The degree-two embedding `a x + b y ↦ a [x] + b [y]`. -/
def quadricOfH2 (z : Fin 2 → ℝ) : QuadricGraded :=
  !![0, z 0; z 1, 0]

/-- The degree-four embedding `c xy`. -/
def quadricOfH4 (c : ℝ) : QuadricGraded := !![0, 0; 0, c]

theorem quadricMul_comm (a b : QuadricGraded) : quadricMul a b = quadricMul b a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul] <;> ring

theorem quadricMul_assoc (a b c : QuadricGraded) :
    quadricMul (quadricMul a b) c = quadricMul a (quadricMul b c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul] <;> ring

theorem quadricMul_add_left (a b c : QuadricGraded) :
    quadricMul (a + b) c = quadricMul a c + quadricMul b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul] <;> ring

theorem quadricMul_add_right (a b c : QuadricGraded) :
    quadricMul a (b + c) = quadricMul a b + quadricMul a c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul] <;> ring

theorem quadricMul_zero_left (a : QuadricGraded) : quadricMul 0 a = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul]

theorem quadricMul_zero_right (a : QuadricGraded) : quadricMul a 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul]

theorem quadricOne_mul (a : QuadricGraded) : quadricMul quadricOne a = a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul, quadricOne]

theorem quadricMul_one (a : QuadricGraded) : quadricMul a quadricOne = a := by
  rw [quadricMul_comm, quadricOne_mul]

/-- The parallel-divisor relation `x² = 0` in `H⁴(ℙ¹×ℙ¹)`. -/
theorem quadricX_sq : quadricMul quadricX quadricX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul, quadricX]

/-- The parallel-divisor relation `y² = 0` in `H⁴(ℙ¹×ℙ¹)`. -/
theorem quadricY_sq : quadricMul quadricY quadricY = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul, quadricY]

/-- The transverse intersection `x · y = xy`. -/
theorem quadricX_mul_Y : quadricMul quadricX quadricY = quadricXY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul, quadricX, quadricY, quadricXY]

/-- Graded product of two degree-two classes in `ℝ[x,y]/(x²,y²)`. -/
theorem quadricOfH2_mul (z w : Fin 2 → ℝ) :
    quadricMul (quadricOfH2 z) (quadricOfH2 w) =
      quadricOfH4 (z 0 * w 1 + z 1 * w 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul, quadricOfH2, quadricOfH4]

/-- Degree-six terms vanish in `ℝ[x,y]/(x²,y²)`. -/
theorem quadricOfH2_mul_H4 (z : Fin 2 → ℝ) (c : ℝ) :
    quadricMul (quadricOfH2 z) (quadricOfH4 c) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul, quadricOfH2, quadricOfH4]

/-- Degree-eight terms vanish in `ℝ[x,y]/(x²,y²)`. -/
theorem quadricOfH4_mul_H4 (c d : ℝ) :
    quadricMul (quadricOfH4 c) (quadricOfH4 d) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadricMul, quadricOfH4]

/-! ### `H²` and `H⁴` of `ℙ¹ × ℙ¹` and its cup product -/

/-- Degree-two real cohomology `H²(ℙ¹×ℙ¹;ℝ)`, coefficients of `(x,y)`. -/
abbrev QuadricH2 := Fin 2 → ℝ

/-- Degree-four real cohomology `H⁴(ℙ¹×ℙ¹;ℝ)`, coefficient of `xy`. -/
abbrev QuadricH4 := ℝ

/-- Basis vector `x = (1,0)` in `H²(ℙ¹×ℙ¹)`. -/
def quadricBasisX : QuadricH2 := ![1, 0]

/-- Basis vector `y = (0,1)` in `H²(ℙ¹×ℙ¹)`. -/
def quadricBasisY : QuadricH2 := ![0, 1]

/-- The intersection-form cup product `(a,b) · (c,d) = a d + b c` on
`ℙ¹ × ℙ¹`. -/
noncomputable def quadricCup : Cup QuadricH2 QuadricH4 where
  cup :=
    { toFun := fun z =>
        { toFun := fun w => z 0 * w 1 + z 1 * w 0
          map_add' := by intro w u; simp; ring
          map_smul' := by intro r w; simp; ring }
      map_add' := by
        intro z z'
        apply LinearMap.ext
        intro w
        simp
        ring
      map_smul' := by
        intro r z
        apply LinearMap.ext
        intro w
        simp
        ring }
  comm := by
    intro z w
    simp
    ring

/-- Evaluation against the fundamental class `[pt] = xy`, normalized by
`∫ xy = 1`. -/
noncomputable def quadricEval4 : Eval4 QuadricH4 where
  eval := LinearMap.id

/-- The quadric-surface cohomology model. -/
noncomputable def quadricModel : SurfaceCohomologyModel QuadricH2 QuadricH4 where
  cup := quadricCup
  eval4 := quadricEval4
  fundamental := 1
  eval_fundamental := rfl
  nondegenerate_left := by
    intro z hz
    funext i
    fin_cases i
    · have h0 := hz quadricBasisY
      simp [quadricCup, quadricEval4, quadricBasisY] at h0
      exact h0
    · have h1 := hz quadricBasisX
      simp [quadricCup, quadricEval4, quadricBasisX] at h1
      exact h1

@[simp] theorem quadricCup_apply (z w : QuadricH2) :
    quadricCup.cup z w = z 0 * w 1 + z 1 * w 0 := rfl

@[simp] theorem quadricEval4_apply (c : QuadricH4) : quadricEval4.eval c = c := rfl

/-- The graded product of degree-two classes agrees with the cup product. -/
theorem quadricOfH4_cup (z w : QuadricH2) :
    quadricOfH4 (quadricCup.cup z w) =
      quadricMul (quadricOfH2 z) (quadricOfH2 w) := by
  rw [quadricCup_apply, quadricOfH2_mul]

theorem quadric_X_sq : quadricCup.cup quadricBasisX quadricBasisX = 0 := by
  simp [quadricCup, quadricBasisX]

theorem quadric_Y_sq : quadricCup.cup quadricBasisY quadricBasisY = 0 := by
  simp [quadricCup, quadricBasisY]

theorem quadric_X_mul_Y :
    quadricCup.cup quadricBasisX quadricBasisY = quadricModel.fundamental := by
  simp [quadricCup, quadricBasisX, quadricBasisY, quadricModel, quadricEval4]

/-- Nondegeneracy of the intersection form on `ℙ¹ × ℙ¹`. -/
theorem quadric_intersection_nondegenerate :
    (∀ z : QuadricH2, (∀ w : QuadricH2, quadricModel.intersectionPairing z w = 0) → z = 0) ∧
      (∀ w : QuadricH2, (∀ z : QuadricH2, quadricModel.intersectionPairing z w = 0) → w = 0) :=
  quadricModel.nondegenerate

/-- The intersection matrix of `ℙ¹ × ℙ¹` in the basis `(x,y)`. -/
def quadricIntersectionMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem quadricIntersectionMatrix_00 :
    quadricIntersectionMatrix 0 0 =
      quadricModel.intersectionPairing quadricBasisX quadricBasisX := by
  simp [quadricIntersectionMatrix, quadricModel, quadricCup, quadricEval4,
    quadricBasisX]

theorem quadricIntersectionMatrix_01 :
    quadricIntersectionMatrix 0 1 =
      quadricModel.intersectionPairing quadricBasisX quadricBasisY := by
  simp [quadricIntersectionMatrix, quadricModel, quadricCup, quadricEval4,
    quadricBasisX, quadricBasisY]

theorem quadricIntersectionMatrix_10 :
    quadricIntersectionMatrix 1 0 =
      quadricModel.intersectionPairing quadricBasisY quadricBasisX := by
  simp [quadricIntersectionMatrix, quadricModel, quadricCup, quadricEval4,
    quadricBasisX, quadricBasisY]

theorem quadricIntersectionMatrix_11 :
    quadricIntersectionMatrix 1 1 =
      quadricModel.intersectionPairing quadricBasisY quadricBasisY := by
  simp [quadricIntersectionMatrix, quadricModel, quadricCup, quadricEval4,
    quadricBasisY]

/-- The intersection form of `ℙ¹ × ℙ¹` is the hyperbolic plane:
`det [[0,1],[1,0]] = -1 ≠ 0`. -/
theorem quadricIntersectionMatrix_det : Matrix.det quadricIntersectionMatrix = -1 := by
  simp [quadricIntersectionMatrix, Matrix.det_fin_two]

theorem quadricIntersectionMatrix_det_ne_zero :
    Matrix.det quadricIntersectionMatrix ≠ 0 := by
  rw [quadricIntersectionMatrix_det]
  norm_num

/-! ## Line bundle Chern classes and direct sums in the ring models -/

section LineBundles

/-! ### The projective plane -/

/-- First Chern class of the line bundle `O(m)` on `ℙ²`: `m h`. -/
noncomputable def p2LineC1 (m : ℤ) : P2H2 := (m : ℝ)

/-- Second Chern character of `O(m)` on `ℙ²`: `m² h² / 2`. -/
noncomputable def p2LineCh2 (m : ℤ) : P2H4 := ((m : ℝ) ^ 2) / 2

theorem p2LineCh2_eq_half_cup (m : ℤ) :
    p2LineCh2 m = (1 / 2 : ℝ) • p2Cup.cup (p2LineC1 m) (p2LineC1 m) := by
  simp [p2LineCh2, p2LineC1, p2Cup]
  ring

/-- Dualizing a line bundle negates its first Chern class. -/
theorem p2LineC1_dual (m : ℤ) : p2LineC1 (-m) = -p2LineC1 m := by
  simp [p2LineC1]

/-- The first Chern class is additive under tensor product. -/
theorem p2LineC1_tensor (m n : ℤ) :
    p2LineC1 (m + n) = p2LineC1 m + p2LineC1 n := by
  simp [p2LineC1, Int.cast_add]

/-- The first Chern class of the direct sum `O(m) ⊕ O(n)` on `ℙ²`. -/
noncomputable def p2SplitC1 (m n : ℤ) : P2H2 := p2LineC1 m + p2LineC1 n

/-- The second Chern class of `O(m) ⊕ O(n)` on `ℙ²`: `m n h²`. -/
noncomputable def p2SplitC2 (m n : ℤ) : P2H4 := p2Cup.cup (p2LineC1 m) (p2LineC1 n)

/-- The second Chern character of `O(m) ⊕ O(n)`: `(m² + n²) h² / 2`. -/
noncomputable def p2SplitCh2 (m n : ℤ) : P2H4 := p2LineCh2 m + p2LineCh2 n

/-- Direct-sum additivity of the second Chern character on `ℙ²`. -/
theorem p2SplitCh2_eq_add (m n : ℤ) :
    p2SplitCh2 m n = p2LineCh2 m + p2LineCh2 n := rfl

/-- The rank-two Whitney relation `ch₂ = (c₁² - 2 c₂)/2` for
`O(m) ⊕ O(n)` in the `ℙ²` model. -/
theorem p2SplitCh2_eq_half_c1_sq_sub_c2 (m n : ℤ) :
    p2SplitCh2 m n =
      (1 / 2 : ℝ) •
        (p2Cup.cup (p2SplitC1 m n) (p2SplitC1 m n) -
          (2 : ℝ) • p2SplitC2 m n) := by
  simp [p2SplitCh2, p2SplitC1, p2SplitC2, p2LineCh2, p2LineC1, p2Cup]
  ring

/-! ### The quadric surface -/

/-- First Chern class of `O(p,q)` on `ℙ¹×ℙ¹`: `p x + q y`. -/
noncomputable def quadricLineC1 (p q : ℤ) : QuadricH2 := ![(p : ℝ), (q : ℝ)]

/-- Second Chern character of `O(p,q)` on `ℙ¹×ℙ¹`: `p q · xy`. -/
noncomputable def quadricLineCh2 (p q : ℤ) : QuadricH4 := (p : ℝ) * (q : ℝ)

theorem quadricLineCh2_eq_half_cup (p q : ℤ) :
    quadricLineCh2 p q =
      (1 / 2 : ℝ) • quadricCup.cup (quadricLineC1 p q) (quadricLineC1 p q) := by
  simp [quadricLineCh2, quadricLineC1, quadricCup]
  ring

theorem quadricLineC1_dual (p q : ℤ) :
    quadricLineC1 (-p) (-q) = -quadricLineC1 p q := by
  funext i
  fin_cases i <;> simp [quadricLineC1]

theorem quadricLineC1_tensor (p q p' q' : ℤ) :
    quadricLineC1 (p + p') (q + q') =
      quadricLineC1 p q + quadricLineC1 p' q' := by
  funext i
  fin_cases i <;> simp [quadricLineC1, Int.cast_add]

/-- First Chern class of `O(p,q) ⊕ O(p',q')` on `ℙ¹×ℙ¹`. -/
noncomputable def quadricSplitC1 (p q p' q' : ℤ) : QuadricH2 :=
  quadricLineC1 p q + quadricLineC1 p' q'

/-- Second Chern class `c₁(L)c₁(M)` of `L ⊕ M` on `ℙ¹×ℙ¹`. -/
noncomputable def quadricSplitC2 (p q p' q' : ℤ) : QuadricH4 :=
  quadricCup.cup (quadricLineC1 p q) (quadricLineC1 p' q')

/-- Second Chern character of `O(p,q) ⊕ O(p',q')`. -/
noncomputable def quadricSplitCh2 (p q p' q' : ℤ) : QuadricH4 :=
  quadricLineCh2 p q + quadricLineCh2 p' q'

theorem quadricSplitCh2_eq_add (p q p' q' : ℤ) :
    quadricSplitCh2 p q p' q' = quadricLineCh2 p q + quadricLineCh2 p' q' := rfl

/-- The rank-two Whitney relation `ch₂ = (c₁² - 2 c₂)/2` on `ℙ¹×ℙ¹`,
including the mixed intersection terms between the two summands. -/
theorem quadricSplitCh2_eq_half_c1_sq_sub_c2 (p q p' q' : ℤ) :
    quadricSplitCh2 p q p' q' =
      (1 / 2 : ℝ) •
        (quadricCup.cup (quadricSplitC1 p q p' q') (quadricSplitC1 p q p' q') -
          (2 : ℝ) • quadricSplitC2 p q p' q') := by
  simp [quadricSplitCh2, quadricSplitC1, quadricSplitC2, quadricLineCh2,
    quadricLineC1, quadricCup]
  ring

end LineBundles

/-! ## Instantiating the `ChernData` cohomology arithmetic interface on `ℙ²` -/

section P2Interface

/-- The parabolic weight on component `i ∈ Fin 2`: `1/2` on `D₀` and `1/3`
on `D₁`. -/
noncomputable def lineWeight (i : Fin 2) : ℝ :=
  if i = 0 then (1 / 2 : ℝ) else (1 / 3 : ℝ)

/-- The finite weight sets on the two components. -/
noncomputable def lineWeights : Fin 2 → Finset ℝ := fun i => {lineWeight i}

/-- The rank-one parabolic line datum on `ℙ²` for the line bundle `O(m)`,
with two hyperplane components of classes `h` meeting in one point
`[pt] = h²`. -/
noncomputable def p2LineDatum (m : ℤ) :
    ChernDatum lineWeights (fun _ _ => Equiv.refl Unit) P2H2 P2H4 where
  r := fun _ _ => 1
  r2 := fun i j _ _ _ => if i = j then 0 else 1
  r2_swap := by
    intro i j z a b
    by_cases h : i = j
    · subst h
      simp
    · have h' : j ≠ i := fun hji => h hji.symm
      simp [h, h']
  c1E := (m : ℝ)
  ch2E := ((m : ℝ) ^ 2) / 2
  d := fun _ => 1
  gysin := fun _ _ => (m : ℝ)
  pairClass := fun _ _ _ => 1
  pairClass_swap := by intro i j z; rfl

/-- The `ℙ²` line datum realizes the bundled cohomology arithmetic
interface: the only intersection-product check is `h · h = [pt]`. -/
noncomputable def p2LineInterface (m : ℤ) :
    CohomologyArithmeticInterface lineWeights (fun _ _ => Equiv.refl Unit) P2H2 P2H4 where
  cup := p2Cup
  eval4 := p2Eval4
  datum := p2LineDatum m
  intersectionProduct := by
    intro i j hij
    unfold p2LineDatum
    fin_cases i <;> fin_cases j <;> simp_all [p2Cup]

theorem p2LineDatum_intersectionProduct (m : ℤ) :
    IntersectionProductLaw p2Cup (p2LineDatum m) :=
  CohomologyArithmeticInterface.intersectionProductLaw (p2LineInterface m)

/-- First parabolic Chern class of the `ℙ²` line: `(m - 1/2 - 1/3) h`. -/
theorem p2LineDatum_C (m : ℤ) :
    (p2LineDatum m).C = (m : ℝ) - (5 / 6 : ℝ) := by
  unfold ChernDatum.C p2LineDatum lineWeights lineWeight
  simp [Fin.sum_univ_two]
  norm_num

/-- Second parabolic Chern character of the `ℙ²` line:
`B = (m - 5/6)² h² / 2`, including both the diagonal and mixed terms. -/
theorem p2LineDatum_B (m : ℤ) :
    (p2LineDatum m).B p2Cup = ((m : ℝ) - (5 / 6 : ℝ)) ^ 2 / 2 := by
  unfold ChernDatum.B ChernDatum.orderedPairClassSum ChernDatum.pairInnerClass
    p2LineDatum lineWeights lineWeight
  simp [p2Cup, Fin.sum_univ_two]
  ring

/-- The `ℙ²` line satisfies the rank-one identity `B = C²/2`. -/
theorem p2LineDatum_B_eq_half_C_sq (m : ℤ) :
    (p2LineDatum m).B p2Cup =
      (1 / 2 : ℝ) • p2Cup.cup (p2LineDatum m).C (p2LineDatum m).C := by
  rw [p2LineDatum_B, p2LineDatum_C]
  simp [p2Cup]
  ring

theorem p2LineInterface_C (m : ℤ) :
    (p2LineInterface m).C = (m : ℝ) - (5 / 6 : ℝ) :=
  p2LineDatum_C m

theorem p2LineInterface_B (m : ℤ) :
    (p2LineInterface m).B = ((m : ℝ) - (5 / 6 : ℝ)) ^ 2 / 2 :=
  p2LineDatum_B m

theorem p2LineInterface_B_eq_half_C_sq (m : ℤ) :
    (p2LineInterface m).B =
      (1 / 2 : ℝ) • p2Cup.cup (p2LineInterface m).C (p2LineInterface m).C :=
  p2LineDatum_B_eq_half_C_sq m

/-- Evaluation of `B` on the fundamental class of `ℙ²`. -/
theorem p2LineInterface_evalB (m : ℤ) :
    (p2LineInterface m).evalB = ((m : ℝ) - (5 / 6 : ℝ)) ^ 2 / 2 := by
  unfold CohomologyArithmeticInterface.evalB CohomologyArithmeticInterface.B
  simp [p2LineInterface, p2Eval4, p2LineDatum_B]

/-- Parabolic degree `∫ C · h` on `ℙ²` against the hyperplane polarization. -/
theorem p2LineInterface_parabolicDegree (m : ℤ) :
    (p2LineInterface m).parabolicDegree 1 = (m : ℝ) - (5 / 6 : ℝ) := by
  show p2Eval4.eval (p2Cup.cup (p2LineDatum m).C 1) = (m : ℝ) - (5 / 6 : ℝ)
  rw [p2LineDatum_C]
  simp [p2Cup, p2Eval4]

/-- Concrete nonzero value for `O(1)`: `∫ B = 1/72`. -/
theorem p2LineInterface_evalB_one :
    (p2LineInterface 1).evalB = (1 / 72 : ℝ) := by
  rw [p2LineInterface_evalB]
  norm_num

/-- Concrete nonzero value for `O(2)`: `∫ B = 49/72`. -/
theorem p2LineInterface_evalB_two :
    (p2LineInterface 2).evalB = (49 / 72 : ℝ) := by
  rw [p2LineInterface_evalB]
  norm_num

/-- Direct sum of the `O(1)` and `O(2)` parabolic line data on `ℙ²`. -/
noncomputable def p2DirectSumDatum :
    ChernDatum lineWeights (fun _ _ => Equiv.refl Unit) P2H2 P2H4 :=
  ChernDatum.directSum (p2LineDatum 1) (p2LineDatum 2) (by rfl) (by rfl)

theorem p2_directSum_C : p2DirectSumDatum.C = (4 / 3 : ℝ) := by
  calc p2DirectSumDatum.C = (p2LineDatum 1).C + (p2LineDatum 2).C :=
        ChernDatum.C_directSum (p2LineDatum 1) (p2LineDatum 2) (by rfl) (by rfl)
    _ = (4 / 3 : ℝ) := by
        rw [p2LineDatum_C, p2LineDatum_C]
        norm_num

theorem p2_directSum_B :
    p2DirectSumDatum.B p2Cup = (25 / 36 : ℝ) := by
  calc p2DirectSumDatum.B p2Cup =
        (p2LineDatum 1).B p2Cup + (p2LineDatum 2).B p2Cup :=
        ChernDatum.B_directSum p2Cup (p2LineDatum 1) (p2LineDatum 2) (by rfl) (by rfl)
    _ = (25 / 36 : ℝ) := by
        rw [p2LineDatum_B, p2LineDatum_B]
        norm_num

end P2Interface

/-! ## Instantiating the `ChernData` cohomology arithmetic interface on `ℙ¹×ℙ¹` -/

section QuadricInterface

/-- The rank-one parabolic line datum on `ℙ¹×ℙ¹` for `O(p,q)`, with the two
transverse divisor components `D₀ = x` and `D₁ = y` meeting in `[pt] = xy`.
The Gysin classes are the intersection numbers `c₁(E)·Dᵢ`, namely `q` on
`D₀` and `p` on `D₁`. -/
noncomputable def quadricLineDatum (p q : ℤ) :
    ChernDatum lineWeights (fun _ _ => Equiv.refl Unit) QuadricH2 QuadricH4 where
  r := fun _ _ => 1
  r2 := fun i j _ _ _ => if i = j then 0 else 1
  r2_swap := by
    intro i j z a b
    by_cases h : i = j
    · subst h
      simp
    · have h' : j ≠ i := fun hji => h hji.symm
      simp [h, h']
  c1E := ![(p : ℝ), (q : ℝ)]
  ch2E := (p : ℝ) * (q : ℝ)
  d := fun i => if i = 0 then quadricBasisX else quadricBasisY
  gysin := fun i _ => if i = 0 then (q : ℝ) else (p : ℝ)
  pairClass := fun _ _ _ => 1
  pairClass_swap := by intro i j z; rfl

/-- The `ℙ¹×ℙ¹` line datum realizes the bundled cohomology arithmetic
interface: the transverse intersection `x · y = [pt]` is the only
intersection-product check. -/
noncomputable def quadricLineInterface (p q : ℤ) :
    CohomologyArithmeticInterface lineWeights (fun _ _ => Equiv.refl Unit) QuadricH2 QuadricH4 where
  cup := quadricCup
  eval4 := quadricEval4
  datum := quadricLineDatum p q
  intersectionProduct := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [quadricLineDatum, quadricCup, quadricBasisX, quadricBasisY]

theorem quadricLineDatum_intersectionProduct (p q : ℤ) :
    IntersectionProductLaw quadricCup (quadricLineDatum p q) :=
  CohomologyArithmeticInterface.intersectionProductLaw (quadricLineInterface p q)

/-- First parabolic Chern class of `O(p,q)` on `ℙ¹×ℙ¹`:
`(p - 1/2) x + (q - 1/3) y`. -/
theorem quadricLineDatum_C (p q : ℤ) :
    (quadricLineDatum p q).C =
      ![(p : ℝ) - (1 / 2 : ℝ), (q : ℝ) - (1 / 3 : ℝ)] := by
  funext k
  unfold ChernDatum.C quadricLineDatum lineWeights lineWeight
  fin_cases k <;> simp [Fin.sum_univ_two, quadricBasisX, quadricBasisY]

/-- Second parabolic Chern character of `O(p,q)` on `ℙ¹×ℙ¹`.
The diagonal `dᵢ²` terms vanish (`x² = y² = 0`), while the mixed pair term
`(1/2)(1/2·1/3 + 1/3·1/2) = 1/6` survives. -/
theorem quadricLineDatum_B (p q : ℤ) :
    (quadricLineDatum p q).B quadricCup =
      (p : ℝ) * (q : ℝ) - (q : ℝ) / 2 - (p : ℝ) / 3 + (1 / 6 : ℝ) := by
  unfold ChernDatum.B ChernDatum.orderedPairClassSum ChernDatum.pairInnerClass
    quadricLineDatum lineWeights lineWeight
  simp [quadricCup, Fin.sum_univ_two, quadricBasisX, quadricBasisY]
  ring

/-- The `ℙ¹×ℙ¹` line satisfies `B = C²/2`, including the mixed term
`-pq` cancellation coming from `x² = y² = 0` and `x·y = [pt]`. -/
theorem quadricLineDatum_B_eq_half_C_sq (p q : ℤ) :
    (quadricLineDatum p q).B quadricCup =
      (1 / 2 : ℝ) • quadricCup.cup (quadricLineDatum p q).C (quadricLineDatum p q).C := by
  rw [quadricLineDatum_B, quadricLineDatum_C]
  simp [quadricCup]
  ring

theorem quadricLineInterface_C (p q : ℤ) :
    (quadricLineInterface p q).C =
      ![(p : ℝ) - (1 / 2 : ℝ), (q : ℝ) - (1 / 3 : ℝ)] :=
  quadricLineDatum_C p q

theorem quadricLineInterface_B (p q : ℤ) :
    (quadricLineInterface p q).B =
      (p : ℝ) * (q : ℝ) - (q : ℝ) / 2 - (p : ℝ) / 3 + (1 / 6 : ℝ) :=
  quadricLineDatum_B p q

theorem quadricLineInterface_B_eq_half_C_sq (p q : ℤ) :
    (quadricLineInterface p q).B =
      (1 / 2 : ℝ) • quadricCup.cup (quadricLineInterface p q).C
        (quadricLineInterface p q).C :=
  quadricLineDatum_B_eq_half_C_sq p q

/-- Evaluation of `B` on the fundamental class of `ℙ¹×ℙ¹`. -/
theorem quadricLineInterface_evalB (p q : ℤ) :
    (quadricLineInterface p q).evalB =
      (p : ℝ) * (q : ℝ) - (q : ℝ) / 2 - (p : ℝ) / 3 + (1 / 6 : ℝ) := by
  unfold CohomologyArithmeticInterface.evalB CohomologyArithmeticInterface.B
  simp [quadricLineInterface, quadricEval4, quadricLineDatum_B]

/-- Parabolic degree against the ample polarization `x + y`. -/
theorem quadricLineInterface_parabolicDegree (p q : ℤ) :
    (quadricLineInterface p q).parabolicDegree
        (![(1 : ℝ), (1 : ℝ)] : QuadricH2) =
      ((p : ℝ) - (1 / 2 : ℝ)) + ((q : ℝ) - (1 / 3 : ℝ)) := by
  show quadricEval4.eval
    (quadricCup.cup (quadricLineDatum p q).C (![(1 : ℝ), (1 : ℝ)] : QuadricH2)) = _
  rw [quadricLineDatum_C]
  simp [quadricCup]

/-- Concrete `C` for `O(1,2)`: `(1/2) x + (5/3) y`. -/
theorem quadricLineInterface_C_12 :
    (quadricLineInterface 1 2).C = ![(1 / 2 : ℝ), (5 / 3 : ℝ)] := by
  rw [quadricLineInterface_C]
  norm_num

/-- Concrete nonzero `∫ B` for `O(1,2)`: `5/6`. -/
theorem quadricLineInterface_evalB_12 :
    (quadricLineInterface 1 2).evalB = (5 / 6 : ℝ) := by
  rw [quadricLineInterface_evalB]
  norm_num

/-- Concrete parabolic degree of `O(1,2)` against `x + y`: `13/6`. -/
theorem quadricLineInterface_parabolicDegree_12 :
    (quadricLineInterface 1 2).parabolicDegree
        (![(1 : ℝ), (1 : ℝ)] : QuadricH2) = (13 / 6 : ℝ) := by
  rw [quadricLineInterface_parabolicDegree]
  norm_num

/-- Direct sum of `O(1,0)` and `O(0,1)` on `ℙ¹×ℙ¹`; its first Chern class
is `(1/3) y`. -/
noncomputable def quadricDirectSumDatum :
    ChernDatum lineWeights (fun _ _ => Equiv.refl Unit) QuadricH2 QuadricH4 :=
  ChernDatum.directSum (quadricLineDatum 1 0) (quadricLineDatum 0 1) (by rfl) (by rfl)

theorem quadric_directSum_C :
    quadricDirectSumDatum.C = ![(0 : ℝ), (1 / 3 : ℝ)] := by
  calc quadricDirectSumDatum.C =
        (quadricLineDatum 1 0).C + (quadricLineDatum 0 1).C :=
        ChernDatum.C_directSum (quadricLineDatum 1 0) (quadricLineDatum 0 1) (by rfl) (by rfl)
    _ = ![(0 : ℝ), (1 / 3 : ℝ)] := by
        rw [quadricLineDatum_C, quadricLineDatum_C]
        funext k
        fin_cases k <;> simp <;> norm_num

theorem quadric_directSum_B :
    quadricDirectSumDatum.B quadricCup = (-1 / 2 : ℝ) := by
  calc quadricDirectSumDatum.B quadricCup =
        (quadricLineDatum 1 0).B quadricCup + (quadricLineDatum 0 1).B quadricCup :=
        ChernDatum.B_directSum quadricCup (quadricLineDatum 1 0) (quadricLineDatum 0 1)
          (by rfl) (by rfl)
    _ = (-1 / 2 : ℝ) := by
        rw [quadricLineDatum_B, quadricLineDatum_B]
        norm_num

end QuadricInterface

/-! ## Instantiating the `ChernLaws` typed datum and laws on `ℙ¹×ℙ¹` -/

section QuadricChernLaws

/-- Pair-stratum index for two divisor components: empty on the diagonal,
one point on each ordered distinct pair. -/
abbrev quadricPairS (i j : Fin 2) : Type := Fin (if i = j then 0 else 1)

instance quadricPairS_fintype (i j : Fin 2) : Fintype (quadricPairS i j) := by
  unfold quadricPairS
  infer_instance

instance quadricPairS_isEmpty (i : Fin 2) : IsEmpty (quadricPairS i i) := by
  have h : quadricPairS i i = Fin 0 := by simp [quadricPairS]
  rw [h]
  infer_instance

/-- Restriction of `H²(ℙ¹×ℙ¹)` to a divisor component: `D₀ = x` reads the
`y`-coefficient and `D₁ = y` reads the `x`-coefficient, so that
`x|_{D₀} = 0`, `y|_{D₀} = [pt]`, `x|_{D₁} = [pt]`, `y|_{D₁} = 0`. -/
def quadricPullback (i : Fin 2) : QuadricH2 →ₗ[ℝ] ℝ :=
  if i = 0 then
    { toFun := fun z => z 1
      map_add' := by intro z w; rfl
      map_smul' := by intro r z; rfl }
  else
    { toFun := fun z => z 0
      map_add' := by intro z w; rfl
      map_smul' := by intro r z; rfl }

/-- The `ChernLaws.Datum` on `ℙ¹×ℙ¹` for `O(p,q)`, with typed degree-two
class space `QuadricH2`, degree-four class space `QuadricH4`, and
component degree-two spaces `H²(ℙ¹) = ℝ`. -/
noncomputable def quadricLawsDatum (p q : ℤ) :
    ChernLaws.Datum (Fin 2) QuadricH2 QuadricH4 (fun _ => ℝ) (fun _ => Unit)
      quadricPairS where
  wt := fun i _ => lineWeight i
  rank := fun _ _ => 1
  doubleRank := fun i i' _ _ _ => if i = i' then 0 else 1
  rkE := 1
  c1 := ![(p : ℝ), (q : ℝ)]
  ch2 := (p : ℝ) * (q : ℝ)
  divisor := fun i => if i = 0 then quadricBasisX else quadricBasisY
  cup := quadricCup.cup
  gysin := fun _ => LinearMap.id
  pullback := quadricPullback
  c1G := fun i _ => quadricPullback i ![(p : ℝ), (q : ℝ)]
  stratumClass := fun _ _ _ => 1
  eval4 := LinearMap.id
  evalD := fun _ => LinearMap.id

/-- The `ChernLaws.Laws` fields are all discharged on the graded
`ℙ¹×ℙ¹` cohomology model: rank sums, double-rank marginals, Gysin
projection formula, intersection product, commutativity and evaluation
compatibility. -/
theorem quadricLawsDatum_laws (p q : ℤ) :
    ChernLaws.Laws (quadricLawsDatum p q) where
  rank_sum := by intro i; simp [quadricLawsDatum]
  margLeft := by
    intro i i' h z j
    simp [quadricLawsDatum, h]
  margRight := by
    intro i i' h z k
    simp [quadricLawsDatum, h]
  c1G_sum := by intro i; simp [quadricLawsDatum]
  cup_divisor_eq := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;>
      simp_all [quadricLawsDatum, quadricCup, quadricPairS, quadricBasisX,
        quadricBasisY]
  proj := by
    intro i z
    fin_cases i <;>
      simp [quadricLawsDatum, quadricPullback, quadricCup, quadricBasisX,
        quadricBasisY]
  cup_comm := by
    intro x y
    simp [quadricLawsDatum, quadricCup]
    ring
  eval_gysin := by intro i y; simp [quadricLawsDatum]

/-- First parabolic Chern class computed by `ChernLaws.Datum.parC` in the
`ℙ¹×ℙ¹` model: `(p - 1/2) x + (q - 1/3) y`. -/
theorem quadricLawsDatum_parC (p q : ℤ) :
    (quadricLawsDatum p q).parC =
      ![(p : ℝ) - (1 / 2 : ℝ), (q : ℝ) - (1 / 3 : ℝ)] := by
  funext k
  unfold ChernLaws.Datum.parC quadricLawsDatum lineWeight
  fin_cases k <;> simp [Fin.sum_univ_two, quadricBasisX, quadricBasisY]

/-- Second parabolic Chern character computed by `ChernLaws.Datum.parB` in
the `ℙ¹×ℙ¹` model. -/
theorem quadricLawsDatum_parB (p q : ℤ) :
    (quadricLawsDatum p q).parB =
      (p : ℝ) * (q : ℝ) - (q : ℝ) / 2 - (p : ℝ) / 3 + (1 / 6 : ℝ) := by
  unfold ChernLaws.Datum.parB ChernLaws.Datum.pairTerm quadricLawsDatum lineWeight
  simp [quadricCup, quadricPullback, quadricPairS, quadricBasisX, quadricBasisY]
  norm_num
  ring

/-- The general `ChernLaws` rank-one theorem `B = ½ C²` instantiated on the
concrete `ℙ¹×ℙ¹` model. -/
theorem quadricLawsDatum_rankOne_B_eq_half_C_sq (p q : ℤ) :
    (quadricLawsDatum p q).parB =
      (1 / 2 : ℝ) • (quadricLawsDatum p q).cup (quadricLawsDatum p q).parC
        (quadricLawsDatum p q).parC :=
  ChernLaws.parB_eq_half_cup_parC_parC_rankOne (quadricLawsDatum p q)
    (quadricLawsDatum_laws p q) (fun _ => ()) (fun _ _ => rfl) (fun _ => rfl)
    (by simp [quadricLawsDatum, quadricCup]; ring)
    (fun _ => rfl)

/-- Integral weight shifts accompanied by line-bundle twists preserve the
first parabolic Chern class on the `ℙ¹×ℙ¹` model. -/
theorem quadricLawsDatum_parC_shift (p q : ℤ) (m : Fin 2 → ℤ) :
    (ChernLaws.shiftData (quadricLawsDatum p q) m).parC =
      (quadricLawsDatum p q).parC :=
  ChernLaws.parC_shift (quadricLawsDatum p q) (quadricLawsDatum_laws p q) m

/-- Integral weight shifts accompanied by line-bundle twists preserve the
second parabolic Chern character on the `ℙ¹×ℙ¹` model. -/
theorem quadricLawsDatum_parB_shift (p q : ℤ) (m : Fin 2 → ℤ) :
    (ChernLaws.shiftData (quadricLawsDatum p q) m).parB =
      (quadricLawsDatum p q).parB :=
  ChernLaws.parB_shift (quadricLawsDatum p q) (quadricLawsDatum_laws p q) m

/-- Consequently the evaluated degree-four invariant is invariant under
integral weight shifts on `ℙ¹×ℙ¹`. -/
theorem quadricLawsDatum_evalB_shift (p q : ℤ) (m : Fin 2 → ℤ) :
    (ChernLaws.shiftData (quadricLawsDatum p q) m).evalB =
      (quadricLawsDatum p q).evalB :=
  ChernLaws.evalB_shift (quadricLawsDatum p q) (quadricLawsDatum_laws p q) m

/-- Concrete nonzero evaluation `∫ B = 5/6` for `O(1,2)` in the typed
`ChernLaws.Datum` model. -/
theorem quadricLawsDatum_evalB_12 :
    (quadricLawsDatum 1 2).evalB = (5 / 6 : ℝ) := by
  unfold ChernLaws.Datum.evalB
  rw [quadricLawsDatum_parB]
  simp [quadricLawsDatum]
  norm_num

end QuadricChernLaws

/-! ## Fibre flags to cohomology: instantiating `flagChernDatum` on `ℙ²` -/

section P2FlagBridge

/-- Rank-one two-step flag on the fibre `ℂ` with initial space `⊥` and jump
weight `1/2`. -/
noncomputable def p2FlagZero : Flag ℂ :=
  Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 / 2) (by norm_num)

/-- Rank-one two-step flag on the fibre `ℂ` with initial space `⊥` and jump
weight `1/3`. -/
noncomputable def p2FlagOne : Flag ℂ :=
  Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 / 3) (by norm_num)

/-- The two-component family of actual fibre flags. -/
noncomputable def p2FlagFamily : Fin 2 → Flag ℂ :=
  fun i => if i = 0 then p2FlagZero else p2FlagOne

theorem p2FlagZero_weightedRankSum (x : ℝ → P2H2) :
    p2FlagZero.weightedRankSum x = (1 / 2 : ℝ) • x (1 / 2) := by
  unfold p2FlagZero
  simpa using Flag.twoStep_bot_weightedRankSum_of_finrank_one (V := ℂ) (M := P2H2)
    (a := (1 / 2 : ℝ)) (by norm_num) x (Module.finrank_self ℂ)

theorem p2FlagOne_weightedRankSum (x : ℝ → P2H2) :
    p2FlagOne.weightedRankSum x = (1 / 3 : ℝ) • x (1 / 3) := by
  unfold p2FlagOne
  simpa using Flag.twoStep_bot_weightedRankSum_of_finrank_one (V := ℂ) (M := P2H2)
    (a := (1 / 3 : ℝ)) (by norm_num) x (Module.finrank_self ℂ)

theorem p2FlagZero_weightedSqRankSum (x : ℝ → P2H4) :
    p2FlagZero.weightedSqRankSum x = (1 / 2 : ℝ) ^ 2 • x (1 / 2) := by
  unfold p2FlagZero
  simpa using Flag.twoStep_bot_weightedSqRankSum_of_finrank_one (V := ℂ) (M := P2H4)
    (a := (1 / 2 : ℝ)) (by norm_num) x (Module.finrank_self ℂ)

theorem p2FlagOne_weightedSqRankSum (x : ℝ → P2H4) :
    p2FlagOne.weightedSqRankSum x = (1 / 3 : ℝ) ^ 2 • x (1 / 3) := by
  unfold p2FlagOne
  simpa using Flag.twoStep_bot_weightedSqRankSum_of_finrank_one (V := ℂ) (M := P2H4)
    (a := (1 / 3 : ℝ)) (by norm_num) x (Module.finrank_self ℂ)

/-- Whenever the first flag has step `⊥` at `0`, its double graded piece with
any second flag at left weight `0` vanishes. -/
theorem p2TwoStep_bot_doubleRank_zero_left {a : ℝ} (ha : 0 < a)
    (G : Flag ℂ) (c : ℝ) :
    (Flag.twoStep (⊥ : Submodule ℂ ℂ) a ha).doubleRank G 0 c = 0 := by
  unfold Flag.doubleRank
  let F := Flag.twoStep (⊥ : Submodule ℂ ℂ) a ha
  have hstep : F.doubleStep G 0 c = ⊥ := by
    simp [Flag.doubleStep, F, Flag.twoStep, ha]
  have h := Flag.doubleRank_add_finrank_doubleLower F G 0 c
  change F.doubleRank G 0 c + Module.finrank ℂ (F.doubleLower G 0 c) =
    Module.finrank ℂ (F.doubleStep G 0 c) at h
  have hlow : F.doubleLower G 0 c = ⊥ :=
    le_bot_iff.mp (hstep ▸ F.doubleLower_le G 0 c)
  rw [hstep, hlow] at h
  simp at h
  exact h

/-- Symmetric vanishing at right weight `0`. -/
theorem p2TwoStep_bot_doubleRank_zero_right {b : ℝ} (hb : 0 < b)
    (F : Flag ℂ) (c : ℝ) :
    F.doubleRank (Flag.twoStep (⊥ : Submodule ℂ ℂ) b hb) c 0 = 0 := by
  rw [Flag.doubleRank_comm]
  exact p2TwoStep_bot_doubleRank_zero_left hb F c

/-- At the two positive jumps, the double-graded line has rank one. -/
theorem p2TwoStep_bot_doubleRank_jumps {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Flag.twoStep (⊥ : Submodule ℂ ℂ) a ha).doubleRank
      (Flag.twoStep (⊥ : Submodule ℂ ℂ) b hb) a b = 1 := by
  rw [Flag.twoStep_bot_doubleRank_jumps ha hb]
  exact Module.finrank_self ℂ

/-- The `ChernDatum` extracted from the actual fibre flags on `ℂ` via
`flagChernDatum`, with the `ℙ²` cohomology classes of the rank-two split
bundle `O(0) ⊕ O(1)`: `c₁ = h`, `ch₂ = h²/2`, divisor classes `h`, Gysin
classes `h²` and pair classes `[pt] = h²`. -/
noncomputable def p2FlagChernDatum :
    ChernDatum (flagLevels p2FlagFamily) (fun _ _ => Equiv.refl Unit) P2H2 P2H4 :=
  flagChernDatum p2FlagFamily (1 : P2H2) (1 / 2 : P2H4) (fun _ => 1)
    (fun _ _ => 1) (fun _ _ _ => 1) (by intro i j z; rfl)

theorem p2FlagChernDatum_C : p2FlagChernDatum.C = (1 / 6 : ℝ) := by
  rw [show p2FlagChernDatum =
    flagChernDatum p2FlagFamily (1 : P2H2) (1 / 2 : P2H4) (fun _ => 1)
      (fun _ _ => 1) (fun _ _ _ => 1) (by intro i j z; rfl) from rfl]
  rw [flagChernDatum_C]
  simp only [Fin.sum_univ_two]
  have h0 : (p2FlagFamily 0).weightedRankSum (fun _ => (1 : P2H2)) = (1 / 2 : ℝ) := by
    change p2FlagZero.weightedRankSum (fun _ => (1 : P2H2)) = (1 / 2 : ℝ)
    rw [p2FlagZero_weightedRankSum]
    simp
  have h1 : (p2FlagFamily 1).weightedRankSum (fun _ => (1 : P2H2)) = (1 / 3 : ℝ) := by
    change p2FlagOne.weightedRankSum (fun _ => (1 : P2H2)) = (1 / 3 : ℝ)
    rw [p2FlagOne_weightedRankSum]
    simp
  rw [h0, h1]
  norm_num

/-- The double-graded pair term of the flag datum on the ordered pair `(0,1)`
is `(1/2 · 1/3) · 1 = 1/6`; the other weight pairs contribute zero. -/
theorem p2FlagChernDatum_pairInner_zero_one :
    p2FlagChernDatum.pairInnerClass 0 1 = (1 / 6 : ℝ) := by
  unfold ChernDatum.pairInnerClass
  change (∑ z : Unit, ∑ a ∈ (p2FlagFamily 0).levels,
      ∑ b ∈ (p2FlagFamily 1).levels,
      (a * b * ((Flag.doubleRank (p2FlagFamily 0) (p2FlagFamily 1) a b : ℕ) : ℝ)) •
        (1 : P2H4)) = (1 / 6 : ℝ)
  have hlev0 : (p2FlagFamily 0).levels = {0, (1 / 2 : ℝ)} := by
    simp [p2FlagFamily, p2FlagZero, Flag.twoStep]
  have hlev1 : (p2FlagFamily 1).levels = {0, (1 / 3 : ℝ)} := by
    simp [p2FlagFamily, p2FlagOne, Flag.twoStep]
  rw [hlev0, hlev1]
  have d00 : Flag.doubleRank (p2FlagFamily 0) (p2FlagFamily 1) 0 0 = 0 := by
    change (Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 / 2) (by norm_num)).doubleRank
      (Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 / 3) (by norm_num)) 0 0 = 0
    exact p2TwoStep_bot_doubleRank_zero_left (by norm_num) _ 0
  have d0a : Flag.doubleRank (p2FlagFamily 0) (p2FlagFamily 1) 0 (1 / 3) = 0 := by
    change (Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 / 2) (by norm_num)).doubleRank
      (Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 / 3) (by norm_num)) 0 (1 / 3) = 0
    exact p2TwoStep_bot_doubleRank_zero_left (by norm_num) _ (1 / 3)
  have da0 : Flag.doubleRank (p2FlagFamily 0) (p2FlagFamily 1) (1 / 2) 0 = 0 := by
    change (Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 / 2) (by norm_num)).doubleRank
      (Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 / 3) (by norm_num)) (1 / 2) 0 = 0
    exact p2TwoStep_bot_doubleRank_zero_right (by norm_num) _ (1 / 2)
  have daa : Flag.doubleRank (p2FlagFamily 0) (p2FlagFamily 1) (1 / 2) (1 / 3) = 1 := by
    change (Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 / 2) (by norm_num)).doubleRank
      (Flag.twoStep (⊥ : Submodule ℂ ℂ) (1 / 3) (by norm_num)) (1 / 2) (1 / 3) = 1
    exact p2TwoStep_bot_doubleRank_jumps (by norm_num) (by norm_num)
  rw [Fintype.sum_unique]
  simp_rw [Finset.sum_pair (by norm_num : (0 : ℝ) ≠ (1 / 2 : ℝ))]
  simp_rw [Finset.sum_pair (by norm_num : (0 : ℝ) ≠ (1 / 3 : ℝ))]
  have daa' : (p2FlagFamily 0).doubleRank (p2FlagFamily 1) (2⁻¹ : ℝ) (3⁻¹ : ℝ) = 1 := by
    simpa using daa
  simp [d00, daa']
  norm_num

theorem p2FlagChernDatum_orderedPairClassSum :
    p2FlagChernDatum.orderedPairClassSum = (1 / 3 : ℝ) := by
  have h10 : p2FlagChernDatum.pairInnerClass 1 0 = (1 / 6 : ℝ) := by
    rw [ChernDatum.pairInnerClass_swap]
    exact p2FlagChernDatum_pairInner_zero_one
  unfold ChernDatum.orderedPairClassSum
  simp only [Fin.sum_univ_two]
  simp only [ite_true, zero_add, add_zero]
  rw [p2FlagChernDatum_pairInner_zero_one]
  rw [h10]
  norm_num

/-- **Flag-to-cohomology computation.** The `ChernDatum` extracted from the
actual two-step flags on `ℂ` evaluates in the `ℙ²` graded cohomology model to
`B = (1/2 - 5/6 + 13/72 + 1/6) h² = (1/72) h²`, nonzero. -/
theorem p2FlagChernDatum_B :
    p2FlagChernDatum.B p2Cup = (1 / 72 : ℝ) := by
  rw [show p2FlagChernDatum =
    flagChernDatum p2FlagFamily (1 : P2H2) (1 / 2 : P2H4) (fun _ => 1)
      (fun _ _ => 1) (fun _ _ _ => 1) (by intro i j z; rfl) from rfl]
  rw [flagChernDatum_B]
  have hsq0 : (p2FlagFamily 0).weightedSqRankSum
      (fun _ => p2Cup.cup (1 : P2H2) (1 : P2H2)) = (1 / 4 : ℝ) := by
    change p2FlagZero.weightedSqRankSum (fun _ => p2Cup.cup (1 : P2H2) (1 : P2H2)) =
      (1 / 4 : ℝ)
    rw [p2FlagZero_weightedSqRankSum]
    simp [p2Cup]
    norm_num
  have hsq1 : (p2FlagFamily 1).weightedSqRankSum
      (fun _ => p2Cup.cup (1 : P2H2) (1 : P2H2)) = (1 / 9 : ℝ) := by
    change p2FlagOne.weightedSqRankSum (fun _ => p2Cup.cup (1 : P2H2) (1 : P2H2)) =
      (1 / 9 : ℝ)
    rw [p2FlagOne_weightedSqRankSum]
    simp [p2Cup]
    norm_num
  have hgys0 : (∑ a ∈ flagLevels p2FlagFamily 0, a • (1 : P2H4)) = (1 / 2 : ℝ) := by
    have hlev : flagLevels p2FlagFamily 0 = {0, (1 / 2 : ℝ)} := by
      simp [flagLevels, p2FlagFamily, p2FlagZero, Flag.twoStep]
    rw [hlev]
    rw [Finset.sum_pair (by norm_num : (0 : ℝ) ≠ (1 / 2 : ℝ))]
    simp
  have hgys1 : (∑ a ∈ flagLevels p2FlagFamily 1, a • (1 : P2H4)) = (1 / 3 : ℝ) := by
    have hlev : flagLevels p2FlagFamily 1 = {0, (1 / 3 : ℝ)} := by
      simp [flagLevels, p2FlagFamily, p2FlagOne, Flag.twoStep]
    rw [hlev]
    rw [Finset.sum_pair (by norm_num : (0 : ℝ) ≠ (1 / 3 : ℝ))]
    simp
  have hpair :
      (flagChernDatum p2FlagFamily (1 : P2H2) (1 / 2 : P2H4) (fun _ => 1)
        (fun _ _ => 1) (fun _ _ _ => 1) (by intro i j z; rfl)).orderedPairClassSum =
          (1 / 3 : ℝ) := by
    simpa only [p2FlagChernDatum] using p2FlagChernDatum_orderedPairClassSum
  simp only [Fin.sum_univ_two]
  rw [hgys0, hgys1]
  rw [hsq0, hsq1, hpair]
  norm_num

/-- The flag-extracted `ℙ²` computation also realizes the rank-one identity
`B = C² / 2` with `∫ B = 1/72` and `C = 1/6`. -/
theorem p2FlagChernDatum_B_eq_half_C_sq :
    p2FlagChernDatum.B p2Cup =
      (1 / 2 : ℝ) • p2Cup.cup p2FlagChernDatum.C p2FlagChernDatum.C := by
  rw [p2FlagChernDatum_B, p2FlagChernDatum_C]
  simp [p2Cup]
  norm_num

end P2FlagBridge

end ExplicitCohomology
end Parabolic
end Mochizuki
