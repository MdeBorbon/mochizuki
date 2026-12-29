module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

open Complex

namespace Mochizuki

variable {r : ℕ}

/-- Hilbert–Schmidt squared norm from the positive trace form. -/
def matrixNormSq (A : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  (Matrix.trace (A.conjTranspose * A)).re

@[simp] theorem matrixNormSq_neg (A : Matrix (Fin r) (Fin r) ℂ) :
    matrixNormSq (-A) = matrixNormSq A := by
  unfold matrixNormSq
  simp

theorem trace_conjTranspose_mul_re (A : Matrix (Fin r) (Fin r) ℂ) :
    (Matrix.trace (A.conjTranspose * A)).re =
      ∑ i : Fin r, ∑ j : Fin r, Complex.normSq (A j i) := by
  have htrace : Matrix.trace (A.conjTranspose * A) =
      ((∑ i : Fin r, ∑ j : Fin r, Complex.normSq (A j i) : ℝ) : ℂ) := by
    calc
      Matrix.trace (A.conjTranspose * A)
          = ∑ i : Fin r, ∑ j : Fin r, star (A j i) * A j i := by
            rw [Matrix.trace]
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = ∑ i : Fin r, ∑ j : Fin r, ((Complex.normSq (A j i) : ℝ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [mul_comm (star (A j i)) (A j i)]
            exact Complex.mul_conj (A j i)
      _ = ((∑ i : Fin r, ∑ j : Fin r, Complex.normSq (A j i) : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Complex.ofReal_sum]
  rw [htrace, Complex.ofReal_re]

theorem matrixNormSq_nonneg (A : Matrix (Fin r) (Fin r) ℂ) : 0 ≤ matrixNormSq A := by
  unfold matrixNormSq
  rw [trace_conjTranspose_mul_re]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (A j i)))

theorem matrixNormSq_eq_zero_iff (A : Matrix (Fin r) (Fin r) ℂ) :
    matrixNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    unfold matrixNormSq at h
    rw [trace_conjTranspose_mul_re] at h
    have houter := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (A j i)))).mp h
    have hzero : ∀ i j, A i j = 0 := by
      intro i j
      have hj := houter j (Finset.mem_univ _)
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => Complex.normSq_nonneg (A k j))).mp hj
      exact (Complex.normSq_eq_zero).mp (hinner i (Finset.mem_univ _))
    ext i j
    exact hzero i j
  · intro h
    simp [matrixNormSq, h]

theorem matrixNormSq_skew_eq_neg_trace_sq (A : Matrix (Fin r) (Fin r) ℂ)
    (h : A.conjTranspose = -A) :
    (A * A).trace = -((matrixNormSq A : ℝ) : ℂ) := by
  have hreal' : (A * A).conjTranspose.trace = (A * A).trace := by
    rw [Matrix.conjTranspose_mul, h, neg_mul_neg]
  have hreal : star ((A * A).trace) = (A * A).trace := by
    rw [← Matrix.trace_conjTranspose (A * A)]
    exact hreal'
  have hre : ((A * A).trace).re = -matrixNormSq A := by
    unfold matrixNormSq
    have hmul : A.conjTranspose * A = -(A * A) := by rw [h]; simp
    rw [hmul, Matrix.trace_neg]
    simp
  have hcast : (A * A).trace = (((A * A).trace).re : ℂ) := by
    exact (Complex.conj_eq_iff_re.mp (by simpa using hreal)).symm
  rw [hcast, hre]
  simp

/-- The trace of `F ∧ F` in the oriented real coframe `e₀,e₁,e₂,e₃`,
normalized so that `vol = e₀∧e₁∧e₂∧e₃`. -/
def traceTopCoeff (F : Fin 4 → Fin 4 → Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  2 * ((F 0 1 * F 2 3).trace - (F 0 2 * F 1 3).trace + (F 0 3 * F 1 2).trace)

/-- Pointwise squared norm of a u(r)-valued 2-form in the orthonormal basis
`e_{ij}` (`i < j`) of real 2-forms. -/
def pointwiseNormSq (F : Fin 4 → Fin 4 → Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  matrixNormSq (F 0 1) + matrixNormSq (F 0 2) + matrixNormSq (F 0 3) +
    matrixNormSq (F 1 2) + matrixNormSq (F 1 3) + matrixNormSq (F 2 3)

/-- A skew-Hermitian-valued 2-form in a unitary coframe which is of type
`(1,1)` and primitive with respect to `ω = e₀∧e₁ + e₂∧e₃`. -/
structure PrimitiveUnitaryForm (r : ℕ) where
  F : Fin 4 → Fin 4 → Matrix (Fin r) (Fin r) ℂ
  skew : ∀ i j, F j i = -F i j
  skewHermitian : ∀ i j, (F i j).conjTranspose = -F i j
  type11_a : F 0 2 = F 1 3
  type11_b : F 0 3 = -F 1 2
  primitive : F 0 1 + F 2 3 = 0

theorem PrimitiveUnitaryForm.traceTopCoeff_eq_pointwiseNormSq (P : PrimitiveUnitaryForm r) :
    traceTopCoeff P.F = ((pointwiseNormSq P.F : ℝ) : ℂ) := by
  have h23 : P.F 2 3 = -P.F 0 1 := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact P.primitive
  have h13 : P.F 1 3 = P.F 0 2 := P.type11_a.symm
  have h12 : P.F 1 2 = -P.F 0 3 := by
    have h := P.type11_b
    calc
      P.F 1 2 = -(-P.F 1 2) := by simp
      _ = -P.F 0 3 := by rw [h]
  have hsh01 := P.skewHermitian 0 1
  have hsh02 := P.skewHermitian 0 2
  have hsh03 := P.skewHermitian 0 3
  have hsq01 := matrixNormSq_skew_eq_neg_trace_sq (P.F 0 1) hsh01
  have hsq02 := matrixNormSq_skew_eq_neg_trace_sq (P.F 0 2) hsh02
  have hsq03 := matrixNormSq_skew_eq_neg_trace_sq (P.F 0 3) hsh03
  have hterm1 : (P.F 0 1 * P.F 2 3).trace = ((matrixNormSq (P.F 0 1) : ℝ) : ℂ) := by
    rw [h23, mul_neg, Matrix.trace_neg, hsq01]
    simp
  have hterm2 : (P.F 0 2 * P.F 1 3).trace = -((matrixNormSq (P.F 0 2) : ℝ) : ℂ) := by
    rw [h13, hsq02]
  have hterm3 : (P.F 0 3 * P.F 1 2).trace = ((matrixNormSq (P.F 0 3) : ℝ) : ℂ) := by
    rw [h12, mul_neg, Matrix.trace_neg, hsq03]
    simp
  unfold traceTopCoeff
  rw [hterm1, hterm2, hterm3]
  unfold pointwiseNormSq
  have h12norm : matrixNormSq (P.F 1 2) = matrixNormSq (P.F 0 3) := by rw [h12, matrixNormSq_neg]
  have h13norm : matrixNormSq (P.F 1 3) = matrixNormSq (P.F 0 2) := by rw [h13]
  have h23norm : matrixNormSq (P.F 2 3) = matrixNormSq (P.F 0 1) := by rw [h23, matrixNormSq_neg]
  rw [h12norm, h13norm, h23norm]
  push_cast
  ring

theorem PrimitiveUnitaryForm.pointwiseNormSq_nonneg (P : PrimitiveUnitaryForm r) :
    0 ≤ pointwiseNormSq P.F := by
  unfold pointwiseNormSq
  have h01 := matrixNormSq_nonneg (P.F 0 1)
  have h02 := matrixNormSq_nonneg (P.F 0 2)
  have h03 := matrixNormSq_nonneg (P.F 0 3)
  have h12 := matrixNormSq_nonneg (P.F 1 2)
  have h13 := matrixNormSq_nonneg (P.F 1 3)
  have h23 := matrixNormSq_nonneg (P.F 2 3)
  linarith

theorem PrimitiveUnitaryForm.pointwiseNormSq_eq_zero_iff (P : PrimitiveUnitaryForm r) :
    pointwiseNormSq P.F = 0 ↔ ∀ i j : Fin 4, P.F i j = 0 := by
  constructor
  · intro h
    unfold pointwiseNormSq at h
    have h01n := matrixNormSq_nonneg (P.F 0 1)
    have h02n := matrixNormSq_nonneg (P.F 0 2)
    have h03n := matrixNormSq_nonneg (P.F 0 3)
    have h12n := matrixNormSq_nonneg (P.F 1 2)
    have h13n := matrixNormSq_nonneg (P.F 1 3)
    have h23n := matrixNormSq_nonneg (P.F 2 3)
    have h01 : matrixNormSq (P.F 0 1) = 0 := by linarith
    have h02 : matrixNormSq (P.F 0 2) = 0 := by linarith
    have h03 : matrixNormSq (P.F 0 3) = 0 := by linarith
    have h12 : matrixNormSq (P.F 1 2) = 0 := by linarith
    have h13 : matrixNormSq (P.F 1 3) = 0 := by linarith
    have h23 : matrixNormSq (P.F 2 3) = 0 := by linarith
    have z01 := (matrixNormSq_eq_zero_iff (P.F 0 1)).mp h01
    have z02 := (matrixNormSq_eq_zero_iff (P.F 0 2)).mp h02
    have z03 := (matrixNormSq_eq_zero_iff (P.F 0 3)).mp h03
    have z12 := (matrixNormSq_eq_zero_iff (P.F 1 2)).mp h12
    have z13 := (matrixNormSq_eq_zero_iff (P.F 1 3)).mp h13
    have z23 := (matrixNormSq_eq_zero_iff (P.F 2 3)).mp h23
    have zii : ∀ i : Fin 4, P.F i i = 0 := by
      intro i
      have hh : P.F i i = -P.F i i := P.skew i i
      have hadd : P.F i i + P.F i i = 0 := (add_eq_zero_iff_eq_neg).mpr hh
      have h2 : (2 : ℂ) • P.F i i = 0 := by
        rw [two_smul]
        exact hadd
      ext a b
      have hentry : (2 : ℂ) * P.F i i a b = 0 := by
        have := congrFun (congrFun h2 a) b
        simpa using this
      exact (mul_eq_zero.mp hentry).resolve_left (by norm_num)
    have z10 : P.F 1 0 = 0 := by rw [P.skew 0 1, z01]; simp
    have z20 : P.F 2 0 = 0 := by rw [P.skew 0 2, z02]; simp
    have z30 : P.F 3 0 = 0 := by rw [P.skew 0 3, z03]; simp
    have z21 : P.F 2 1 = 0 := by rw [P.skew 1 2, z12]; simp
    have z31 : P.F 3 1 = 0 := by rw [P.skew 1 3, z13]; simp
    have z32 : P.F 3 2 = 0 := by rw [P.skew 2 3, z23]; simp
    have z00 := zii 0
    have z11 := zii 1
    have z22 := zii 2
    have z33 := zii 3
    intro i j
    fin_cases i <;> fin_cases j <;> assumption
  · intro h
    have h01 := h 0 1
    have h02 := h 0 2
    have h03 := h 0 3
    have h12 := h 1 2
    have h13 := h 1 3
    have h23 := h 2 3
    simp [pointwiseNormSq, matrixNormSq, h01, h02, h03, h12, h13, h23]

theorem PrimitiveUnitaryForm.traceTopCoeff_eq_zero_iff (P : PrimitiveUnitaryForm r) :
    traceTopCoeff P.F = 0 ↔ ∀ i j : Fin 4, P.F i j = 0 := by
  rw [P.traceTopCoeff_eq_pointwiseNormSq]
  constructor
  · intro h
    exact P.pointwiseNormSq_eq_zero_iff.mp (by exact_mod_cast h)
  · intro h
    rw [P.pointwiseNormSq_eq_zero_iff.mpr h]
    simp


end Mochizuki