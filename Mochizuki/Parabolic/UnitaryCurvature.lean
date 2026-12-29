module

public import Mochizuki.Parabolic.SurfaceEnergy
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

/-!
Unitary invariance of the pointwise curvature norm and of primitive unitary
forms.  A unitary change of frame conjugates every curvature entry by the same
unitary matrix; the Hilbert–Schmidt norm and the algebraic type/primitivity
conditions are preserved.
-/

@[expose] public section

namespace Mochizuki

variable {r : ℕ}

/-- Simultaneous unitary conjugation of a matrix-valued form. -/
def conjugateMatrixForm (U : Matrix (Fin r) (Fin r) ℂ)
    (F : Fin 4 → Fin 4 → Matrix (Fin r) (Fin r) ℂ) :
    Fin 4 → Fin 4 → Matrix (Fin r) (Fin r) ℂ :=
  fun i j => U * F i j * U.conjTranspose

/-- The Hilbert–Schmidt norm is invariant under unitary conjugation. -/
theorem matrixNormSq_conj_unitary (U A : Matrix (Fin r) (Fin r) ℂ)
    (hU : U.conjTranspose * U = 1) :
    matrixNormSq (U * A * U.conjTranspose) = matrixNormSq A := by
  unfold matrixNormSq
  have hconj : (U * A * U.conjTranspose).conjTranspose =
      U * A.conjTranspose * U.conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hconj]
  have hprod : (U * A.conjTranspose * U.conjTranspose) *
      (U * A * U.conjTranspose) = U * (A.conjTranspose * A) * U.conjTranspose := by
    calc
      (U * A.conjTranspose * U.conjTranspose) * (U * A * U.conjTranspose) =
          U * A.conjTranspose * (U.conjTranspose * U) * A * U.conjTranspose := by
        simp only [Matrix.mul_assoc]
      _ = U * (A.conjTranspose * A) * U.conjTranspose := by
        rw [hU]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hprod]
  congr 1
  calc
    (U * (A.conjTranspose * A) * U.conjTranspose).trace =
        (U * ((A.conjTranspose * A) * U.conjTranspose)).trace := by
      rw [Matrix.mul_assoc]
    _ = (((A.conjTranspose * A) * U.conjTranspose) * U).trace :=
      Matrix.trace_mul_comm _ _
    _ = ((A.conjTranspose * A) * (U.conjTranspose * U)).trace := by
      rw [Matrix.mul_assoc]
    _ = (A.conjTranspose * A).trace := by
      rw [hU, Matrix.mul_one]

/-- Simultaneous unitary conjugation preserves primitive unitary forms. -/
noncomputable def PrimitiveUnitaryForm.conjugate (P : PrimitiveUnitaryForm r)
    (U : Matrix (Fin r) (Fin r) ℂ) (_hU : U.conjTranspose * U = 1) :
    PrimitiveUnitaryForm r where
  F := conjugateMatrixForm U P.F
  skew := by
    intro i j
    change U * P.F j i * U.conjTranspose = -(U * P.F i j * U.conjTranspose)
    have h := congrArg (fun M => U * M * U.conjTranspose) (P.skew i j)
    simpa [Matrix.mul_neg, Matrix.neg_mul] using h
  skewHermitian := by
    intro i j
    calc
      (U * P.F i j * U.conjTranspose).conjTranspose =
          U * (P.F i j).conjTranspose * U.conjTranspose := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = U * (-(P.F i j)) * U.conjTranspose := by
        rw [P.skewHermitian i j]
      _ = -(U * P.F i j * U.conjTranspose) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul]
  type11_a := by
    simp only [conjugateMatrixForm, P.type11_a]
  type11_b := by
    change U * P.F 0 3 * U.conjTranspose = -(U * P.F 1 2 * U.conjTranspose)
    have h := congrArg (fun M => U * M * U.conjTranspose) P.type11_b
    simpa [Matrix.mul_neg, Matrix.neg_mul] using h
  primitive := by
    change U * P.F 0 1 * U.conjTranspose + U * P.F 2 3 * U.conjTranspose = 0
    calc
      U * P.F 0 1 * U.conjTranspose + U * P.F 2 3 * U.conjTranspose =
          (U * (P.F 0 1 + P.F 2 3)) * U.conjTranspose := by
        rw [Matrix.mul_add, Matrix.add_mul]
      _ = 0 := by rw [P.primitive, Matrix.mul_zero, Matrix.zero_mul]

/-- Pointwise squared norm of a primitive unitary form is invariant under a
unitary change of frame. -/
theorem PrimitiveUnitaryForm.pointwiseNormSq_conjugate (P : PrimitiveUnitaryForm r)
    (U : Matrix (Fin r) (Fin r) ℂ) (hU : U.conjTranspose * U = 1) :
    pointwiseNormSq (conjugateMatrixForm U P.F) = pointwiseNormSq P.F := by
  unfold pointwiseNormSq conjugateMatrixForm
  rw [matrixNormSq_conj_unitary U (P.F 0 1) hU,
    matrixNormSq_conj_unitary U (P.F 0 2) hU,
    matrixNormSq_conj_unitary U (P.F 0 3) hU,
    matrixNormSq_conj_unitary U (P.F 1 2) hU,
    matrixNormSq_conj_unitary U (P.F 1 3) hU,
    matrixNormSq_conj_unitary U (P.F 2 3) hU]

/-- The top-form trace coefficient is also invariant under unitary frame
changes. -/
theorem PrimitiveUnitaryForm.traceTopCoeff_conjugate (P : PrimitiveUnitaryForm r)
    (U : Matrix (Fin r) (Fin r) ℂ) (hU : U.conjTranspose * U = 1) :
    traceTopCoeff (conjugateMatrixForm U P.F) = traceTopCoeff P.F := by
  let Q : PrimitiveUnitaryForm r := P.conjugate U hU
  have hQF : Q.F = conjugateMatrixForm U P.F := rfl
  have h1 : traceTopCoeff (conjugateMatrixForm U P.F) =
      ((pointwiseNormSq (conjugateMatrixForm U P.F) : ℝ) : ℂ) := by
    have hQ := Q.traceTopCoeff_eq_pointwiseNormSq
    rw [hQF] at hQ
    exact hQ
  have h2 := P.traceTopCoeff_eq_pointwiseNormSq
  rw [h1, h2, P.pointwiseNormSq_conjugate U hU]

end Mochizuki
