module

public import Mochizuki.Parabolic.TwoChartBundle
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Rank-two chart transitions and connection calculus

Source correspondence: `docs/Plan.md`, stage B items 3 and 5, and the
`∇ = d - Ω` sign convention in `docs/Targets.md` for the output of PK 5.2.
The first part instantiates `MatrixFrameChange` and
`MatrixFrameChange.toLinearEquiv` with the explicit diagonal transition
`diag(z, 1)` on the punctured complex line.  It proves the forward/inverse
matrix formulas, a composition computation, and a nonzero transformed section.
This is chart-level holomorphic data, not a claim to have constructed a compact
global bundle.

The second part is a rank-two complex connection model on `ℂ × ℂ`, using real
Fréchet derivatives in two explicit real directions.  Entrywise derivatives
avoid choosing a matrix norm.  For coefficients `A₁, A₂`, the covariant
operators are `Dᵢ - Aᵢ`, and the curvature coefficient is

`D₂A₁ - D₁A₂ + A₁A₂ - A₂A₁`.

The module proves the general gauge identity, the commutator formula (with
entrywise differentiability and mixed-partial hypotheses visible in the
statement), curvature conjugation by a constant invertible gauge, and the
standard constant-Hermitian-metric compatibility equation.  Concrete constant
coefficients give both a nonzero flat skew-Hermitian connection and a nonzero
curvature computation, including a nontrivial swap-gauge regression.

No global existence theorem, full holomorphic Chern connection, compact
cocycle, or parabolic stability assertion is made.  All results are proved
from the displayed definitions and hypotheses.
-/

@[expose] public section

open scoped BigOperators
noncomputable section

namespace Mochizuki

namespace RankTwoChart

/-- The underlying real chart of a complex surface chart. -/
abbrev ChartPoint := ℂ × ℂ
/-- Complex rank-two endomorphism matrices. -/
abbrev RankTwoMatrix := Matrix (Fin 2) (Fin 2) ℂ
/-- Complex rank-two section fibres. -/
abbrev RankTwoVector := Fin 2 → ℂ

/-- A real Fréchet derivative of one complex entry in direction `v`. -/
def entryDeriv (f : ChartPoint → ℂ) (p v : ChartPoint) : ℂ :=
  fderiv ℝ f p v

/-- Entrywise real derivative of a matrix-valued function. -/
def matrixDeriv (A : ChartPoint → RankTwoMatrix) (p v : ChartPoint) : RankTwoMatrix :=
  fun i j => entryDeriv (fun q => A q i j) p v

/-- Entrywise real derivative of a vector-valued section. -/
def vectorDeriv (s : ChartPoint → RankTwoVector) (p v : ChartPoint) : RankTwoVector :=
  fun i => entryDeriv (fun q => s q i) p v

lemma entryDeriv_mul {f g : ChartPoint → ℂ} {p : ChartPoint}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (v : ChartPoint) :
    entryDeriv (fun q => f q * g q) p v =
      f p * entryDeriv g p v + entryDeriv f p v * g p := by
  unfold entryDeriv
  rw [fderiv_fun_mul hf hg]
  simp [smul_eq_mul]
  ring

lemma entryDeriv_sum {ι : Type*} (u : Finset ι) (f : ι → ChartPoint → ℂ)
    {p : ChartPoint} (hf : ∀ i ∈ u, DifferentiableAt ℝ (f i) p) (v : ChartPoint) :
    entryDeriv (fun q => ∑ i ∈ u, f i q) p v =
      ∑ i ∈ u, entryDeriv (f i) p v := by
  unfold entryDeriv
  rw [fderiv_fun_sum hf]
  simp

lemma matrixDeriv_mul {A B : ChartPoint → RankTwoMatrix} {p : ChartPoint}
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) p)
    (hB : ∀ i j, DifferentiableAt ℝ (fun q => B q i j) p) (v : ChartPoint) :
    matrixDeriv (fun q => A q * B q) p v =
      A p * matrixDeriv B p v + matrixDeriv A p v * B p := by
  ext i j
  simp only [matrixDeriv, Matrix.mul_apply, Matrix.add_apply]
  calc
    entryDeriv (fun q => ∑ k : Fin 2, A q i k * B q k j) p v =
        ∑ k : Fin 2, entryDeriv (fun q => A q i k * B q k j) p v := by
      apply entryDeriv_sum
      intro k _
      exact (hA i k).mul (hB k j)
    _ = ∑ k : Fin 2, (A p i k * entryDeriv (fun q => B q k j) p v +
        entryDeriv (fun q => A q i k) p v * B p k j) := by
      apply Finset.sum_congr rfl
      intro k _
      exact entryDeriv_mul (hA i k) (hB k j) v
    _ = _ := by rw [Finset.sum_add_distrib]

@[simp] lemma entryDeriv_const (c : ℂ) (p v : ChartPoint) :
    entryDeriv (fun _ : ChartPoint => c) p v = 0 := by
  simp [entryDeriv]

lemma matrixDeriv_const_mul {A : ChartPoint → RankTwoMatrix} {p : ChartPoint}
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) p)
    (B : RankTwoMatrix) (v : ChartPoint) :
    matrixDeriv (fun q => B * A q) p v = B * matrixDeriv A p v := by
  ext i j
  simp only [matrixDeriv, Matrix.mul_apply]
  rw [entryDeriv_sum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [entryDeriv_mul (differentiableAt_const (B i k)) (hA k j)]
    simp
  · intro k _
    exact (differentiableAt_const _).mul (hA k j)

lemma matrixDeriv_mul_const {A : ChartPoint → RankTwoMatrix} {p : ChartPoint}
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) p)
    (B : RankTwoMatrix) (v : ChartPoint) :
    matrixDeriv (fun q => A q * B) p v = matrixDeriv A p v * B := by
  ext i j
  simp only [matrixDeriv, Matrix.mul_apply]
  rw [entryDeriv_sum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [entryDeriv_mul (hA i k) (differentiableAt_const (B k j))]
    simp
  · intro k _
    exact (hA i k).mul (differentiableAt_const _)

@[simp] lemma matrixDeriv_const (A : RankTwoMatrix) (p v : ChartPoint) :
    matrixDeriv (fun _ : ChartPoint => A) p v = 0 := by
  ext i j
  simp [matrixDeriv, entryDeriv]


lemma vectorDeriv_mulVec {G : ChartPoint → RankTwoMatrix} {s : ChartPoint → RankTwoVector}
    {p : ChartPoint} (hG : ∀ i j, DifferentiableAt ℝ (fun q => G q i j) p)
    (hs : ∀ i, DifferentiableAt ℝ (fun q => s q i) p) (v : ChartPoint) :
    vectorDeriv (fun q => (G q).mulVec (s q)) p v =
      (matrixDeriv G p v).mulVec (s p) + (G p).mulVec (vectorDeriv s p v) := by
  ext i
  simp only [vectorDeriv, matrixDeriv, Matrix.mulVec, dotProduct, Pi.add_apply]
  calc
    entryDeriv (fun q => ∑ k : Fin 2, G q i k * s q k) p v =
        ∑ k : Fin 2, entryDeriv (fun q => G q i k * s q k) p v := by
      apply entryDeriv_sum
      intro k _
      exact (hG i k).mul (hs k)
    _ = ∑ k : Fin 2, (G p i k * entryDeriv (fun q => s q k) p v +
        entryDeriv (fun q => G q i k) p v * s p k) := by
      apply Finset.sum_congr rfl
      intro k _
      exact entryDeriv_mul (hG i k) (hs k) v
    _ = _ := by rw [Finset.sum_add_distrib, add_comm]

/-- The operator `D_v s - A s`, with the sign convention of `ChernChart`. -/
def nablaWith (A : RankTwoMatrix) (s : ChartPoint → RankTwoVector) (p v : ChartPoint) : RankTwoVector :=
  vectorDeriv s p v - A.mulVec (s p)

/-- The directional covariant operator associated to a coefficient function. -/
def nabla (A : ChartPoint → RankTwoMatrix) (s : ChartPoint → RankTwoVector)
    (p v : ChartPoint) : RankTwoVector :=
  nablaWith (A p) s p v

/-- Change of section by a matrix-valued gauge. -/
def gaugeSection (G : ChartPoint → RankTwoMatrix) (s : ChartPoint → RankTwoVector)
    (q : ChartPoint) : RankTwoVector :=
  (G q).mulVec (s q)

lemma vectorDeriv_gaugeSection {G : ChartPoint → RankTwoMatrix} {s : ChartPoint → RankTwoVector}
    {p : ChartPoint} (hG : ∀ i j, DifferentiableAt ℝ (fun q => G q i j) p)
    (hs : ∀ i, DifferentiableAt ℝ (fun q => s q i) p) (v : ChartPoint) :
    vectorDeriv (gaugeSection G s) p v =
      (matrixDeriv G p v).mulVec (s p) + (G p).mulVec (vectorDeriv s p v) := by
  exact vectorDeriv_mulVec hG hs v

/-- The coefficient `G⁻¹AG - G⁻¹(D_vG)` giving `G⁻¹ ∘ ∇ ∘ G`. -/
def gaugeCoeff (A G Ginv : ChartPoint → RankTwoMatrix) (p v : ChartPoint) : RankTwoMatrix :=
  Ginv p * A p * G p - Ginv p * matrixDeriv G p v

/-- **General rank-two gauge law.**  The only analytic inputs are entrywise
differentiability of `G` and `s`, and the displayed inverse identity. -/
lemma nablaWith_gaugeCoeff {A G Ginv : ChartPoint → RankTwoMatrix}
    {s : ChartPoint → RankTwoVector} {p v : ChartPoint}
    (hG : ∀ i j, DifferentiableAt ℝ (fun q => G q i j) p)
    (hs : ∀ i, DifferentiableAt ℝ (fun q => s q i) p)
    (hinv : Ginv p * G p = 1) :
    nablaWith (gaugeCoeff A G Ginv p v) s p v =
      (Ginv p).mulVec (nabla A (gaugeSection G s) p v) := by
  simp only [nablaWith, nabla, gaugeCoeff, gaugeSection]
  rw [vectorDeriv_gaugeSection hG hs]
  simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mul_assoc]
  abel

def directionOne : ChartPoint := (1, 0)
def directionTwo : ChartPoint := (0, 1)

/-- The coefficient of `[∇₁, ∇₂]` for `∇ᵢ = Dᵢ - Aᵢ`. -/
def curvature (A₁ A₂ : ChartPoint → RankTwoMatrix) (p : ChartPoint) : RankTwoMatrix :=
  matrixDeriv A₁ p directionTwo - matrixDeriv A₂ p directionOne +
    A₁ p * A₂ p - A₂ p * A₁ p

/-- Conjugation of a coefficient by a constant matrix `G`, with inverse `H`. -/
def constantGauge (A : ChartPoint → RankTwoMatrix) (G H : RankTwoMatrix)
    (q : ChartPoint) : RankTwoMatrix :=
  H * A q * G

lemma entrywiseDifferentiableAt_const_mul {A : ChartPoint → RankTwoMatrix} {p : ChartPoint}
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) p) (H : RankTwoMatrix) :
    ∀ i j, DifferentiableAt ℝ (fun q => (H * A q) i j) p := by
  intro i j
  have h : DifferentiableAt ℝ (∑ k : Fin 2, fun q => H i k * A q k j) p := by
    apply DifferentiableAt.sum
    intro k _
    exact (differentiableAt_const _).mul (hA k j)
  simpa [Matrix.mul_apply, Finset.sum_fn] using h

lemma entrywiseDifferentiableAt_mul_const {A : ChartPoint → RankTwoMatrix} {p : ChartPoint}
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) p) (G : RankTwoMatrix) :
    ∀ i j, DifferentiableAt ℝ (fun q => (A q * G) i j) p := by
  intro i j
  have h : DifferentiableAt ℝ (∑ k : Fin 2, fun q => A q i k * G k j) p := by
    apply DifferentiableAt.sum
    intro k _
    exact (hA i k).mul (differentiableAt_const _)
  simpa [Matrix.mul_apply, Finset.sum_fn] using h

lemma matrixDeriv_constantGauge {A : ChartPoint → RankTwoMatrix} {p : ChartPoint}
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) p)
    (G H : RankTwoMatrix) (v : ChartPoint) :
    matrixDeriv (constantGauge A G H) p v = H * matrixDeriv A p v * G := by
  unfold constantGauge
  rw [matrixDeriv_mul_const (entrywiseDifferentiableAt_const_mul hA H) G,
    matrixDeriv_const_mul hA H]

/-- **Curvature transformation by a constant gauge.**  Entrywise
differentiability of both coefficient functions and `G * H = 1` are explicit. -/
lemma curvature_constantGauge {A₁ A₂ : ChartPoint → RankTwoMatrix} {p : ChartPoint}
    (hA₁ : ∀ i j, DifferentiableAt ℝ (fun q => A₁ q i j) p)
    (hA₂ : ∀ i j, DifferentiableAt ℝ (fun q => A₂ q i j) p)
    (G H : RankTwoMatrix) (hGH : G * H = 1) :
    curvature (constantGauge A₁ G H) (constantGauge A₂ G H) p =
      H * curvature A₁ A₂ p * G := by
  have hprod (B C : RankTwoMatrix) :
      (H * B * G) * (H * C * G) = H * (B * C) * G := by
    calc
      (H * B * G) * (H * C * G) = H * B * (G * H) * C * G := by
        simp only [Matrix.mul_assoc]
      _ = H * (B * C) * G := by rw [hGH]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  unfold curvature
  rw [matrixDeriv_constantGauge hA₁, matrixDeriv_constantGauge hA₂]
  simp only [constantGauge]
  simp only [hprod]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]


lemma entryDeriv_sub {f g : ChartPoint → ℂ} {p : ChartPoint}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (v : ChartPoint) :
    entryDeriv (fun q => f q - g q) p v =
      entryDeriv f p v - entryDeriv g p v := by
  unfold entryDeriv
  rw [fderiv_fun_sub hf hg]
  rfl

lemma vectorDeriv_sub {s t : ChartPoint → RankTwoVector} {p : ChartPoint}
    (hs : ∀ i, DifferentiableAt ℝ (fun q => s q i) p)
    (ht : ∀ i, DifferentiableAt ℝ (fun q => t q i) p) (v : ChartPoint) :
    vectorDeriv (fun q => s q - t q) p v =
      vectorDeriv s p v - vectorDeriv t p v := by
  ext i
  exact entryDeriv_sub (hs i) (ht i) v

lemma entrywiseDifferentiableAt_mulVec {A : ChartPoint → RankTwoMatrix}
    {s : ChartPoint → RankTwoVector} {p : ChartPoint}
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) p)
    (hs : ∀ i, DifferentiableAt ℝ (fun q => s q i) p) :
    ∀ i, DifferentiableAt ℝ (fun q => (A q).mulVec (s q) i) p := by
  intro i
  have h : DifferentiableAt ℝ (∑ k : Fin 2, fun q => A q i k * s q k) p := by
    apply DifferentiableAt.sum
    intro k _
    exact (hA i k).mul (hs k)
  simpa [Matrix.mulVec, dotProduct, Finset.sum_fn] using h

lemma vectorDeriv_nabla {A : ChartPoint → RankTwoMatrix} {s : ChartPoint → RankTwoVector}
    {p v w : ChartPoint}
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) p)
    (hs : ∀ i, DifferentiableAt ℝ (fun q => s q i) p)
    (hDs : ∀ i, DifferentiableAt ℝ (fun q => vectorDeriv s q v i) p) :
    vectorDeriv (fun q => nabla A s q v) p w =
      vectorDeriv (fun q => vectorDeriv s q v) p w -
        ((matrixDeriv A p w).mulVec (s p) + (A p).mulVec (vectorDeriv s p w)) := by
  simp only [nabla, nablaWith]
  rw [vectorDeriv_sub hDs (entrywiseDifferentiableAt_mulVec hA hs)]
  rw [vectorDeriv_mulVec hA hs]

def nablaOne (A : ChartPoint → RankTwoMatrix) (s : ChartPoint → RankTwoVector)
    (p : ChartPoint) : RankTwoVector :=
  nabla A s p directionOne

def nablaTwo (A : ChartPoint → RankTwoMatrix) (s : ChartPoint → RankTwoVector)
    (p : ChartPoint) : RankTwoVector :=
  nabla A s p directionTwo

lemma vectorDeriv_nablaOne {A : ChartPoint → RankTwoMatrix} {s : ChartPoint → RankTwoVector}
    {p w : ChartPoint}
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) p)
    (hs : ∀ i, DifferentiableAt ℝ (fun q => s q i) p)
    (hDs : ∀ i, DifferentiableAt ℝ (fun q => vectorDeriv s q directionOne i) p) :
    vectorDeriv (nablaOne A s) p w =
      vectorDeriv (fun q => vectorDeriv s q directionOne) p w -
        ((matrixDeriv A p w).mulVec (s p) + (A p).mulVec (vectorDeriv s p w)) := by
  exact vectorDeriv_nabla hA hs hDs

lemma vectorDeriv_nablaTwo {A : ChartPoint → RankTwoMatrix} {s : ChartPoint → RankTwoVector}
    {p w : ChartPoint}
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) p)
    (hs : ∀ i, DifferentiableAt ℝ (fun q => s q i) p)
    (hDs : ∀ i, DifferentiableAt ℝ (fun q => vectorDeriv s q directionTwo i) p) :
    vectorDeriv (nablaTwo A s) p w =
      vectorDeriv (fun q => vectorDeriv s q directionTwo) p w -
        ((matrixDeriv A p w).mulVec (s p) + (A p).mulVec (vectorDeriv s p w)) := by
  exact vectorDeriv_nabla hA hs hDs

/-- The actual commutator of the two covariant operators on a section. -/
def connectionCurvature (A₁ A₂ : ChartPoint → RankTwoMatrix)
    (s : ChartPoint → RankTwoVector) (p : ChartPoint) : RankTwoVector :=
  nablaOne A₁ (nablaTwo A₂ s) p - nablaTwo A₂ (nablaOne A₁ s) p

/-- **Commutator formula.**  Mixed partials and all required entrywise
differentiability hypotheses are parameters; no smoothness fact is hidden. -/
lemma connectionCurvature_eq_curvature_mulVec
    {A₁ A₂ : ChartPoint → RankTwoMatrix} {s : ChartPoint → RankTwoVector} {p : ChartPoint}
    (hA₁ : ∀ q i j, DifferentiableAt ℝ (fun r => A₁ r i j) q)
    (hA₂ : ∀ q i j, DifferentiableAt ℝ (fun r => A₂ r i j) q)
    (hs : ∀ q i, DifferentiableAt ℝ (fun r => s r i) q)
    (hDs₁ : ∀ q i, DifferentiableAt ℝ (fun r => vectorDeriv s r directionOne i) q)
    (hDs₂ : ∀ q i, DifferentiableAt ℝ (fun r => vectorDeriv s r directionTwo i) q)
    (hmixed : vectorDeriv (fun q => vectorDeriv s q directionTwo) p directionOne =
      vectorDeriv (fun q => vectorDeriv s q directionOne) p directionTwo) :
    connectionCurvature A₁ A₂ s p = (curvature A₁ A₂ p).mulVec (s p) := by
  simp only [connectionCurvature, nablaOne, nablaTwo, nabla, nablaWith]
  rw [vectorDeriv_nablaTwo (hA₂ p) (hs p) (hDs₂ p)]
  rw [vectorDeriv_nablaOne (hA₁ p) (hs p) (hDs₁ p)]
  rw [hmixed]
  simp only [curvature, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec]
  abel

/-! ## Concrete non-vacuous connection examples -/

/-- The strictly upper-triangular matrix `E₁₂`. -/
def upperMatrix : RankTwoMatrix := !![0, 1; 0, 0]
def lowerMatrix : RankTwoMatrix := !![0, 0; 1, 0]
def skewMatrix : RankTwoMatrix := !![0, 1; -1, 0]
def swapMatrix : RankTwoMatrix := !![0, 1; 1, 0]

lemma upperMatrix_mul_lowerMatrix :
    upperMatrix * lowerMatrix = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [upperMatrix, lowerMatrix, Matrix.mul_apply, Fin.sum_univ_two]

lemma lowerMatrix_mul_upperMatrix :
    lowerMatrix * upperMatrix = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [upperMatrix, lowerMatrix, Matrix.mul_apply, Fin.sum_univ_two]

lemma skewMatrix_conjTranspose : skewMatrix.conjTranspose = -skewMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [skewMatrix, Matrix.conjTranspose_apply]

lemma swapMatrix_conjTranspose : swapMatrix.conjTranspose = swapMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapMatrix, Matrix.conjTranspose_apply]

lemma swapMatrix_mul_self : swapMatrix * swapMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

def constCoeff (A : RankTwoMatrix) : ChartPoint → RankTwoMatrix := fun _ => A
@[simp] lemma matrixDeriv_constCoeff (A : RankTwoMatrix) (p v : ChartPoint) :
    matrixDeriv (constCoeff A) p v = 0 := by
  exact matrixDeriv_const A p v

def nonflatFirst : ChartPoint → RankTwoMatrix := constCoeff upperMatrix
def nonflatSecond : ChartPoint → RankTwoMatrix := constCoeff lowerMatrix
def flatFirst : ChartPoint → RankTwoMatrix := constCoeff skewMatrix
def flatSecond : ChartPoint → RankTwoMatrix := constCoeff skewMatrix

lemma curvature_nonflat (p : ChartPoint) :
    curvature nonflatFirst nonflatSecond p = !![1, 0; 0, -1] := by
  simp only [curvature, nonflatFirst, nonflatSecond, matrixDeriv_constCoeff,
    constCoeff, zero_sub, neg_zero, zero_add]
  rw [upperMatrix_mul_lowerMatrix, lowerMatrix_mul_upperMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.sub_apply]

lemma curvature_nonflat_ne_zero (p : ChartPoint) :
    curvature nonflatFirst nonflatSecond p ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : RankTwoMatrix => M 0 0) h
  rw [curvature_nonflat] at h00
  norm_num at h00

lemma curvature_flat (p : ChartPoint) :
    curvature flatFirst flatSecond p = 0 := by
  simp [curvature, flatFirst, flatSecond, matrixDeriv_constCoeff]

lemma flatFirst_ne_zero (p : ChartPoint) : flatFirst p ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : RankTwoMatrix => M 0 1) h
  norm_num [flatFirst, constCoeff, skewMatrix] at h01

/-- Skew-Hermiticity, the coefficient equation for a real connection to
preserve the constant standard Hermitian metric. -/
def IsSkewHermitian (A : RankTwoMatrix) : Prop :=
  A.conjTranspose = -A

/-- Vanishing of the real Hermitian pairing `Re ⟨v, Av⟩` for every `v`.
For `∇ = d - A` this is the constant-metric compatibility equation. -/
def StandardMetricCompatible (A : RankTwoMatrix) : Prop :=
  ∀ v : RankTwoVector, (dotProduct (star v) (A.mulVec v)).re = 0

lemma star_dotProduct_mulVec_eq_neg_of_skew {A : RankTwoMatrix}
    (hA : IsSkewHermitian A) (v : RankTwoVector) :
    star (dotProduct (star v) (A.mulVec v)) = -(dotProduct (star v) (A.mulVec v)) := by
  unfold IsSkewHermitian at hA
  have hA' (i j : Fin 2) : (starRingEnd ℂ) (A j i) = -A i j := by
    have h := congrArg (fun M : RankTwoMatrix => M i j) hA
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_mul, star_add]
  rw [hA' 0 0, hA' 0 1, hA' 1 0, hA' 1 1]
  ring

/-- Skew-Hermitian coefficients satisfy the standard metric equation. -/
lemma StandardMetricCompatible.of_skew {A : RankTwoMatrix}
    (hA : IsSkewHermitian A) : StandardMetricCompatible A := by
  intro v
  have h := star_dotProduct_mulVec_eq_neg_of_skew hA v
  have hr := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hr
  linarith

lemma isSkewHermitian_constantGauge {A G H : RankTwoMatrix}
    (hA : IsSkewHermitian A) (hH : H = G.conjTranspose) :
    IsSkewHermitian (H * A * G) := by
  unfold IsSkewHermitian at *
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH]
  simp only [Matrix.conjTranspose_conjTranspose, hA]
  simp [Matrix.mul_assoc]

lemma flatFirst_metric (p : ChartPoint) : StandardMetricCompatible (flatFirst p) := by
  apply StandardMetricCompatible.of_skew
  exact skewMatrix_conjTranspose

lemma flatSecond_metric (p : ChartPoint) : StandardMetricCompatible (flatSecond p) := by
  apply StandardMetricCompatible.of_skew
  exact skewMatrix_conjTranspose

/-! ## Explicit holomorphic rank-two transition on `ℂ*` -/

/-- The actual overlap chart `ℂ* = {z | z ≠ 0}`. -/
def puncturedComplex : Set ℂ := {z | z ≠ 0}
def transitionDiagonal (i : Fin 2) (z : ℂ) : ℂ := if i = 0 then z else 1

/-- The holomorphic diagonal frame change `diag(z, 1)` and its explicit
inverse `diag(z⁻¹, 1)` on `ℂ*`. -/
noncomputable def rankTwoTransition : MatrixFrameChange 2 puncturedComplex :=
  MatrixFrameChange.diagonal transitionDiagonal (by
    intro i
    by_cases hi : i = 0
    · subst i
      rw [show transitionDiagonal 0 = (fun z : ℂ => z) by
        funext z
        simp [transitionDiagonal]]
      exact differentiableOn_id
    · rw [show transitionDiagonal i = (fun _ : ℂ => (1 : ℂ)) by
        funext z
        simp [transitionDiagonal, hi]]
      exact differentiableOn_const 1) (by
    intro i x hx
    by_cases hi : i = 0
    · subst i
      rw [show transitionDiagonal 0 = (fun z : ℂ => z) by
        funext z
        simp [transitionDiagonal]]
      simpa [puncturedComplex] using hx
    · rw [show transitionDiagonal i = (fun _ : ℂ => (1 : ℂ)) by
        funext z
        simp [transitionDiagonal, hi]]
      norm_num)

lemma matrixAt_rankTwoTransition (z : ℂ) :
    matrixAt rankTwoTransition.G z = !![z, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankTwoTransition, MatrixFrameChange.diagonal, matrixAt,
      transitionDiagonal]

lemma matrixAt_rankTwoTransition_inv (z : ℂ) :
    matrixAt rankTwoTransition.Ginv z = !![z⁻¹, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankTwoTransition, MatrixFrameChange.diagonal, matrixAt,
      transitionDiagonal]

lemma matrixAt_comp_rankTwo {U : Set ℂ} (G K : MatrixFrameChange 2 U) (x : ℂ) :
    matrixAt (G.comp K).G x = matrixAt K.G x * matrixAt G.G x := by
  ext i j
  simp [MatrixFrameChange.comp, matrixAt, Matrix.mul_apply]

/-- Composition of the concrete transition with itself computes `diag(z², 1)`. -/
lemma matrixAt_rankTwoTransition_comp (z : ℂ) :
    matrixAt (rankTwoTransition.comp rankTwoTransition).G z = !![z * z, 0; 0, 1] := by
  rw [matrixAt_comp_rankTwo, matrixAt_rankTwoTransition]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

def firstBasisVector : RankTwoVector := ![1, 0]

noncomputable def constantFirstSection :
    holomorphicSections (F := Fin 2 → ℂ) puncturedComplex :=
  ⟨fun _ => firstBasisVector,
    ⟨fun _ => firstBasisVector, differentiableOn_const _, fun _ => rfl⟩⟩

noncomputable def transformedFirstSection :
    holomorphicSections (F := Fin 2 → ℂ) puncturedComplex :=
  rankTwoTransition.toLinearEquiv constantFirstSection

lemma transformedFirstSection_apply (z : puncturedComplex) :
    transformedFirstSection.1 z = ![z.1, 0] := by
  rw [transformedFirstSection, MatrixFrameChange.toLinearEquiv_apply,
    matrixAt_rankTwoTransition]
  ext i
  fin_cases i <;>
    norm_num [firstBasisVector, constantFirstSection, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The transformed constant frame section is nonzero; evaluation at `z = 1`
gives first coordinate `1`. -/
lemma transformedFirstSection_ne_zero : transformedFirstSection ≠ 0 := by
  intro h
  let z : puncturedComplex := ⟨1, by norm_num [puncturedComplex]⟩
  have hval := congrArg (fun s : holomorphicSections (F := Fin 2 → ℂ) puncturedComplex =>
    s.1 z 0) h
  rw [transformedFirstSection_apply] at hval
  norm_num at hval

@[simp] lemma vectorDeriv_zero (p w : ChartPoint) :
    vectorDeriv (fun _ : ChartPoint => (0 : RankTwoVector)) p w = 0 := by
  ext i
  simp [vectorDeriv, entryDeriv]

/-! ## Non-vacuous instantiations of the general laws -/

/-- A constant section used to discharge every analytic hypothesis of the
commutator theorem explicitly. -/
def constSection (v : RankTwoVector) : ChartPoint → RankTwoVector := fun _ => v

@[simp] lemma vectorDeriv_constSection (v : RankTwoVector) (p w : ChartPoint) :
    vectorDeriv (constSection v) p w = 0 := by
  ext i
  simp [constSection, vectorDeriv, entryDeriv]

/-- The general commutator theorem instantiated on a constant section;
the resulting curvature is the nonzero matrix `diag(1, -1)`. -/
lemma connectionCurvature_nonflat_constSection (v : RankTwoVector) (p : ChartPoint) :
    connectionCurvature nonflatFirst nonflatSecond (constSection v) p =
      (!![1, 0; 0, -1] : RankTwoMatrix).mulVec v := by
  rw [← curvature_nonflat p]
  apply connectionCurvature_eq_curvature_mulVec
  · intro q i j
    simp [nonflatFirst, constCoeff]
  · intro q i j
    simp [nonflatSecond, constCoeff]
  · intro q i
    exact differentiableAt_const _
  · intro q i
    have h : (fun r => vectorDeriv (constSection v) r directionOne i) =
        (fun _ => (0 : ℂ)) := by
      funext r
      simp
    rw [h]
    exact differentiableAt_const _
  · intro q i
    have h : (fun r => vectorDeriv (constSection v) r directionTwo i) =
        (fun _ => (0 : ℂ)) := by
      funext r
      simp
    rw [h]
    exact differentiableAt_const _
  · simp [vectorDeriv_zero]

lemma gaugeCoeff_constCoeff (A : ChartPoint → RankTwoMatrix) (G H : RankTwoMatrix)
    (p v : ChartPoint) :
    gaugeCoeff A (constCoeff G) (constCoeff H) p v = H * A p * G := by
  simp [gaugeCoeff, constCoeff]

lemma gaugeSection_constCoeff (G : RankTwoMatrix) (v : RankTwoVector) :
    gaugeSection (constCoeff G) (constSection v) = constSection (G.mulVec v) := by
  rfl

/-- A concrete nontrivial instance of the general gauge identity. -/
lemma nablaWith_constantGauge_swap (A : ChartPoint → RankTwoMatrix)
    (v : RankTwoVector) (p w : ChartPoint) :
    nablaWith (swapMatrix * A p * swapMatrix) (constSection v) p w =
      swapMatrix.mulVec (nabla A (constSection (swapMatrix.mulVec v)) p w) := by
  have h := nablaWith_gaugeCoeff (A := A) (G := constCoeff swapMatrix)
    (Ginv := constCoeff swapMatrix) (s := constSection v) (p := p) (v := w)
    (by intro i j; exact differentiableAt_const _) (by intro i; exact differentiableAt_const _)
    swapMatrix_mul_self
  rw [gaugeCoeff_constCoeff, gaugeSection_constCoeff] at h
  exact h

lemma curvature_nonflat_swap (p : ChartPoint) :
    curvature (constantGauge nonflatFirst swapMatrix swapMatrix)
      (constantGauge nonflatSecond swapMatrix swapMatrix) p =
        swapMatrix * (!![1, 0; 0, -1] : RankTwoMatrix) * swapMatrix := by
  rw [curvature_constantGauge
    (by intro i j; simp [nonflatFirst, constCoeff])
    (by intro i j; simp [nonflatSecond, constCoeff])
    swapMatrix swapMatrix swapMatrix_mul_self,
    curvature_nonflat]

lemma curvature_nonflat_swap_value (p : ChartPoint) :
    curvature (constantGauge nonflatFirst swapMatrix swapMatrix)
      (constantGauge nonflatSecond swapMatrix swapMatrix) p =
        !![-1, 0; 0, 1] := by
  rw [curvature_nonflat_swap]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Swap conjugation sends the nonzero curvature to `diag(-1, 1)`, so the
transformed curvature is still nonzero. -/
lemma curvature_nonflat_swap_ne_zero (p : ChartPoint) :
    curvature (constantGauge nonflatFirst swapMatrix swapMatrix)
      (constantGauge nonflatSecond swapMatrix swapMatrix) p ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : RankTwoMatrix => M 0 0) h
  rw [curvature_nonflat_swap_value] at h00
  norm_num at h00

/-- The unitary swap gauge preserves metric compatibility of the flat example. -/
lemma flatFirst_swap_metric (p : ChartPoint) :
    StandardMetricCompatible (constantGauge flatFirst swapMatrix swapMatrix p) := by
  apply StandardMetricCompatible.of_skew
  change IsSkewHermitian (swapMatrix * skewMatrix * swapMatrix)
  exact isSkewHermitian_constantGauge skewMatrix_conjTranspose swapMatrix_conjTranspose.symm

end RankTwoChart

end Mochizuki
