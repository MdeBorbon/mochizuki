module

public import Mochizuki.Parabolic.HolomorphicSheaf
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring

/-!
Higher-rank holomorphic frame changes on a chart.

A `MatrixFrameChange r U` stores a holomorphic `r × r` matrix of functions on
`U` together with a holomorphic inverse matrix, satisfying the two matrix
inverse identities pointwise.  It induces a complex-linear automorphism of
holomorphic sections of the trivial rank-`r` bundle.  The cocycle law holds
for matrix multiplication, extending `lineFrameChange_trans` from `r = 1` to
arbitrary rank.  Scalar and diagonal unit examples provide nonvacuous
instances.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Evaluation of a family of matrix entries at a point of the chart. -/
def matrixAt {r : ℕ} (G : Fin r → Fin r → E → ℂ) (x : E) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of (fun i j => G i j x)

/-- A holomorphic `r × r` change of frame on `U`, with explicitly supplied
holomorphic inverse matrix satisfying both pointwise inverse identities. -/
structure MatrixFrameChange (r : ℕ) (U : Set E) where
  G : Fin r → Fin r → E → ℂ
  Ginv : Fin r → Fin r → E → ℂ
  holo_G : ∀ i j, DifferentiableOn ℂ (G i j) U
  holo_Ginv : ∀ i j, DifferentiableOn ℂ (Ginv i j) U
  left_inv : ∀ x ∈ U, matrixAt Ginv x * matrixAt G x = 1
  right_inv : ∀ x ∈ U, matrixAt G x * matrixAt Ginv x = 1

namespace MatrixFrameChange

variable {r : ℕ} {U : Set E}

/-- The induced linear equivalence on holomorphic sections of the trivial
rank-`r` bundle. -/
noncomputable def toLinearEquiv (T : MatrixFrameChange r U) :
    holomorphicSections (F := Fin r → ℂ) U ≃ₗ[ℂ]
      holomorphicSections (F := Fin r → ℂ) U := by
  let mapWith (G : Fin r → Fin r → E → ℂ)
      (hG : ∀ i j, DifferentiableOn ℂ (G i j) U) :
      holomorphicSections (F := Fin r → ℂ) U →ₗ[ℂ]
        holomorphicSections (F := Fin r → ℂ) U :=
    { toFun := fun s =>
        ⟨fun x : U => (matrixAt G x.1).mulVec (s.1 x),
          by
            rcases s.2 with ⟨Sext, hS, hSe⟩
            refine ⟨fun x => (matrixAt G x).mulVec (Sext x), ?_, ?_⟩
            · apply differentiableOn_pi.2
              intro j
              have hsum : DifferentiableOn ℂ
                  (fun x => ∑ i : Fin r, G j i x * Sext x i) U := by
                have hsum' : DifferentiableOn ℂ
                    (∑ i ∈ Finset.univ, fun x =>
                      G j i x * Sext x i) U := by
                  refine DifferentiableOn.sum (u := Finset.univ) (𝕜 := ℂ)
                    (A := fun i x => G j i x * Sext x i) ?_
                  intro i _
                  exact (hG j i).mul ((differentiableOn_pi.1 hS) i)
                simpa [Finset.sum_fn] using hsum'
              simpa [matrixAt, Matrix.mulVec, dotProduct] using hsum
            · intro x
              funext j
              simp [matrixAt, Matrix.mulVec, dotProduct, hSe x]⟩
      map_add' := by
        intro s t
        apply Subtype.ext
        funext x
        change (matrixAt G x.1).mulVec (s.1 x + t.1 x) =
          (matrixAt G x.1).mulVec (s.1 x) + (matrixAt G x.1).mulVec (t.1 x)
        rw [Matrix.mulVec_add]
      map_smul' := by
        intro c s
        apply Subtype.ext
        funext x
        change (matrixAt G x.1).mulVec (c • s.1 x) =
          c • (matrixAt G x.1).mulVec (s.1 x)
        rw [Matrix.mulVec_smul] }
  let fwd := mapWith T.G T.holo_G
  let bwd := mapWith T.Ginv T.holo_Ginv
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    simp only [fwd, bwd, mapWith, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Subtype.coe_mk, LinearMap.id_apply]
    rw [Matrix.mulVec_mulVec, T.right_inv x.1 x.2, Matrix.one_mulVec]
  · apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    simp only [fwd, bwd, mapWith, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Subtype.coe_mk, LinearMap.id_apply]
    rw [Matrix.mulVec_mulVec, T.left_inv x.1 x.2, Matrix.one_mulVec]

@[simp] theorem toLinearEquiv_apply (T : MatrixFrameChange r U)
    (s : holomorphicSections (F := Fin r → ℂ) U) (x : U) :
    (T.toLinearEquiv s).1 x = (matrixAt T.G x.1).mulVec (s.1 x) := rfl

@[simp] theorem toLinearEquiv_symm_apply (T : MatrixFrameChange r U)
    (s : holomorphicSections (F := Fin r → ℂ) U) (x : U) :
    (T.toLinearEquiv.symm s).1 x = (matrixAt T.Ginv x.1).mulVec (s.1 x) := rfl

/-- Composition of two frame changes: forward matrix is `K * G`, inverse is
`G⁻¹ * K⁻¹`. -/
noncomputable def comp (G K : MatrixFrameChange r U) : MatrixFrameChange r U where
  G i j := fun x => ∑ l : Fin r, K.G i l x * G.G l j x
  Ginv i j := fun x => ∑ l : Fin r, G.Ginv i l x * K.Ginv l j x
  holo_G i j := by
    have h : DifferentiableOn ℂ
        (∑ l ∈ Finset.univ, fun x => K.G i l x * G.G l j x) U := by
      refine DifferentiableOn.sum (u := Finset.univ) (𝕜 := ℂ)
        (A := fun l x => K.G i l x * G.G l j x) ?_
      intro l _
      exact (K.holo_G i l).mul (G.holo_G l j)
    simpa [Finset.sum_fn] using h
  holo_Ginv i j := by
    have h : DifferentiableOn ℂ
        (∑ l ∈ Finset.univ, fun x => G.Ginv i l x * K.Ginv l j x) U := by
      refine DifferentiableOn.sum (u := Finset.univ) (𝕜 := ℂ)
        (A := fun l x => G.Ginv i l x * K.Ginv l j x) ?_
      intro l _
      exact (G.holo_Ginv i l).mul (K.holo_Ginv l j)
    simpa [Finset.sum_fn] using h
  left_inv := by
    intro x hx
    have hmat : matrixAt (fun i j => fun y => ∑ l : Fin r,
        G.Ginv i l y * K.Ginv l j y) x =
        matrixAt G.Ginv x * matrixAt K.Ginv x := by
      ext i j
      simp [matrixAt, Matrix.mul_apply]
    have hmatG : matrixAt (fun i j => fun y => ∑ l : Fin r,
        K.G i l y * G.G l j y) x =
        matrixAt K.G x * matrixAt G.G x := by
      ext i j
      simp [matrixAt, Matrix.mul_apply]
    rw [hmat, hmatG]
    calc
      (matrixAt G.Ginv x * matrixAt K.Ginv x) *
          (matrixAt K.G x * matrixAt G.G x) =
          matrixAt G.Ginv x * (matrixAt K.Ginv x * matrixAt K.G x) *
            matrixAt G.G x := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = matrixAt G.Ginv x * 1 * matrixAt G.G x := by
        rw [K.left_inv x hx]
      _ = 1 := by
        rw [Matrix.mul_one, G.left_inv x hx]
  right_inv := by
    intro x hx
    have hmat : matrixAt (fun i j => fun y => ∑ l : Fin r,
        K.G i l y * G.G l j y) x =
        matrixAt K.G x * matrixAt G.G x := by
      ext i j
      simp [matrixAt, Matrix.mul_apply]
    have hmatG : matrixAt (fun i j => fun y => ∑ l : Fin r,
        G.Ginv i l y * K.Ginv l j y) x =
        matrixAt G.Ginv x * matrixAt K.Ginv x := by
      ext i j
      simp [matrixAt, Matrix.mul_apply]
    rw [hmat, hmatG]
    calc
      (matrixAt K.G x * matrixAt G.G x) *
          (matrixAt G.Ginv x * matrixAt K.Ginv x) =
          matrixAt K.G x * (matrixAt G.G x * matrixAt G.Ginv x) *
            matrixAt K.Ginv x := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = matrixAt K.G x * 1 * matrixAt K.Ginv x := by
        rw [G.right_inv x hx]
      _ = 1 := by
        rw [Matrix.mul_one, K.right_inv x hx]

/-- Scalar unit frame change: the rank-`r` matrix `g(x) • 1`. -/
noncomputable def scalar (r : ℕ) (g : E → ℂ) (hg : DifferentiableOn ℂ g U)
    (hunit : ∀ x ∈ U, g x ≠ 0) : MatrixFrameChange r U where
  G i j := if i = j then g else 0
  Ginv i j := if i = j then g⁻¹ else 0
  holo_G i j := by
    by_cases h : i = j
    · simp [h, hg]
    · simp [h]
  holo_Ginv i j := by
    by_cases h : i = j
    · simp only [h, ite_true]
      simpa using hg.inv hunit
    · simp [h]
  left_inv := by
    intro x hx
    have hG : matrixAt (fun i j => if i = j then g else (0 : E → ℂ)) x =
        Matrix.diagonal (fun _ : Fin r => g x) := by
      ext a b
      by_cases h : a = b <;> simp [matrixAt, Matrix.diagonal, h]
    have hGinv : matrixAt (fun i j => if i = j then g⁻¹ else
        (0 : E → ℂ)) x = Matrix.diagonal (fun _ : Fin r => (g x)⁻¹) := by
      ext a b
      by_cases h : a = b <;> simp [matrixAt, Matrix.diagonal, h, Pi.inv_apply]
    rw [hGinv, hG, Matrix.diagonal_mul_diagonal]
    have hvec : (fun _ : Fin r => (g x)⁻¹ * g x) = fun _ => (1 : ℂ) := by
      funext i
      exact inv_mul_cancel₀ (hunit x hx)
    rw [hvec, Matrix.diagonal_one]
  right_inv := by
    intro x hx
    have hG : matrixAt (fun i j => if i = j then g else (0 : E → ℂ)) x =
        Matrix.diagonal (fun _ : Fin r => g x) := by
      ext a b
      by_cases h : a = b <;> simp [matrixAt, Matrix.diagonal, h]
    have hGinv : matrixAt (fun i j => if i = j then g⁻¹ else
        (0 : E → ℂ)) x = Matrix.diagonal (fun _ : Fin r => (g x)⁻¹) := by
      ext a b
      by_cases h : a = b <;> simp [matrixAt, Matrix.diagonal, h, Pi.inv_apply]
    rw [hG, hGinv, Matrix.diagonal_mul_diagonal]
    have hvec : (fun _ : Fin r => g x * (g x)⁻¹) = fun _ => (1 : ℂ) := by
      funext i
      exact mul_inv_cancel₀ (hunit x hx)
    rw [hvec, Matrix.diagonal_one]

/-- Diagonal holomorphic frame change with independent nonzero units on the
diagonal. -/
noncomputable def diagonal {r : ℕ} {U : Set E}
    (g : Fin r → E → ℂ) (hg : ∀ i, DifferentiableOn ℂ (g i) U)
    (hunit : ∀ i, ∀ x ∈ U, g i x ≠ 0) : MatrixFrameChange r U where
  G i j := if i = j then g i else 0
  Ginv i j := if i = j then (g i)⁻¹ else 0
  holo_G i j := by
    by_cases h : i = j
    · subst h
      simpa using hg i
    · simp [h]
  holo_Ginv i j := by
    by_cases h : i = j
    · subst h
      simpa [Pi.inv_apply] using (hg i).inv (hunit i)
    · simp [h]
  left_inv := by
    intro x hx
    have hG : matrixAt (fun i j => if i = j then g i else (0 : E → ℂ)) x =
        Matrix.diagonal (fun i : Fin r => g i x) := by
      ext a b
      by_cases h : a = b <;> simp [matrixAt, Matrix.diagonal, h]
    have hGinv : matrixAt (fun i j => if i = j then (g i)⁻¹ else
        (0 : E → ℂ)) x = Matrix.diagonal (fun i : Fin r => (g i x)⁻¹) := by
      ext a b
      by_cases h : a = b <;> simp [matrixAt, Matrix.diagonal, h, Pi.inv_apply]
    rw [hGinv, hG, Matrix.diagonal_mul_diagonal]
    have hvec : (fun i : Fin r => (g i x)⁻¹ * g i x) = fun _ => (1 : ℂ) := by
      funext i
      exact inv_mul_cancel₀ (hunit i x hx)
    rw [hvec, Matrix.diagonal_one]
  right_inv := by
    intro x hx
    have hG : matrixAt (fun i j => if i = j then g i else (0 : E → ℂ)) x =
        Matrix.diagonal (fun i : Fin r => g i x) := by
      ext a b
      by_cases h : a = b <;> simp [matrixAt, Matrix.diagonal, h]
    have hGinv : matrixAt (fun i j => if i = j then (g i)⁻¹ else
        (0 : E → ℂ)) x = Matrix.diagonal (fun i : Fin r => (g i x)⁻¹) := by
      ext a b
      by_cases h : a = b <;> simp [matrixAt, Matrix.diagonal, h, Pi.inv_apply]
    rw [hG, hGinv, Matrix.diagonal_mul_diagonal]
    have hvec : (fun i : Fin r => g i x * (g i x)⁻¹) = fun _ => (1 : ℂ) := by
      funext i
      exact mul_inv_cancel₀ (hunit i x hx)
    rw [hvec, Matrix.diagonal_one]

/-- The cocycle law for composed higher-rank frame changes. -/
theorem toLinearEquiv_trans (G K : MatrixFrameChange r U) :
    (G.toLinearEquiv).trans (K.toLinearEquiv) =
      (G.comp K).toLinearEquiv := by
  apply LinearEquiv.ext
  intro s
  apply Subtype.ext
  funext x
  change (matrixAt K.G x.1).mulVec ((matrixAt G.G x.1).mulVec (s.1 x)) =
    (matrixAt (G.comp K).G x.1).mulVec (s.1 x)
  have hmat : matrixAt (G.comp K).G x.1 =
      matrixAt K.G x.1 * matrixAt G.G x.1 := by
    ext i j
    simp only [matrixAt, Matrix.of_apply, Matrix.mul_apply]
    rfl
  rw [hmat, ← Matrix.mulVec_mulVec]

end MatrixFrameChange

end Mochizuki
