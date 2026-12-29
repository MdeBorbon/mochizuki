module

public import Mochizuki.Parabolic.TwoCoordinateLogForms
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mochizuki.Parabolic.VectorBundleSheaf

/-!
# Analytic transition laws for logarithmic one-forms on a two-coordinate SNC chart

On the chart `(z,w) ∈ ℂ × ℂ` with divisor `{z w = 0}`, a logarithmic one-form is
`B₁ dz/z + B₂ dw/w`.  Under a coordinate change preserving the two coordinate
axes,

  `z' = z u₁(z,w)`,   `w' = w u₂(z,w)`,

the coefficient pair pulls back by a `2 × 2` matrix `sncLogMatrix u₁ u₂`.
This file proves:

* the explicit matrix/vector formula for `unitPullbackFirst/Second`;
* the matrix is the identity at the origin, so its determinant there is `1`,
  which recovers the invariance of the ordered residue pair;
* a chain rule for the two partial derivatives under the unit change;
* the cocycle law `sncLogMatrix (φ_u ∘ φ_v) = sncLogMatrix φ_v * (sncLogMatrix φ_u ∘ φ_v)`;
* composition of pullbacks of coefficient pairs;
* explicit non-vacuous examples: constant scaling, a shear and its inverse, and
  the resulting matrix product identity on the overlap `{1 + a w ≠ 0}`.
-/

@[expose] public section

namespace Mochizuki

noncomputable section

open Filter Topology

/-- The matrix of the pullback of logarithmic one-forms under the
normal-crossing coordinate change `(z,w) ↦ (z u₁(z,w), w u₂(z,w))`. -/
noncomputable def sncLogMatrix (u1 u2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 + p.1 * partialZ1 u1 p / u1 p,
      p.1 * partialZ1 u2 p / u2 p;
     p.2 * partialZ2 u1 p / u1 p,
      1 + p.2 * partialZ2 u2 p / u2 p]

@[simp] theorem sncLogMatrix_apply_zero_zero (u1 u2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    sncLogMatrix u1 u2 p 0 0 = 1 + p.1 * partialZ1 u1 p / u1 p := by
  simp [sncLogMatrix]

@[simp] theorem sncLogMatrix_apply_zero_one (u1 u2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    sncLogMatrix u1 u2 p 0 1 = p.1 * partialZ1 u2 p / u2 p := by
  simp [sncLogMatrix]

@[simp] theorem sncLogMatrix_apply_one_zero (u1 u2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    sncLogMatrix u1 u2 p 1 0 = p.2 * partialZ2 u1 p / u1 p := by
  simp [sncLogMatrix]

@[simp] theorem sncLogMatrix_apply_one_one (u1 u2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    sncLogMatrix u1 u2 p 1 1 = 1 + p.2 * partialZ2 u2 p / u2 p := by
  simp [sncLogMatrix]

/-- At the crossing point `(0,0)` every coordinate-dependent correction term
vanishes, so the pullback matrix is the identity. -/
theorem sncLogMatrix_origin (u1 u2 : ℂ × ℂ → ℂ) :
    sncLogMatrix u1 u2 (0, 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sncLogMatrix]

/-- In particular the determinant of the logarithmic Jacobian at the crossing
point is `1`. -/
theorem det_sncLogMatrix_origin (u1 u2 : ℂ × ℂ → ℂ) :
    (sncLogMatrix u1 u2 (0, 0)).det = 1 := by
  rw [sncLogMatrix_origin]
  exact Matrix.det_one

/-- Coefficientwise relation between the explicit pullback pair of
`TwoCoordinateLogForms` and the logarithmic Jacobian matrix. -/
theorem unitPullbackPair_eq_mulVec (u1 u2 B1 B2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    ![(unitPullbackPair u1 u2 B1 B2 p).1, (unitPullbackPair u1 u2 B1 B2 p).2] =
      (sncLogMatrix u1 u2 p).mulVec
        ![B1 (sncUnitMap u1 u2 p), B2 (sncUnitMap u1 u2 p)] := by
  funext i
  fin_cases i
  · simp [unitPullbackPair, unitPullbackFirst, sncLogMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  · simp [unitPullbackPair, unitPullbackSecond, sncLogMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring

/-- The matrix formula at the crossing point recovers the existing residue
invariance `logResidue2_unitPullback` of `TwoCoordinateLogForms`. -/
theorem unitPullbackPair_origin (u1 u2 B1 B2 : ℂ × ℂ → ℂ) :
    unitPullbackPair u1 u2 B1 B2 (0, 0) = logResidue2 B1 B2 := by
  have hm := unitPullbackPair_eq_mulVec u1 u2 B1 B2 (0, 0)
  rw [sncLogMatrix_origin] at hm
  have hmap0 : sncUnitMap u1 u2 (0, 0) = (0, 0) := by
    simp [sncUnitMap]
  rw [hmap0] at hm
  have h0 := congrFun hm 0
  have h1 := congrFun hm 1
  apply Prod.ext
  · simpa [Matrix.one_mulVec, logResidue2] using h0
  · simpa [Matrix.one_mulVec, logResidue2] using h1


/-- Coordinate partial derivative of a product of two functions on the chart. -/
theorem partialZ1_mul {f g : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hf : DifferentiableAt ℂ f p) (hg : DifferentiableAt ℂ g p) :
    partialZ1 (fun q => f q * g q) p = partialZ1 f p * g p + f p * partialZ1 g p := by
  unfold partialZ1
  have hf1 : DifferentiableAt ℂ (fun t : ℂ => f (t, p.2)) p.1 :=
    hf.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hg1 : DifferentiableAt ℂ (fun t : ℂ => g (t, p.2)) p.1 :=
    hg.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have h := deriv_mul hf1 hg1
  have hfun : ((fun t : ℂ => f (t, p.2)) * (fun t : ℂ => g (t, p.2))) =
      (fun t : ℂ => f (t, p.2) * g (t, p.2)) := rfl
  rw [hfun] at h
  exact h

theorem partialZ2_mul {f g : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hf : DifferentiableAt ℂ f p) (hg : DifferentiableAt ℂ g p) :
    partialZ2 (fun q => f q * g q) p = partialZ2 f p * g p + f p * partialZ2 g p := by
  unfold partialZ2
  have hf1 : DifferentiableAt ℂ (fun t : ℂ => f (p.1, t)) p.2 :=
    hf.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have hg1 : DifferentiableAt ℂ (fun t : ℂ => g (p.1, t)) p.2 :=
    hg.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have h := deriv_mul hf1 hg1
  have hfun : ((fun t : ℂ => f (p.1, t)) * (fun t : ℂ => g (p.1, t))) =
      (fun t : ℂ => f (p.1, t) * g (p.1, t)) := rfl
  rw [hfun] at h
  exact h

/-- Partial derivatives at a point in terms of the complex Fréchet derivative. -/
theorem partialZ1_eq_fderiv {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hF : DifferentiableAt ℂ F p) :
    partialZ1 F p = fderiv ℂ F p (1, 0) := by
  unfold partialZ1
  let c : ℂ → ℂ × ℂ := fun t => (t, p.2)
  have hc : HasDerivAt c (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hcomp : HasDerivAt (F ∘ c) (fderiv ℂ F p (1, 0)) p.1 :=
    hF.hasFDerivAt.comp_hasDerivAt p.1 hc
  have hfun : (fun t : ℂ => F (t, p.2)) = F ∘ c := rfl
  rw [hfun, hcomp.deriv]

theorem partialZ2_eq_fderiv {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hF : DifferentiableAt ℂ F p) :
    partialZ2 F p = fderiv ℂ F p (0, 1) := by
  unfold partialZ2
  let c : ℂ → ℂ × ℂ := fun t => (p.1, t)
  have hc : HasDerivAt c (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hcomp : HasDerivAt (F ∘ c) (fderiv ℂ F p (0, 1)) p.2 :=
    hF.hasFDerivAt.comp_hasDerivAt p.2 hc
  have hfun : (fun t : ℂ => F (p.1, t)) = F ∘ c := rfl
  rw [hfun, hcomp.deriv]

theorem fderiv_prod_apply {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hF : DifferentiableAt ℂ F p) (v : ℂ × ℂ) :
    fderiv ℂ F p v = v.1 * partialZ1 F p + v.2 * partialZ2 F p := by
  have hv : v = (v.1, (0:ℂ)) + (0, v.2) := by ext <;> simp
  calc
    fderiv ℂ F p v = fderiv ℂ F p ((v.1, (0:ℂ)) + (0, v.2)) := by rw [← hv]
    _ = fderiv ℂ F p (v.1, 0) + fderiv ℂ F p (0, v.2) := map_add _ _ _
    _ = v.1 * fderiv ℂ F p (1, 0) + v.2 * fderiv ℂ F p (0, 1) := by
      congr 1
      · have h : (v.1, (0:ℂ)) = v.1 • ((1:ℂ), (0:ℂ)) := by ext <;> simp
        rw [h, map_smul]; simp [smul_eq_mul]
      · have h : ((0:ℂ), v.2) = v.2 • ((0:ℂ), (1:ℂ)) := by ext <;> simp
        rw [h, map_smul]; simp [smul_eq_mul]
    _ = v.1 * partialZ1 F p + v.2 * partialZ2 F p := by
      rw [← partialZ1_eq_fderiv hF, ← partialZ2_eq_fderiv hF]

/-- Chain rule for the first partial derivative under a normal-crossing unit
change `(z,w) ↦ (z u₁, w u₂)`. -/
theorem partialZ1_sncUnitMap_comp {F u1 u2 : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hF : DifferentiableAt ℂ F (sncUnitMap u1 u2 p))
    (hu1 : DifferentiableAt ℂ u1 p) (hu2 : DifferentiableAt ℂ u2 p) :
    partialZ1 (fun q => F (sncUnitMap u1 u2 q)) p =
      (u1 p + p.1 * partialZ1 u1 p) * partialZ1 F (sncUnitMap u1 u2 p) +
      (p.2 * partialZ1 u2 p) * partialZ2 F (sncUnitMap u1 u2 p) := by
  let c : ℂ → ℂ × ℂ := fun t => sncUnitMap u1 u2 (t, p.2)
  have hsu1 : DifferentiableAt ℂ (fun t : ℂ => u1 (t, p.2)) p.1 :=
    hu1.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hsu2 : DifferentiableAt ℂ (fun t : ℂ => u2 (t, p.2)) p.1 :=
    hu2.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have h1 : HasDerivAt (fun t : ℂ => t * u1 (t, p.2))
      (u1 p + p.1 * partialZ1 u1 p) p.1 := by
    have h := (hasDerivAt_id p.1).mul hsu1.hasDerivAt
    rw [show (id * fun t : ℂ => u1 (t, p.2)) = (fun t : ℂ => t * u1 (t, p.2)) from rfl] at h
    simpa [partialZ1, add_comm] using h
  have h2 : HasDerivAt (fun t : ℂ => p.2 * u2 (t, p.2))
      (p.2 * partialZ1 u2 p) p.1 := by
    have h := hsu2.hasDerivAt.const_mul p.2
    simpa [partialZ1] using h
  have hc : HasDerivAt c
      (u1 p + p.1 * partialZ1 u1 p, p.2 * partialZ1 u2 p) p.1 :=
    h1.prodMk h2
  have hcomp : HasDerivAt (F ∘ c)
      (fderiv ℂ F (sncUnitMap u1 u2 p)
        (u1 p + p.1 * partialZ1 u1 p, p.2 * partialZ1 u2 p)) p.1 :=
    hF.hasFDerivAt.comp_hasDerivAt p.1 hc
  have hfun : (fun t : ℂ => F (sncUnitMap u1 u2 (t, p.2))) = F ∘ c := rfl
  rw [show partialZ1 (fun q => F (sncUnitMap u1 u2 q)) p =
      deriv (fun t : ℂ => F (sncUnitMap u1 u2 (t, p.2))) p.1 from rfl]
  rw [hfun, hcomp.deriv, fderiv_prod_apply hF]

/-- Chain rule for the second partial derivative under a normal-crossing unit
change. -/
theorem partialZ2_sncUnitMap_comp {F u1 u2 : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hF : DifferentiableAt ℂ F (sncUnitMap u1 u2 p))
    (hu1 : DifferentiableAt ℂ u1 p) (hu2 : DifferentiableAt ℂ u2 p) :
    partialZ2 (fun q => F (sncUnitMap u1 u2 q)) p =
      (p.1 * partialZ2 u1 p) * partialZ1 F (sncUnitMap u1 u2 p) +
      (u2 p + p.2 * partialZ2 u2 p) * partialZ2 F (sncUnitMap u1 u2 p) := by
  let c : ℂ → ℂ × ℂ := fun t => sncUnitMap u1 u2 (p.1, t)
  have hsu1 : DifferentiableAt ℂ (fun t : ℂ => u1 (p.1, t)) p.2 :=
    hu1.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have hsu2 : DifferentiableAt ℂ (fun t : ℂ => u2 (p.1, t)) p.2 :=
    hu2.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have h1 : HasDerivAt (fun t : ℂ => p.1 * u1 (p.1, t))
      (p.1 * partialZ2 u1 p) p.2 := by
    have h := hsu1.hasDerivAt.const_mul p.1
    simpa [partialZ2] using h
  have h2 : HasDerivAt (fun t : ℂ => t * u2 (p.1, t))
      (u2 p + p.2 * partialZ2 u2 p) p.2 := by
    have h := (hasDerivAt_id p.2).mul hsu2.hasDerivAt
    rw [show (id * fun t : ℂ => u2 (p.1, t)) = (fun t : ℂ => t * u2 (p.1, t)) from rfl] at h
    simpa [partialZ2, add_comm] using h
  have hc : HasDerivAt c
      (p.1 * partialZ2 u1 p, u2 p + p.2 * partialZ2 u2 p) p.2 :=
    h1.prodMk h2
  have hcomp : HasDerivAt (F ∘ c)
      (fderiv ℂ F (sncUnitMap u1 u2 p)
        (p.1 * partialZ2 u1 p, u2 p + p.2 * partialZ2 u2 p)) p.2 :=
    hF.hasFDerivAt.comp_hasDerivAt p.2 hc
  have hfun : (fun t : ℂ => F (sncUnitMap u1 u2 (p.1, t))) = F ∘ c := rfl
  rw [show partialZ2 (fun q => F (sncUnitMap u1 u2 q)) p =
      deriv (fun t : ℂ => F (sncUnitMap u1 u2 (p.1, t))) p.2 from rfl]
  rw [hfun, hcomp.deriv, fderiv_prod_apply hF]

/-!
## Composition and cocycle law
-/

/-- First unit of a composite normal-crossing change
`φ_u ∘ φ_v`, where `φ_u(q) = (q₁ u₁(q), q₂ u₂(q))`. -/
def sncComposeUnit1 (u1 v1 v2 : ℂ × ℂ → ℂ) (q : ℂ × ℂ) : ℂ :=
  v1 q * u1 (sncUnitMap v1 v2 q)

/-- Second unit of a composite normal-crossing change. -/
def sncComposeUnit2 (u2 v1 v2 : ℂ × ℂ → ℂ) (q : ℂ × ℂ) : ℂ :=
  v2 q * u2 (sncUnitMap v1 v2 q)

/-- The composite coordinate map is again a normal-crossing unit change. -/
theorem sncUnitMap_comp_apply (u1 u2 v1 v2 : ℂ × ℂ → ℂ) (q : ℂ × ℂ) :
    sncUnitMap u1 u2 (sncUnitMap v1 v2 q) =
      sncUnitMap (sncComposeUnit1 u1 v1 v2) (sncComposeUnit2 u2 v1 v2) q := by
  apply Prod.ext <;> simp [sncUnitMap, sncComposeUnit1, sncComposeUnit2, mul_assoc]

theorem sncUnitMap_differentiableAt {v1 v2 : ℂ × ℂ → ℂ} {q : ℂ × ℂ}
    (hv1 : DifferentiableAt ℂ v1 q) (hv2 : DifferentiableAt ℂ v2 q) :
    DifferentiableAt ℂ (sncUnitMap v1 v2) q := by
  apply DifferentiableAt.prodMk
  · exact differentiableAt_fst.mul hv1
  · exact differentiableAt_snd.mul hv2

theorem partialZ1_sncComposeUnit1 {u1 v1 v2 : ℂ × ℂ → ℂ} {q : ℂ × ℂ}
    (hu1 : DifferentiableAt ℂ u1 (sncUnitMap v1 v2 q))
    (hv1 : DifferentiableAt ℂ v1 q) (hv2 : DifferentiableAt ℂ v2 q) :
    partialZ1 (sncComposeUnit1 u1 v1 v2) q =
      partialZ1 v1 q * u1 (sncUnitMap v1 v2 q) +
        v1 q * ((v1 q + q.1 * partialZ1 v1 q) * partialZ1 u1 (sncUnitMap v1 v2 q) +
          (q.2 * partialZ1 v2 q) * partialZ2 u1 (sncUnitMap v1 v2 q)) := by
  have hdiff : DifferentiableAt ℂ (fun r => u1 (sncUnitMap v1 v2 r)) q :=
    hu1.comp q (sncUnitMap_differentiableAt hv1 hv2)
  have hmul := partialZ1_mul (f := v1) (g := fun r => u1 (sncUnitMap v1 v2 r)) hv1 hdiff
  change partialZ1 (fun r => v1 r * u1 (sncUnitMap v1 v2 r)) q = _
  rw [hmul, partialZ1_sncUnitMap_comp hu1 hv1 hv2]

theorem partialZ2_sncComposeUnit1 {u1 v1 v2 : ℂ × ℂ → ℂ} {q : ℂ × ℂ}
    (hu1 : DifferentiableAt ℂ u1 (sncUnitMap v1 v2 q))
    (hv1 : DifferentiableAt ℂ v1 q) (hv2 : DifferentiableAt ℂ v2 q) :
    partialZ2 (sncComposeUnit1 u1 v1 v2) q =
      partialZ2 v1 q * u1 (sncUnitMap v1 v2 q) +
        v1 q * ((q.1 * partialZ2 v1 q) * partialZ1 u1 (sncUnitMap v1 v2 q) +
          (v2 q + q.2 * partialZ2 v2 q) * partialZ2 u1 (sncUnitMap v1 v2 q)) := by
  have hdiff : DifferentiableAt ℂ (fun r => u1 (sncUnitMap v1 v2 r)) q :=
    hu1.comp q (sncUnitMap_differentiableAt hv1 hv2)
  have hmul := partialZ2_mul (f := v1) (g := fun r => u1 (sncUnitMap v1 v2 r)) hv1 hdiff
  change partialZ2 (fun r => v1 r * u1 (sncUnitMap v1 v2 r)) q = _
  rw [hmul, partialZ2_sncUnitMap_comp hu1 hv1 hv2]

theorem partialZ1_sncComposeUnit2 {u2 v1 v2 : ℂ × ℂ → ℂ} {q : ℂ × ℂ}
    (hu2 : DifferentiableAt ℂ u2 (sncUnitMap v1 v2 q))
    (hv1 : DifferentiableAt ℂ v1 q) (hv2 : DifferentiableAt ℂ v2 q) :
    partialZ1 (sncComposeUnit2 u2 v1 v2) q =
      partialZ1 v2 q * u2 (sncUnitMap v1 v2 q) +
        v2 q * ((v1 q + q.1 * partialZ1 v1 q) * partialZ1 u2 (sncUnitMap v1 v2 q) +
          (q.2 * partialZ1 v2 q) * partialZ2 u2 (sncUnitMap v1 v2 q)) := by
  have hdiff : DifferentiableAt ℂ (fun r => u2 (sncUnitMap v1 v2 r)) q :=
    hu2.comp q (sncUnitMap_differentiableAt hv1 hv2)
  have hmul := partialZ1_mul (f := v2) (g := fun r => u2 (sncUnitMap v1 v2 r)) hv2 hdiff
  change partialZ1 (fun r => v2 r * u2 (sncUnitMap v1 v2 r)) q = _
  rw [hmul, partialZ1_sncUnitMap_comp hu2 hv1 hv2]

theorem partialZ2_sncComposeUnit2 {u2 v1 v2 : ℂ × ℂ → ℂ} {q : ℂ × ℂ}
    (hu2 : DifferentiableAt ℂ u2 (sncUnitMap v1 v2 q))
    (hv1 : DifferentiableAt ℂ v1 q) (hv2 : DifferentiableAt ℂ v2 q) :
    partialZ2 (sncComposeUnit2 u2 v1 v2) q =
      partialZ2 v2 q * u2 (sncUnitMap v1 v2 q) +
        v2 q * ((q.1 * partialZ2 v1 q) * partialZ1 u2 (sncUnitMap v1 v2 q) +
          (v2 q + q.2 * partialZ2 v2 q) * partialZ2 u2 (sncUnitMap v1 v2 q)) := by
  have hdiff : DifferentiableAt ℂ (fun r => u2 (sncUnitMap v1 v2 r)) q :=
    hu2.comp q (sncUnitMap_differentiableAt hv1 hv2)
  have hmul := partialZ2_mul (f := v2) (g := fun r => u2 (sncUnitMap v1 v2 r)) hv2 hdiff
  change partialZ2 (fun r => v2 r * u2 (sncUnitMap v1 v2 r)) q = _
  rw [hmul, partialZ2_sncUnitMap_comp hu2 hv1 hv2]

/-- **Cocycle law for the logarithmic coordinate-change matrix.**  For two
successive normal-crossing unit changes, the pullback matrix of the composite
is the product of the two pullback matrices evaluated at the intermediate
point. -/
theorem sncLogMatrix_cocycle
    {u1 u2 v1 v2 : ℂ × ℂ → ℂ} {q : ℂ × ℂ}
    (hu1 : DifferentiableAt ℂ u1 (sncUnitMap v1 v2 q))
    (hu2 : DifferentiableAt ℂ u2 (sncUnitMap v1 v2 q))
    (hv1 : DifferentiableAt ℂ v1 q) (hv2 : DifferentiableAt ℂ v2 q)
    (hv1ne : v1 q ≠ 0) (hv2ne : v2 q ≠ 0)
    (hu1ne : u1 (sncUnitMap v1 v2 q) ≠ 0)
    (hu2ne : u2 (sncUnitMap v1 v2 q) ≠ 0) :
    sncLogMatrix (sncComposeUnit1 u1 v1 v2) (sncComposeUnit2 u2 v1 v2) q =
      sncLogMatrix v1 v2 q * sncLogMatrix u1 u2 (sncUnitMap v1 v2 q) := by
  set p := sncUnitMap v1 v2 q
  have hU1 := partialZ1_sncComposeUnit1 (u1 := u1) (v1 := v1) (v2 := v2)
    (q := q) hu1 hv1 hv2
  have hU2 := partialZ2_sncComposeUnit1 (u1 := u1) (v1 := v1) (v2 := v2)
    (q := q) hu1 hv1 hv2
  have hV1 := partialZ1_sncComposeUnit2 (u2 := u2) (v1 := v1) (v2 := v2)
    (q := q) hu2 hv1 hv2
  have hV2 := partialZ2_sncComposeUnit2 (u2 := u2) (v1 := v1) (v2 := v2)
    (q := q) hu2 hv1 hv2
  have hcomp1 : sncComposeUnit1 u1 v1 v2 q = v1 q * u1 p := rfl
  have hcomp2 : sncComposeUnit2 u2 v1 v2 q = v2 q * u2 p := rfl
  have hu1ne' : u1 (q.1 * v1 q, q.2 * v2 q) ≠ 0 := by
    simpa [p, sncUnitMap] using hu1ne
  have hu2ne' : u2 (q.1 * v1 q, q.2 * v2 q) ≠ 0 := by
    simpa [p, sncUnitMap] using hu2ne
  ext i j
  fin_cases i <;> fin_cases j
  · simp [sncLogMatrix, Matrix.mul_apply, Fin.sum_univ_two, hU1, hcomp1, p, sncUnitMap]
    field_simp [hv1ne, hv2ne, hu1ne']
    ring
  · simp [sncLogMatrix, Matrix.mul_apply, Fin.sum_univ_two, hV1, hcomp1, hcomp2, p, sncUnitMap]
    field_simp [hv1ne, hv2ne, hu2ne']
    ring
  · simp [sncLogMatrix, Matrix.mul_apply, Fin.sum_univ_two, hU2, hcomp1, p, sncUnitMap]
    field_simp [hv1ne, hv2ne, hu1ne']
    ring
  · simp [sncLogMatrix, Matrix.mul_apply, Fin.sum_univ_two, hV2, hcomp2, p, sncUnitMap]
    field_simp [hv2ne, hu2ne']
    ring

/-- **Composition of pullbacks.**  Pulling back a coefficient pair for `φ_u`
and then for `φ_v` is the pullback for the composite `φ_u ∘ φ_v`. -/
theorem unitPullbackPair_comp
    {u1 u2 v1 v2 B1 B2 : ℂ × ℂ → ℂ} {q : ℂ × ℂ}
    (hu1 : DifferentiableAt ℂ u1 (sncUnitMap v1 v2 q))
    (hu2 : DifferentiableAt ℂ u2 (sncUnitMap v1 v2 q))
    (hv1 : DifferentiableAt ℂ v1 q) (hv2 : DifferentiableAt ℂ v2 q)
    (hv1ne : v1 q ≠ 0) (hv2ne : v2 q ≠ 0)
    (hu1ne : u1 (sncUnitMap v1 v2 q) ≠ 0)
    (hu2ne : u2 (sncUnitMap v1 v2 q) ≠ 0) :
    unitPullbackPair v1 v2
        (fun r => (unitPullbackPair u1 u2 B1 B2 r).1)
        (fun r => (unitPullbackPair u1 u2 B1 B2 r).2) q =
      unitPullbackPair (sncComposeUnit1 u1 v1 v2) (sncComposeUnit2 u2 v1 v2) B1 B2 q := by
  have hL := unitPullbackPair_eq_mulVec v1 v2
    (fun r => (unitPullbackPair u1 u2 B1 B2 r).1)
    (fun r => (unitPullbackPair u1 u2 B1 B2 r).2) q
  have hU := unitPullbackPair_eq_mulVec u1 u2 B1 B2 (sncUnitMap v1 v2 q)
  have hR := unitPullbackPair_eq_mulVec (sncComposeUnit1 u1 v1 v2)
    (sncComposeUnit2 u2 v1 v2) B1 B2 q
  have hcomp := sncLogMatrix_cocycle (u1 := u1) (u2 := u2) (v1 := v1) (v2 := v2)
    (q := q) hu1 hu2 hv1 hv2 hv1ne hv2ne hu1ne hu2ne
  have hmap := sncUnitMap_comp_apply u1 u2 v1 v2 q
  have hvec :
      ![ (unitPullbackPair v1 v2
            (fun r => (unitPullbackPair u1 u2 B1 B2 r).1)
            (fun r => (unitPullbackPair u1 u2 B1 B2 r).2) q).1,
         (unitPullbackPair v1 v2
            (fun r => (unitPullbackPair u1 u2 B1 B2 r).1)
            (fun r => (unitPullbackPair u1 u2 B1 B2 r).2) q).2 ] =
      ![ (unitPullbackPair (sncComposeUnit1 u1 v1 v2)
            (sncComposeUnit2 u2 v1 v2) B1 B2 q).1,
         (unitPullbackPair (sncComposeUnit1 u1 v1 v2)
            (sncComposeUnit2 u2 v1 v2) B1 B2 q).2 ] := by
    rw [hL, hU, Matrix.mulVec_mulVec, ← hcomp, hmap, ← hR]
  apply Prod.ext
  · simpa using congrFun hvec 0
  · simpa using congrFun hvec 1


/-!
## Concrete coordinate changes and non-vacuity tests
-/

/-- The constant unit `1`. -/
def sncUnitOne : ℂ × ℂ → ℂ := fun _ => 1

@[simp] theorem partialZ1_sncUnitOne (p : ℂ × ℂ) : partialZ1 sncUnitOne p = 0 := by
  simp [partialZ1, sncUnitOne]

@[simp] theorem partialZ2_sncUnitOne (p : ℂ × ℂ) : partialZ2 sncUnitOne p = 0 := by
  simp [partialZ2, sncUnitOne]

/-- A constant unit `c`. -/
def sncUnitConst (c : ℂ) : ℂ × ℂ → ℂ := fun _ => c

@[simp] theorem partialZ1_const (c : ℂ) (p : ℂ × ℂ) :
    partialZ1 (sncUnitConst c) p = 0 := by
  simp [partialZ1, sncUnitConst]

@[simp] theorem partialZ2_const (c : ℂ) (p : ℂ × ℂ) :
    partialZ2 (sncUnitConst c) p = 0 := by
  simp [partialZ2, sncUnitConst]

/-- Constant rescaling of the two coordinates produces the identity
logarithmic Jacobian: `d(c z)/(c z) = dz/z` and `d(c' w)/(c' w) = dw/w`. -/
theorem sncLogMatrix_const (c1 c2 : ℂ) (p : ℂ × ℂ) :
    sncLogMatrix (sncUnitConst c1) (sncUnitConst c2) p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sncLogMatrix]

/-- The explicit pullback pair of `TwoCoordinateLogForms` agrees with the
existing `scalePullback` under constant scaling. -/
theorem unitPullbackPair_const (c1 c2 : ℂ) (B1 B2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    unitPullbackPair (sncUnitConst c1) (sncUnitConst c2) B1 B2 p =
      scalePullback c1 c2 B1 B2 p := by
  apply Prod.ext <;>
    simp [unitPullbackPair, unitPullbackFirst, unitPullbackSecond, scalePullback,
      sncScaleMap, sncUnitMap, sncUnitConst, mul_comm]

/-- The shear unit `u₁(z,w) = 1 + a w`, `u₂ = 1`. -/
def sncShearUnit (a : ℂ) : ℂ × ℂ → ℂ := fun p => 1 + a * p.2

/-- The inverse shear unit `u₁(z,w) = (1 + a w)⁻¹`, `u₂ = 1` on the overlap
`1 + a w ≠ 0`. -/
def sncShearUnitInv (a : ℂ) : ℂ × ℂ → ℂ := fun p => (1 + a * p.2)⁻¹

@[simp] theorem partialZ1_sncShearUnit (a : ℂ) (p : ℂ × ℂ) :
    partialZ1 (sncShearUnit a) p = 0 := by
  simp [partialZ1, sncShearUnit]

@[simp] theorem partialZ2_sncShearUnit (a : ℂ) (p : ℂ × ℂ) :
    partialZ2 (sncShearUnit a) p = a := by
  unfold partialZ2 sncShearUnit
  have h1 : HasDerivAt (fun t : ℂ => a * t) a p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul a
  have h : HasDerivAt (fun t : ℂ => 1 + a * t) a p.2 := h1.const_add 1
  exact h.deriv

@[simp] theorem partialZ1_sncShearUnitInv (a : ℂ) (p : ℂ × ℂ) :
    partialZ1 (sncShearUnitInv a) p = 0 := by
  simp [partialZ1, sncShearUnitInv]

theorem partialZ2_sncShearUnitInv (a : ℂ) (p : ℂ × ℂ) (h : 1 + a * p.2 ≠ 0) :
    partialZ2 (sncShearUnitInv a) p = -a / (1 + a * p.2) ^ 2 := by
  unfold partialZ2 sncShearUnitInv
  have h1 : HasDerivAt (fun t : ℂ => a * t) a p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul a
  have hbase : HasDerivAt (fun t : ℂ => 1 + a * t) a p.2 := h1.const_add 1
  have hinv : HasDerivAt (fun t : ℂ => (1 + a * t)⁻¹) (-a / (1 + a * p.2) ^ 2) p.2 := by
    have h' := hbase.inv h
    convert h' using 1
  exact hinv.deriv

/-- Logarithmic Jacobian of the shear `z' = z(1 + a w)`, `w' = w`: a unipotent
lower triangular matrix with mixed term `a w / (1 + a w)`. -/
theorem sncLogMatrix_shear (a : ℂ) (p : ℂ × ℂ) (_h : 1 + a * p.2 ≠ 0) :
    sncLogMatrix (sncShearUnit a) sncUnitOne p =
      !![1, 0; a * p.2 / (1 + a * p.2), 1] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [sncLogMatrix, sncShearUnit, sncUnitOne]
  · simp [sncLogMatrix, sncShearUnit, sncUnitOne]
  · simp [sncLogMatrix, sncShearUnit, sncUnitOne]
    ring
  · simp [sncLogMatrix, sncShearUnit, sncUnitOne]

/-- Logarithmic Jacobian of the inverse shear on the overlap. -/
theorem sncLogMatrix_shearInv (a : ℂ) (p : ℂ × ℂ) (h : 1 + a * p.2 ≠ 0) :
    sncLogMatrix (sncShearUnitInv a) sncUnitOne p =
      !![1, 0; -a * p.2 / (1 + a * p.2), 1] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [sncLogMatrix, sncShearUnitInv, sncUnitOne]
  · simp [sncLogMatrix, sncShearUnitInv, sncUnitOne]
  · simp [sncLogMatrix, sncShearUnitInv, sncUnitOne, partialZ2_sncShearUnitInv a p h]
    field_simp [h]
  · simp [sncLogMatrix, sncShearUnitInv, sncUnitOne]

/-- The shear matrix and the inverse-shear matrix are mutual inverses on the
overlap `1 + a w ≠ 0`. -/
theorem sncLogMatrix_shear_mul_inv (a : ℂ) (p : ℂ × ℂ) (h : 1 + a * p.2 ≠ 0) :
    sncLogMatrix (sncShearUnit a) sncUnitOne p *
        sncLogMatrix (sncShearUnitInv a) sncUnitOne p = 1 := by
  rw [sncLogMatrix_shear a p h, sncLogMatrix_shearInv a p h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [h]
  ring

theorem sncLogMatrix_shearInv_mul (a : ℂ) (p : ℂ × ℂ) (h : 1 + a * p.2 ≠ 0) :
    sncLogMatrix (sncShearUnitInv a) sncUnitOne p *
        sncLogMatrix (sncShearUnit a) sncUnitOne p = 1 := by
  rw [sncLogMatrix_shear a p h, sncLogMatrix_shearInv a p h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [h]
  ring

/-- The shear pullback changes the second coefficient by the mixed term,
nontrivially. -/
theorem unitPullbackPair_shear (a : ℂ) (B1 B2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (h : 1 + a * p.2 ≠ 0) :
    unitPullbackPair (sncShearUnit a) sncUnitOne B1 B2 p =
      (B1 (sncUnitMap (sncShearUnit a) sncUnitOne p),
        B2 (sncUnitMap (sncShearUnit a) sncUnitOne p) +
          (a * p.2 / (1 + a * p.2)) *
            B1 (sncUnitMap (sncShearUnit a) sncUnitOne p)) := by
  have hm := unitPullbackPair_eq_mulVec (sncShearUnit a) sncUnitOne B1 B2 p
  rw [sncLogMatrix_shear a p h] at hm
  have h0 := congrFun hm 0
  have h1 := congrFun hm 1
  apply Prod.ext
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  · have h1' : (unitPullbackPair (sncShearUnit a) sncUnitOne B1 B2 p).2 =
        B1 (sncUnitMap (sncShearUnit a) sncUnitOne p) * (a * p.2 / (1 + a * p.2)) +
          B2 (sncUnitMap (sncShearUnit a) sncUnitOne p) := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h1
    rw [h1']
    ring

/-- The shear logarithmic Jacobian is genuinely non-identity. -/
theorem sncLogMatrix_shear_nontrivial :
    sncLogMatrix (sncShearUnit 1) sncUnitOne (0, 1) ≠ 1 := by
  intro h
  have h10 := congrFun (congrFun h (1 : Fin 2)) (0 : Fin 2)
  rw [sncLogMatrix_shear 1 (0, 1) (by norm_num)] at h10
  simp at h10


/-!
## Transition matrix on holomorphic log-form sections

The shear on the overlap `U = {1 + a w ≠ 0}` packages into the existing
`MatrixFrameChange` API of `VectorBundleSheaf`, hence acts as a linear
equivalence on holomorphic sections of the trivial rank-two sheaf of
logarithmic one-form coefficients.
-/

/-- The overlap where the shear `z' = z(1 + a w)` and its inverse are both
defined. -/
def sncShearOverlap (a : ℂ) : Set (ℂ × ℂ) := {p | 1 + a * p.2 ≠ 0}

theorem isOpen_sncShearOverlap (a : ℂ) : IsOpen (sncShearOverlap a) := by
  have hcont : Continuous (fun p : ℂ × ℂ => 1 + a * p.2) :=
    continuous_const.add (continuous_const.mul continuous_snd)
  have hpre : (fun p : ℂ × ℂ => 1 + a * p.2) ⁻¹' {y : ℂ | y ≠ 0} = sncShearOverlap a := by
    ext p
    simp [sncShearOverlap]
  rw [← hpre]
  exact hcont.isOpen_preimage _ isOpen_ne

theorem differentiableOn_shearMixed (a : ℂ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => a * p.2 / (1 + a * p.2)) (sncShearOverlap a) := by
  have hden : DifferentiableOn ℂ (fun p : ℂ × ℂ => 1 + a * p.2) (sncShearOverlap a) :=
    (differentiableOn_const 1).add ((differentiableOn_const a).mul differentiableOn_snd)
  have hinv : DifferentiableOn ℂ (fun p : ℂ × ℂ => (1 + a * p.2)⁻¹) (sncShearOverlap a) :=
    hden.inv (fun p hp => hp)
  have hnum : DifferentiableOn ℂ (fun p : ℂ × ℂ => a * p.2) (sncShearOverlap a) :=
    (differentiableOn_const a).mul differentiableOn_snd
  have hmul := hnum.mul hinv
  apply hmul.congr
  intro p hp
  simp [Pi.mul_apply, div_eq_mul_inv]

theorem differentiableOn_shearMixedNeg (a : ℂ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => -a * p.2 / (1 + a * p.2)) (sncShearOverlap a) := by
  have hden : DifferentiableOn ℂ (fun p : ℂ × ℂ => 1 + a * p.2) (sncShearOverlap a) :=
    (differentiableOn_const 1).add ((differentiableOn_const a).mul differentiableOn_snd)
  have hinv : DifferentiableOn ℂ (fun p : ℂ × ℂ => (1 + a * p.2)⁻¹) (sncShearOverlap a) :=
    hden.inv (fun p hp => hp)
  have hnum : DifferentiableOn ℂ (fun p : ℂ × ℂ => -a * p.2) (sncShearOverlap a) :=
    (differentiableOn_const (-a)).mul differentiableOn_snd
  have hmul := hnum.mul hinv
  apply hmul.congr
  intro p hp
  simp [Pi.mul_apply, div_eq_mul_inv]

/-- Forward matrix entries of the shear as a `2 × 2` matrix of functions. -/
noncomputable def sncShearFrameG (a : ℂ) : Fin 2 → Fin 2 → (ℂ × ℂ) → ℂ :=
  fun i j p =>
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then a * p.2 / (1 + a * p.2) else 1)

/-- Inverse matrix entries of the shear. -/
noncomputable def sncShearFrameGinv (a : ℂ) : Fin 2 → Fin 2 → (ℂ × ℂ) → ℂ :=
  fun i j p =>
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then -a * p.2 / (1 + a * p.2) else 1)

theorem matrixAt_sncShearFrameG (a : ℂ) (p : ℂ × ℂ) :
    matrixAt (sncShearFrameG a) p = sncLogMatrix (sncShearUnit a) sncUnitOne p := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [matrixAt, sncShearFrameG, sncLogMatrix, sncShearUnit, sncUnitOne]
    · have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      simp [matrixAt, sncShearFrameG, sncLogMatrix, sncShearUnit, sncUnitOne]
  · have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    by_cases hj : j = 0
    · subst hj
      simp [matrixAt, sncShearFrameG, sncLogMatrix, sncShearUnit, sncUnitOne, hi]
      ring
    · have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      simp [matrixAt, sncShearFrameG, sncLogMatrix, sncShearUnit, sncUnitOne, hi]

theorem matrixAt_sncShearFrameGinv (a : ℂ) (p : ℂ × ℂ) (hp : 1 + a * p.2 ≠ 0) :
    matrixAt (sncShearFrameGinv a) p = sncLogMatrix (sncShearUnitInv a) sncUnitOne p := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [matrixAt, sncShearFrameGinv, sncLogMatrix, sncShearUnitInv, sncUnitOne]
    · have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      simp [matrixAt, sncShearFrameGinv, sncLogMatrix, sncShearUnitInv, sncUnitOne]
  · have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    by_cases hj : j = 0
    · subst hj
      simp [matrixAt, sncShearFrameGinv, sncLogMatrix, sncShearUnitInv, sncUnitOne, hi,
        partialZ2_sncShearUnitInv a p hp]
      field_simp [hp]
    · have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      simp [matrixAt, sncShearFrameGinv, sncLogMatrix, sncShearUnitInv, sncUnitOne, hi]

theorem differentiableOn_sncShearFrameG (a : ℂ) :
    ∀ i j, DifferentiableOn ℂ (sncShearFrameG a i j) (sncShearOverlap a) := by
  intro i j
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · have h : sncShearFrameG a i j = fun _ : ℂ × ℂ => (1 : ℂ) := by
        funext p; simp [sncShearFrameG, hi, hj]
      rw [h]; exact differentiableOn_const 1
    · have h : sncShearFrameG a i j = fun _ : ℂ × ℂ => (0 : ℂ) := by
        funext p; simp [sncShearFrameG, hi, hj]
      rw [h]; exact differentiableOn_const 0
  · by_cases hj : j = 0
    · have h : sncShearFrameG a i j = fun p : ℂ × ℂ => a * p.2 / (1 + a * p.2) := by
        funext p; simp [sncShearFrameG, hi, hj]
      rw [h]; exact differentiableOn_shearMixed a
    · have h : sncShearFrameG a i j = fun _ : ℂ × ℂ => (1 : ℂ) := by
        funext p; simp [sncShearFrameG, hi, hj]
      rw [h]; exact differentiableOn_const 1

theorem differentiableOn_sncShearFrameGinv (a : ℂ) :
    ∀ i j, DifferentiableOn ℂ (sncShearFrameGinv a i j) (sncShearOverlap a) := by
  intro i j
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · have h : sncShearFrameGinv a i j = fun _ : ℂ × ℂ => (1 : ℂ) := by
        funext p; simp [sncShearFrameGinv, hi, hj]
      rw [h]; exact differentiableOn_const 1
    · have h : sncShearFrameGinv a i j = fun _ : ℂ × ℂ => (0 : ℂ) := by
        funext p; simp [sncShearFrameGinv, hi, hj]
      rw [h]; exact differentiableOn_const 0
  · by_cases hj : j = 0
    · have h : sncShearFrameGinv a i j = fun p : ℂ × ℂ => -a * p.2 / (1 + a * p.2) := by
        funext p; simp [sncShearFrameGinv, hi, hj]
      rw [h]; exact differentiableOn_shearMixedNeg a
    · have h : sncShearFrameGinv a i j = fun _ : ℂ × ℂ => (1 : ℂ) := by
        funext p; simp [sncShearFrameGinv, hi, hj]
      rw [h]; exact differentiableOn_const 1

/-- The shear transition packaged as a holomorphic matrix frame change on the
overlap `U = {1 + a w ≠ 0}`. -/
noncomputable def sncShearFrameChange (a : ℂ) :
    MatrixFrameChange 2 (sncShearOverlap a) where
  G := sncShearFrameG a
  Ginv := sncShearFrameGinv a
  holo_G := differentiableOn_sncShearFrameG a
  holo_Ginv := differentiableOn_sncShearFrameGinv a
  left_inv := by
    intro x hx
    rw [matrixAt_sncShearFrameGinv a x hx, matrixAt_sncShearFrameG]
    exact sncLogMatrix_shearInv_mul a x hx
  right_inv := by
    intro x hx
    rw [matrixAt_sncShearFrameG, matrixAt_sncShearFrameGinv a x hx]
    exact sncLogMatrix_shear_mul_inv a x hx

/-- Induced linear equivalence on holomorphic sections of the rank-two local
logarithmic cotangent sheaf on the overlap. -/
noncomputable def sncShearSectionEquiv (a : ℂ) :
    holomorphicSections (F := Fin 2 → ℂ) (sncShearOverlap a) ≃ₗ[ℂ]
      holomorphicSections (F := Fin 2 → ℂ) (sncShearOverlap a) :=
  (sncShearFrameChange a).toLinearEquiv

/-- Pointwise formula for the section action: it is multiplication by the
logarithmic Jacobian matrix `sncLogMatrix`. -/
theorem sncShearSectionEquiv_apply (a : ℂ)
    (s : holomorphicSections (F := Fin 2 → ℂ) (sncShearOverlap a))
    (x : sncShearOverlap a) :
    (sncShearSectionEquiv a s).1 x =
      (sncLogMatrix (sncShearUnit a) sncUnitOne x.1).mulVec (s.1 x) := by
  change ((sncShearFrameChange a).toLinearEquiv s).1 x = _
  rw [MatrixFrameChange.toLinearEquiv_apply]
  have hG : matrixAt (sncShearFrameChange a).G x.1 =
      sncLogMatrix (sncShearUnit a) sncUnitOne x.1 := by
    change matrixAt (sncShearFrameG a) x.1 = _
    exact matrixAt_sncShearFrameG a x.1
  rw [hG]


theorem det_sncLogMatrix_shear (a : ℂ) (p : ℂ × ℂ) (h : 1 + a * p.2 ≠ 0) :
    (sncLogMatrix (sncShearUnit a) sncUnitOne p).det = 1 := by
  rw [sncLogMatrix_shear a p h]
  simp [Matrix.det_fin_two]

/-- The inverse transition packaged as a holomorphic matrix frame change on the
same overlap. -/
noncomputable def sncShearFrameChangeInv (a : ℂ) :
    MatrixFrameChange 2 (sncShearOverlap a) where
  G := sncShearFrameGinv a
  Ginv := sncShearFrameG a
  holo_G := differentiableOn_sncShearFrameGinv a
  holo_Ginv := differentiableOn_sncShearFrameG a
  left_inv := by
    intro x hx
    rw [matrixAt_sncShearFrameG, matrixAt_sncShearFrameGinv a x hx]
    exact sncLogMatrix_shear_mul_inv a x hx
  right_inv := by
    intro x hx
    rw [matrixAt_sncShearFrameGinv a x hx, matrixAt_sncShearFrameG]
    exact sncLogMatrix_shearInv_mul a x hx

/-- The section equivalence of the inverse frame change is the inverse of the
forward section equivalence. -/
theorem sncShearSectionEquiv_symm_eq (a : ℂ) :
    (sncShearSectionEquiv a).symm =
      (sncShearFrameChangeInv a).toLinearEquiv := by
  apply LinearEquiv.ext
  intro s
  apply Subtype.ext
  funext x
  change ((sncShearFrameChange a).toLinearEquiv.symm s).1 x =
    ((sncShearFrameChangeInv a).toLinearEquiv s).1 x
  rw [MatrixFrameChange.toLinearEquiv_symm_apply, MatrixFrameChange.toLinearEquiv_apply]
  congr 1


end

end Mochizuki
