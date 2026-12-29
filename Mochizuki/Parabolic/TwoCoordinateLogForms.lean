module

public import Mochizuki.Parabolic.TwoCoordinateLogConnection
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FieldSimp

/-!
Two-coordinate logarithmic forms and simple-normal-crossing coordinate changes.

A pair `(B₁, B₂)` represents the logarithmic form
`B₁(z,w) dz/z + B₂(z,w) dw/w`.  Under a normal-crossing change
`z' = z * u₁`, `w' = w * u₂` with nonzero units, the pullback coefficient pair
has the explicit rational expression `unitPullbackFirst`/`unitPullbackSecond`.
At the origin all `z` and `w` factors in the correction terms vanish, so the
ordered pair of residues `(B₁(0,0), B₂(0,0))` is invariant.  For holomorphic
units and holomorphic partial derivatives of the units, the pullback
coefficients are again holomorphic.
-/

@[expose] public section

namespace Mochizuki

noncomputable section

open Filter Topology

/-- The normal-crossing coordinate change `(z,w) ↦ (z u₁(z,w), w u₂(z,w))`. -/
def sncUnitMap (u1 u2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 * u1 p, p.2 * u2 p)

/-- First pullback coefficient of `B₁ dz/z + B₂ dw/w` under
`(z,w) ↦ (z u₁, w u₂)`. -/
noncomputable def unitPullbackFirst (u1 u2 B1 B2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  let w := sncUnitMap u1 u2 p
  B1 w * (1 + p.1 * partialZ1 u1 p / u1 p) +
    B2 w * (p.1 * partialZ1 u2 p / u2 p)

/-- Second pullback coefficient of `B₁ dz/z + B₂ dw/w` under
`(z,w) ↦ (z u₁, w u₂)`. -/
noncomputable def unitPullbackSecond (u1 u2 B1 B2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  let w := sncUnitMap u1 u2 p
  B1 w * (p.2 * partialZ2 u1 p / u1 p) +
    B2 w * (1 + p.2 * partialZ2 u2 p / u2 p)

/-- The pulled-back coefficient pair. -/
noncomputable def unitPullbackPair (u1 u2 B1 B2 : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (unitPullbackFirst u1 u2 B1 B2 p, unitPullbackSecond u1 u2 B1 B2 p)

/-- Ordered residue pair of a two-component logarithmic form at the crossing
point. -/
def logResidue2 (B1 B2 : ℂ × ℂ → ℂ) : ℂ × ℂ := (B1 (0, 0), B2 (0, 0))

/-- The first pulled-back coefficient has pullback residue `B₁(0,0)`; all
correction terms contain a factor of the coordinate. -/
@[simp] theorem unitPullbackFirst_origin (u1 u2 B1 B2 : ℂ × ℂ → ℂ) :
    unitPullbackFirst u1 u2 B1 B2 (0, 0) = B1 (0, 0) := by
  simp [unitPullbackFirst, sncUnitMap]

/-- The second pulled-back coefficient has pullback residue `B₂(0,0)`. -/
@[simp] theorem unitPullbackSecond_origin (u1 u2 B1 B2 : ℂ × ℂ → ℂ) :
    unitPullbackSecond u1 u2 B1 B2 (0, 0) = B2 (0, 0) := by
  simp [unitPullbackSecond, sncUnitMap]

/-- **Residue invariance at a normal crossing.**  The ordered residue pair is
unchanged by `z' = z u₁`, `w' = w u₂` (no nonzero assumption on the units at
the origin is needed for this value identity). -/
@[simp] theorem logResidue2_unitPullback (u1 u2 B1 B2 : ℂ × ℂ → ℂ) :
    logResidue2 (unitPullbackFirst u1 u2 B1 B2) (unitPullbackSecond u1 u2 B1 B2) =
      logResidue2 B1 B2 := by
  simp [logResidue2]

/-- Constant diagonal scaling of the two coordinates. -/
def sncScaleMap (c1 c2 : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (c1 * p.1, c2 * p.2)

/-- Pullback coefficient pair under constant scaling.  Since
`d(c_i z_i)/(c_i z_i) = dz_i/z_i`, the coefficients simply compose with the
scaling map. -/
noncomputable def scalePullback (c1 c2 : ℂ) (B1 B2 : ℂ × ℂ → ℂ) :
    ℂ × ℂ → ℂ × ℂ :=
  fun p => (B1 (sncScaleMap c1 c2 p), B2 (sncScaleMap c1 c2 p))

@[simp] theorem scalePullback_origin (c1 c2 : ℂ) (B1 B2 : ℂ × ℂ → ℂ) :
    scalePullback c1 c2 B1 B2 (0, 0) = (B1 (0, 0), B2 (0, 0)) := by
  simp [scalePullback, sncScaleMap]

theorem scalePullback_residue (c1 c2 : ℂ) (B1 B2 : ℂ × ℂ → ℂ) :
    logResidue2 (fun p => (scalePullback c1 c2 B1 B2 p).1)
        (fun p => (scalePullback c1 c2 B1 B2 p).2) =
      logResidue2 B1 B2 := by
  simp [logResidue2, scalePullback, sncScaleMap]

theorem sncScaleMap_differentiable (c1 c2 : ℂ) :
    Differentiable ℂ (sncScaleMap c1 c2) := by
  apply Differentiable.prodMk
  · exact (differentiable_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).const_mul c1
  · exact (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).const_mul c2

theorem scalePullback_differentiable {c1 c2 : ℂ} {B1 B2 : ℂ × ℂ → ℂ}
    (hB1 : Differentiable ℂ B1) (hB2 : Differentiable ℂ B2) :
    Differentiable ℂ (fun p => (scalePullback c1 c2 B1 B2 p).1) ∧
      Differentiable ℂ (fun p => (scalePullback c1 c2 B1 B2 p).2) := by
  constructor
  · exact hB1.comp (sncScaleMap_differentiable c1 c2)
  · exact hB2.comp (sncScaleMap_differentiable c1 c2)

/-- Holomorphy of the two pullback coefficients under holomorphic units with
holomorphic first partial derivatives.  The units are assumed nonzero at every
point, which makes each reciprocal term differentiable on the chart. -/
theorem unitPullback_differentiable {u1 u2 B1 B2 : ℂ × ℂ → ℂ}
    (hB1 : Differentiable ℂ B1) (hB2 : Differentiable ℂ B2)
    (hu1 : Differentiable ℂ u1) (hu2 : Differentiable ℂ u2)
    (hu1_1 : Differentiable ℂ (partialZ1 u1))
    (hu1_2 : Differentiable ℂ (partialZ2 u1))
    (hu2_1 : Differentiable ℂ (partialZ1 u2))
    (hu2_2 : Differentiable ℂ (partialZ2 u2))
    (hu1_ne : ∀ p, u1 p ≠ 0) (hu2_ne : ∀ p, u2 p ≠ 0) :
    Differentiable ℂ (unitPullbackFirst u1 u2 B1 B2) ∧
      Differentiable ℂ (unitPullbackSecond u1 u2 B1 B2) := by
  have hmap : Differentiable ℂ (sncUnitMap u1 u2) := by
    apply Differentiable.prodMk
    · exact differentiable_fst.mul hu1
    · exact differentiable_snd.mul hu2
  have hB1map : Differentiable ℂ (fun p => B1 (sncUnitMap u1 u2 p)) :=
    hB1.comp hmap
  have hB2map : Differentiable ℂ (fun p => B2 (sncUnitMap u1 u2 p)) :=
    hB2.comp hmap
  have hinv1 : Differentiable ℂ (fun p => (u1 p)⁻¹) := hu1.inv hu1_ne
  have hinv2 : Differentiable ℂ (fun p => (u2 p)⁻¹) := hu2.inv hu2_ne
  have hterm11 : Differentiable ℂ
      (fun p => 1 + p.1 * partialZ1 u1 p / u1 p) := by
    have h : Differentiable ℂ (fun p => p.1 * partialZ1 u1 p * (u1 p)⁻¹) :=
      (differentiable_fst.mul hu1_1).mul hinv1
    have hconst : Differentiable ℂ (fun _ : ℂ × ℂ => (1 : ℂ)) := differentiable_const 1
    have hsum := hconst.add h
    simpa [div_eq_mul_inv] using hsum
  have hterm21 : Differentiable ℂ
      (fun p => p.1 * partialZ1 u2 p / u2 p) := by
    have h : Differentiable ℂ (fun p => p.1 * partialZ1 u2 p * (u2 p)⁻¹) :=
      (differentiable_fst.mul hu2_1).mul hinv2
    simpa [div_eq_mul_inv] using h
  have hterm12 : Differentiable ℂ
      (fun p => p.2 * partialZ2 u1 p / u1 p) := by
    have h : Differentiable ℂ (fun p => p.2 * partialZ2 u1 p * (u1 p)⁻¹) :=
      (differentiable_snd.mul hu1_2).mul hinv1
    simpa [div_eq_mul_inv] using h
  have hterm22 : Differentiable ℂ
      (fun p => 1 + p.2 * partialZ2 u2 p / u2 p) := by
    have h : Differentiable ℂ (fun p => p.2 * partialZ2 u2 p * (u2 p)⁻¹) :=
      (differentiable_snd.mul hu2_2).mul hinv2
    have hconst : Differentiable ℂ (fun _ : ℂ × ℂ => (1 : ℂ)) := differentiable_const 1
    have hsum := hconst.add h
    simpa [div_eq_mul_inv] using hsum
  constructor
  · unfold unitPullbackFirst
    exact (hB1map.mul hterm11).add (hB2map.mul hterm21)
  · unfold unitPullbackSecond
    exact (hB1map.mul hterm12).add (hB2map.mul hterm22)

end

end Mochizuki
