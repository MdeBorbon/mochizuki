module

public import Mochizuki.Parabolic.LineSubbundleDegree
public import Mochizuki.Parabolic.SurfaceStability
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Parabolic degree additivity for saturated line subsheaves

This module connects the explicit saturated line model of
`SaturatedSubsheaf`/`LineSubbundleDegree` to the finite parabolic degree
arithmetic of `SurfaceStability`.

On the fibre `ℂ²` at the divisor point `X = c`, we take the two-step flag
`Flag.twoStep ⊥ t` for a weight `t > 0` and divisor pairing `d`.  A saturated
line subbundle `S = ℂ[X]·(a,b)` with Bezout certificate `u a + v b = 1`
determines a one-dimensional fibre `fibreAt c (line a b)`.  Its ordinary
degree on `ℙ¹` is `-maxDeg a b`, and the quotient line has degree
`+maxDeg a b`; the sum is the degree zero of the trivial rank-two ambient
bundle.  SurfaceStability's parabolic-degree additivity then yields the
parabolic degree additivity for this genuine rank-one subsheaf.

No analytic metric, Chern class or stability theorem is asserted here.
The numbers are ordinary/parabolic degrees on this chart-level `ℙ¹` model.
-/

@[expose] public section

namespace Mochizuki.Parabolic.Saturated

open Polynomial

noncomputable section ParabolicDegree

/-- A finite filtered fibre model on `ℂ²` with one component, a bottom
two-step jump at weight `t > 0`, and divisor pairing `d`. -/
def pointParabolicModel (t d : ℝ) (ht : 0 < t) :
    FilteredFibreModel (Fin 2 → ℂ) Unit where
  flag _ := Flag.twoStep (⊥ : Submodule ℂ (Fin 2 → ℂ)) t ht
  divisorDegree _ := d

theorem pointParabolicModel_parabolicCorrection (t d : ℝ) (ht : 0 < t) :
    (pointParabolicModel t d ht).parabolicCorrection = t * 2 * d := by
  unfold FilteredFibreModel.parabolicCorrection pointParabolicModel
  rw [Fintype.sum_unique]
  rw [Flag.twoStep_bot_weightedRankSum (V := Fin 2 → ℂ) (M := ℝ) ht (fun _ => d)]
  simp [smul_eq_mul]

theorem pointParabolicModel_parabolicDegree (t d : ℝ) (ht : 0 < t)
    (ordinaryDegree : ℝ) :
    (pointParabolicModel t d ht).parabolicDegree ordinaryDegree =
      ordinaryDegree - t * 2 * d := by
  rw [FilteredFibreModel.parabolicDegree, pointParabolicModel_parabolicCorrection]

/-- The induced parabolic correction on the fibre line of a saturated
(Bezout) line subbundle is `t * d`. -/
theorem pointParabolicModel_induced_fibreLine_correction
    {a b u v : Poly} (huv : u * a + v * b = 1) (c : ℂ)
    (t d : ℝ) (ht : 0 < t) :
    ((pointParabolicModel t d ht).induced (fibreAt c (line a b))).parabolicCorrection =
      t * d := by
  unfold FilteredFibreModel.parabolicCorrection FilteredFibreModel.induced pointParabolicModel
  rw [Fintype.sum_unique]
  rw [FilteredFibreModel.twoStep_bot_comap_weightedRankSum
    (S := fibreAt c (line a b)) ht (fun _ => d)]
  rw [fibreAt_line_finrank ⟨u, v, huv⟩ c]
  simp [smul_eq_mul]

/-- The quotient of the fibre line also carries parabolic correction `t * d`. -/
theorem pointParabolicModel_quotient_fibreLine_correction
    {a b u v : Poly} (huv : u * a + v * b = 1) (c : ℂ)
    (t d : ℝ) (ht : 0 < t) :
    ((pointParabolicModel t d ht).quotient (fibreAt c (line a b))).parabolicCorrection =
      t * d := by
  have h := (pointParabolicModel t d ht).parabolicCorrection_induced_add_quotient
    (fibreAt c (line a b))
  rw [pointParabolicModel_induced_fibreLine_correction huv c t d ht,
    pointParabolicModel_parabolicCorrection] at h
  linarith

/-- **Parabolic degree additivity for saturated line subsheaves.**  The
ordinary degrees are the explicit degrees at infinity of the line and its
quotient, whose sum is zero. -/
theorem fibreLine_parabolicDegree_add
    {a b u v : Poly} (huv : u * a + v * b = 1) (c : ℂ)
    (t d : ℝ) (ht : 0 < t) :
    let P : FilteredFibreModel (Fin 2 → ℂ) Unit := pointParabolicModel t d ht
    let S : Submodule ℂ (Fin 2 → ℂ) := fibreAt c (line a b)
    (P.induced S).parabolicDegree (-(maxDeg a b : ℝ)) +
        (P.quotient S).parabolicDegree (maxDeg a b : ℝ) =
      P.parabolicDegree 0 := by
  dsimp only
  apply FilteredFibreModel.parabolicDegree_induced_add_quotient
  ring

/-! ### Explicit non-vacuous numbers -/

/-- The concrete filtered fibre model: weight `1/2`, divisor pairing `1`. -/
noncomputable def pointHalfModel : FilteredFibreModel (Fin 2 → ℂ) Unit :=
  pointParabolicModel (1 / 2) 1 (by norm_num)

theorem pointHalfModel_correction : pointHalfModel.parabolicCorrection = 1 := by
  unfold pointHalfModel
  rw [pointParabolicModel_parabolicCorrection]
  norm_num

theorem pointHalfModel_degree_zero : pointHalfModel.parabolicDegree 0 = -1 := by
  rw [FilteredFibreModel.parabolicDegree, pointHalfModel_correction]
  norm_num

/-- The fibre line of `ℂ[X]·(1, X²)` at `X = 0`. -/
noncomputable def fibreLineOneX2At0 : Submodule ℂ (Fin 2 → ℂ) :=
  fibreAt (0 : ℂ) (line (1 : Poly) (X ^ 2))

theorem fibreLineOneX2At0_finrank : Module.finrank ℂ fibreLineOneX2At0 = 1 :=
  fibreAt_line_finrank ⟨1, 0, by simp⟩ 0

theorem fibreLineOneX2At0_inducedCorrection :
    (pointHalfModel.induced fibreLineOneX2At0).parabolicCorrection = 1 / 2 := by
  unfold pointHalfModel fibreLineOneX2At0
  rw [pointParabolicModel_induced_fibreLine_correction (u := 1) (v := 0) (by simp)]
  norm_num

theorem fibreLineOneX2At0_quotientCorrection :
    (pointHalfModel.quotient fibreLineOneX2At0).parabolicCorrection = 1 / 2 := by
  unfold pointHalfModel fibreLineOneX2At0
  rw [pointParabolicModel_quotient_fibreLine_correction (u := 1) (v := 0) (by simp)]
  norm_num

theorem fibreLineOneX2At0_inducedDegree :
    (pointHalfModel.induced fibreLineOneX2At0).parabolicDegree (-2) = -5 / 2 := by
  rw [FilteredFibreModel.parabolicDegree, fibreLineOneX2At0_inducedCorrection]
  norm_num

theorem fibreLineOneX2At0_quotientDegree :
    (pointHalfModel.quotient fibreLineOneX2At0).parabolicDegree 2 = 3 / 2 := by
  rw [FilteredFibreModel.parabolicDegree, fibreLineOneX2At0_quotientCorrection]
  norm_num

/-- The nonzero numerical identity `-5/2 + 3/2 = -1` obtained from the
genuine saturated line `ℂ[X]·(1, X²)` and its torsion-free quotient. -/
theorem concrete_parabolicDegree_add :
    (pointHalfModel.induced fibreLineOneX2At0).parabolicDegree (-2) +
        (pointHalfModel.quotient fibreLineOneX2At0).parabolicDegree 2 =
      pointHalfModel.parabolicDegree 0 := by
  rw [fibreLineOneX2At0_inducedDegree, fibreLineOneX2At0_quotientDegree,
    pointHalfModel_degree_zero]
  norm_num

/-- Non-saturated line `ℂ[X]·(X, X²)`: its saturation is `ℂ[X]·(1, X)`, and
its degree at infinity differs by the degree of the torsion factor `X`. -/
theorem concrete_saturation_degree_change :
    lineDegree (X * 1 : Poly) (X * X) =
      lineDegree (1 : Poly) X - ((X : Poly).natDegree : ℤ) := by
  have h := lineDegree_saturation_change (a := (1 : Poly)) (b := X) (u := 1) (v := 0)
    (g := X) (by simp) polyX_ne_zero
  simpa using h

end ParabolicDegree

end Mochizuki.Parabolic.Saturated
