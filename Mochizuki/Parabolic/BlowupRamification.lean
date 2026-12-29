module

public import Mochizuki.Parabolic.BlowupCharts
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Ring

/-!
# Derivative, area pullback and ramification of the two-chart blow-up

We compute the complex derivative of the two blow-down charts via `fderiv`:
on chart `U`, `(x,v) ↦ (x, x v)` has derivative
`(a,b) ↦ (a, v a + x b)`; on chart `V`, `(u,y) ↦ (u y, y)` has derivative
`(a,b) ↦ (y a + u b, b)`.

Consequently the pullback of the standard complex area form `dX ∧ dY` is
multiplied by `x` in chart `U` and by `y` in chart `V`.  The two factors glue as
`x = u y`, so the ramification divisor is exactly the exceptional divisor with
multiplicity one.  This is the chart-level canonical divisor formula
`K_{Bl} = π^* K + E` (or, equivalently, `π^* dX ∧ dY = x dx ∧ dv` and
`= y du ∧ dy`).  Away from the exceptional divisor the derivative is injective,
so the blow-down is an immersion on the complement.
-/

@[expose] public section

namespace Mochizuki.Blowup

open Complex

noncomputable section

/-- Derivative of the `U`-chart blow-down `(x,v) ↦ (x, x v)`. -/
theorem hasFDerivAt_chartUBlowdown (p : Chart) :
    HasFDerivAt chartUBlowdown
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        ((p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ) +
          (p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ))) p := by
  apply HasFDerivAt.prodMk
  · exact hasFDerivAt_fst
  · have h1 : HasFDerivAt (fun q : Chart => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : Chart => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
      hasFDerivAt_snd
    have hmul := h1.mul h2
    have hcomm : p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ =
        p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ + p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ :=
      add_comm _ _
    rw [hcomm] at hmul
    exact hmul

theorem fderiv_chartUBlowdown_apply (p : Chart) (v : ℂ × ℂ) :
    fderiv ℂ chartUBlowdown p v = (v.1, p.2 * v.1 + p.1 * v.2) := by
  rw [(hasFDerivAt_chartUBlowdown p).fderiv]
  simp [ContinuousLinearMap.prod_apply]

/-- Derivative of the `V`-chart blow-down `(u,y) ↦ (u y, y)`. -/
theorem hasFDerivAt_chartVBlowdown (q : Chart) :
    HasFDerivAt chartVBlowdown
      (((q.2 • ContinuousLinearMap.fst ℂ ℂ ℂ) +
          (q.1 • ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
        (ContinuousLinearMap.snd ℂ ℂ ℂ)) q := by
  apply HasFDerivAt.prodMk
  · have h1 : HasFDerivAt (fun p : Chart => p.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) q :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : Chart => p.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) q :=
      hasFDerivAt_snd
    have hmul := h1.mul h2
    have hcomm : q.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + q.2 • ContinuousLinearMap.fst ℂ ℂ ℂ =
        q.2 • ContinuousLinearMap.fst ℂ ℂ ℂ + q.1 • ContinuousLinearMap.snd ℂ ℂ ℂ :=
      add_comm _ _
    rw [hcomm] at hmul
    exact hmul
  · exact hasFDerivAt_snd

theorem fderiv_chartVBlowdown_apply (q : Chart) (v : ℂ × ℂ) :
    fderiv ℂ chartVBlowdown q v = (q.2 * v.1 + q.1 * v.2, v.2) := by
  rw [(hasFDerivAt_chartVBlowdown q).fderiv]
  simp [ContinuousLinearMap.prod_apply]

/-- The standard complex area pairing on the tangent space `ℂ × ℂ`:
`v ∧ w = v₁ w₂ - v₂ w₁`. -/
def stdArea (v w : ℂ × ℂ) : ℂ := v.1 * w.2 - v.2 * w.1

@[simp] theorem stdArea_standard_basis :
    stdArea ((1, 0) : ℂ × ℂ) (0, 1) = 1 := by
  simp [stdArea]

/-- Pullback of the complex area form under the `U`-chart blow-down: the
determinant is `x`. -/
theorem stdArea_fderiv_chartUBlowdown (p : Chart) (v w : ℂ × ℂ) :
    stdArea (fderiv ℂ chartUBlowdown p v) (fderiv ℂ chartUBlowdown p w) =
      p.1 * stdArea v w := by
  simp [stdArea, fderiv_chartUBlowdown_apply]
  ring

/-- Pullback of the complex area form under the `V`-chart blow-down: the
determinant is `y`. -/
theorem stdArea_fderiv_chartVBlowdown (q : Chart) (v w : ℂ × ℂ) :
    stdArea (fderiv ℂ chartVBlowdown q v) (fderiv ℂ chartVBlowdown q w) =
      q.2 * stdArea v w := by
  simp [stdArea, fderiv_chartVBlowdown_apply]
  ring

/-- The coordinate Jacobian determinant of a map `ℂ² → ℂ²`. -/
def coordinateJacobian (f : ℂ × ℂ → ℂ × ℂ) (p : ℂ × ℂ) : ℂ :=
  (fderiv ℂ f p (1, 0)).1 * (fderiv ℂ f p (0, 1)).2 -
    (fderiv ℂ f p (0, 1)).1 * (fderiv ℂ f p (1, 0)).2

theorem coordinateJacobian_chartUBlowdown (p : Chart) :
    coordinateJacobian chartUBlowdown p = p.1 := by
  simp [coordinateJacobian, fderiv_chartUBlowdown_apply]

theorem coordinateJacobian_chartVBlowdown (q : Chart) :
    coordinateJacobian chartVBlowdown q = q.2 := by
  simp [coordinateJacobian, fderiv_chartVBlowdown_apply]

/-- The two Jacobian factors glue as a section of `O(E)`: `x = u y`. -/
theorem coordinateJacobian_glue (p : Chart) (hp : p.2 ≠ 0) :
    coordinateJacobian chartUBlowdown p =
      (transitionUV p).1 * coordinateJacobian chartVBlowdown (transitionUV p) := by
  rw [coordinateJacobian_chartUBlowdown, coordinateJacobian_chartVBlowdown]
  exact exceptionalEquation_glue p hp

/-- The ramification divisor of the `U`-chart blow-down is the exceptional
divisor: the Jacobian vanishes exactly when `x = 0`. -/
theorem coordinateJacobian_chartUBlowdown_eq_zero_iff (p : Chart) :
    coordinateJacobian chartUBlowdown p = 0 ↔ p ∈ exceptionalU := by
  rw [coordinateJacobian_chartUBlowdown]
  rfl

theorem coordinateJacobian_chartVBlowdown_eq_zero_iff (q : Chart) :
    coordinateJacobian chartVBlowdown q = 0 ↔ q ∈ exceptionalV := by
  rw [coordinateJacobian_chartVBlowdown]
  rfl

/-- Away from the exceptional divisor, the `U`-chart blow-down derivative is
injective: it is an immersion there. -/
theorem fderiv_chartUBlowdown_injective_of_ne_zero (p : Chart)
    (hp : p.1 ≠ 0) :
    Function.Injective (fderiv ℂ chartUBlowdown p) := by
  intro v w h
  rw [fderiv_chartUBlowdown_apply, fderiv_chartUBlowdown_apply] at h
  injection h with h1 h2
  rw [h1] at h2
  have hmul : p.1 * v.2 = p.1 * w.2 := by
    calc
      p.1 * v.2 = (p.2 * w.1 + p.1 * v.2) - p.2 * w.1 := by ring
      _ = (p.2 * w.1 + p.1 * w.2) - p.2 * w.1 := by rw [h2]
      _ = p.1 * w.2 := by ring
  have h2eq : v.2 = w.2 := mul_left_cancel₀ hp hmul
  exact Prod.ext h1 h2eq

/-- Away from the exceptional divisor, the `V`-chart blow-down derivative is
injective. -/
theorem fderiv_chartVBlowdown_injective_of_ne_zero (q : Chart)
    (hq : q.2 ≠ 0) :
    Function.Injective (fderiv ℂ chartVBlowdown q) := by
  intro v w h
  rw [fderiv_chartVBlowdown_apply, fderiv_chartVBlowdown_apply] at h
  injection h with h1 h2
  rw [h2] at h1
  have hmul : q.2 * v.1 = q.2 * w.1 := by
    calc
      q.2 * v.1 = (q.2 * v.1 + q.1 * w.2) - q.1 * w.2 := by ring
      _ = (q.2 * w.1 + q.1 * w.2) - q.1 * w.2 := by rw [h1]
      _ = q.2 * w.1 := by ring
  have h1eq : v.1 = w.1 := mul_left_cancel₀ hq hmul
  exact Prod.ext h1eq h2

end

end Mochizuki.Blowup
