module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mochizuki.Parabolic.LogConnectionLattice

/-!
One-coordinate logarithmic forms `B(z) dz/z` and a coordinate change with a
simple zero `w = φ(z) = z u(z)` (`u(0) ≠ 0`).  The pullback coefficient is
`B(z) φ(z)/(z φ'(z)) = B(z) u(z)/φ'(z)`, which is holomorphic at `0` when
`B` and `u` are, and its value at `0` is `B(0)`: the residue is invariant
under a change of uniformizer.  This is the one-variable local form of the
residue sequence in Plan B item 4.
-/

@[expose] public section

namespace Mochizuki

/-- A one-coordinate holomorphic map with a simple zero at `0`, written as
`φ(z) = z * u(z)`. -/
def simpleZeroCoord (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * u z

/-- Pullback coefficient of `B(z) dz/z` under `w = z u(z) z`.  At a regular
point `z ≠ 0` this is `B(z) * φ(z)/(z * φ'(z)) = B(z) * u(z) / φ'(z)`. -/
noncomputable def logPullbackCoeff (B u : ℂ → ℂ) (z : ℂ) : ℂ :=
  B z * u z / deriv (simpleZeroCoord u) z

theorem deriv_simpleZeroCoord_zero {u : ℂ → ℂ} (hu : DifferentiableAt ℂ u 0) :
    deriv (simpleZeroCoord u) 0 = u 0 := by
  change deriv (fun z : ℂ => z * u z) 0 = u 0
  have h := deriv_mul (differentiableAt_id (x := (0 : ℂ))) hu
  have hfun : (id * u : ℂ → ℂ) = fun z => z * u z := by
    funext z
    rfl
  rw [hfun] at h
  simpa using h

/-- The pullback coefficient has the same residue at `0` whenever `u(0) ≠ 0`. -/
theorem logResidue_pullback {B u : ℂ → ℂ}
    (hu : DifferentiableAt ℂ u 0) (hu0 : u 0 ≠ 0) :
    logResidue (logPullbackCoeff B u) = logResidue B := by
  unfold logResidue logPullbackCoeff
  rw [deriv_simpleZeroCoord_zero hu]
  field_simp [hu0]

/-- Pointwise coordinate-change identity for logarithmic forms away from the
zero of the coordinate. -/
theorem logForm_coordinate_change {B u : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (hu : u z ≠ 0) (hφ' : deriv (simpleZeroCoord u) z ≠ 0) :
    logPullbackCoeff B u z *
        (deriv (simpleZeroCoord u) z / simpleZeroCoord u z) = B z / z := by
  unfold logPullbackCoeff simpleZeroCoord
  field_simp [simpleZeroCoord, hz, hu, hφ']
  exact mul_div_cancel_right₀ (B z) hφ'

end Mochizuki
