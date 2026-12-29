module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mochizuki.Parabolic.LatticeOrder

/-!
One-variable logarithmic connection on a trivial line and elementary
modifications by integral powers: with `∇ = d - Ω` and `Ω = B(z) dz/z`,
replacing a frame by `z^m` shifts the logarithmic coefficient from `B` to
`B - m`. This is the rank-one local form of the extension condition on the
lattices `E_b` in PK Definition 5.1(iii) and `docs/Boundary.md`.
-/

@[expose] public section

namespace Mochizuki

/-- The one-variable logarithmic Leibniz operator with coefficient `B`:
`∇s = (s' - B s / z) dz`. -/
noncomputable def logNabla (B s : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv s z - B z * s z / z

/-- The residue coefficient at `0` of a logarithmic connection
`B(z) dz/z`. -/
def logResidue (B : ℂ → ℂ) : ℂ :=
  B 0

@[simp] theorem logResidue_shift (B : ℂ → ℂ) (m : ℤ) :
    logResidue (fun w => B w - (m : ℂ)) = logResidue B - (m : ℂ) := rfl

/-- Changing the holomorphic frame by `z^m` shifts the logarithmic coefficient
from `B` to `B - m` (up to the nonvanishing factor `z^m`). -/
theorem logNabla_zpow_mul {B f : ℂ → ℂ} {m : ℤ} {z : ℂ} (hz : z ≠ 0)
    (hf : DifferentiableAt ℂ f z) :
    logNabla B (fun w => w ^ m * f w) z =
      z ^ m * logNabla (fun w => B w - (m : ℂ)) f z := by
  have hpow : HasDerivAt (fun w : ℂ => w ^ m) ((m : ℂ) * z ^ (m - 1)) z :=
    hasDerivAt_zpow m z (Or.inl hz)
  have hderiv : deriv (fun w : ℂ => w ^ m * f w) z =
      ((m : ℂ) * z ^ (m - 1)) * f z + z ^ m * deriv f z := by
    change deriv ((fun w : ℂ => w ^ m) * f) z = _
    rw [deriv_mul hpow.differentiableAt hf, hpow.deriv]
  unfold logNabla
  rw [hderiv, zpow_sub_one₀ hz]
  ring_nf

theorem logNabla_add {B s t : ℂ → ℂ} {z : ℂ}
    (hs : DifferentiableAt ℂ s z) (ht : DifferentiableAt ℂ t z) :
    logNabla B (fun w => s w + t w) z = logNabla B s z + logNabla B t z := by
  unfold logNabla
  rw [deriv_fun_add hs ht]
  ring

theorem logNabla_smul (c : ℂ) (B s : ℂ → ℂ) (z : ℂ) :
    logNabla B (fun w => c * s w) z = c * logNabla B s z := by
  unfold logNabla
  rw [deriv_const_mul_field c]
  ring

/-- The lattice modification by the integral order from `LatticeOrder` shifts
the connection coefficient by exactly `latticeOrder α b`. -/
theorem logNabla_latticeOrder {B f : ℂ → ℂ} {α b : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hf : DifferentiableAt ℂ f z) :
    logNabla B (fun w => w ^ (latticeOrder α b) * f w) z =
      z ^ (latticeOrder α b) *
        logNabla (fun w => B w - (latticeOrder α b : ℂ)) f z :=
  logNabla_zpow_mul hz hf

/-- Extending the logarithmic coefficient by `0` with `B` versus `B - m` is
equivalent for any integer lattice shift. -/
theorem differentiableAt_logCoeff_sub_iff (B : ℂ → ℂ) (m : ℤ) :
    DifferentiableAt ℂ (fun w => B w - (m : ℂ)) 0 ↔ DifferentiableAt ℂ B 0 := by
  constructor
  · intro h
    have h' : DifferentiableAt ℂ (fun w => B w - (m : ℂ) + (m : ℂ)) 0 := h.add_const (m : ℂ)
    simpa using h'
  · intro h
    exact h.sub_const (m : ℂ)


end Mochizuki
