module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mochizuki.Parabolic.LogConnectionLattice

/-!
Two-coordinate logarithmic connection on a product chart with two crossing
components.  For `p = (z, w) ≠ (0, 0)` the logarithmic derivative operators are

`∇₁ s = ∂₁ s - A s / z`,   `∇₂ s = ∂₂ s - A s / w`.

Replacing the frame by `z^m w^n` shifts the coefficients from `(A, B)` to
`(A - m, B - n)` independently, which is the two-component form of PK
Definition 5.1(iii) in a normal-crossing chart.
-/

@[expose] public section

namespace Mochizuki

noncomputable section

open Filter Topology

/-- Partial derivative in the first coordinate on `ℂ × ℂ`. -/
noncomputable def partialZ1 (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  deriv (fun t : ℂ => f (t, p.2)) p.1

/-- Partial derivative in the second coordinate on `ℂ × ℂ`. -/
noncomputable def partialZ2 (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  deriv (fun t : ℂ => f (p.1, t)) p.2

/-- First logarithmic derivative operator on a product chart. -/
noncomputable def logNablaFirst (A s : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  partialZ1 s p - A p * s p / p.1

/-- Second logarithmic derivative operator on a product chart. -/
noncomputable def logNablaSecond (A s : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  partialZ2 s p - A p * s p / p.2

/-- Simultaneous first and second coefficients of a product-chart logarithmic
connection. -/
noncomputable def logNablaPair (A : ℂ × ℂ → ℂ × ℂ) (s : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    ℂ × ℂ :=
  (logNablaFirst (fun q => (A q).1) s p,
    logNablaSecond (fun q => (A q).2) s p)

/-- Multivariate coefficient modification by the frame `z^m w^n` in the first
coordinate. -/
theorem logNablaFirst_zpow_mul_zpow {A f : ℂ × ℂ → ℂ} {m n : ℤ} {p : ℂ × ℂ}
    (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0)
    (hf : DifferentiableAt ℂ (fun t : ℂ => f (t, p.2)) p.1) :
    logNablaFirst A (fun q : ℂ × ℂ => q.1 ^ m * q.2 ^ n * f q) p =
      p.1 ^ m * p.2 ^ n *
        logNablaFirst (fun q : ℂ × ℂ => A q - (m : ℂ)) f p := by
  have hpow : HasDerivAt (fun t : ℂ => t ^ m) ((m : ℂ) * p.1 ^ (m - 1)) p.1 :=
    hasDerivAt_zpow m p.1 (Or.inl h1)
  have hpowc : HasDerivAt (fun t : ℂ => t ^ m * p.2 ^ n)
      (((m : ℂ) * p.1 ^ (m - 1)) * p.2 ^ n) p.1 :=
    hpow.mul_const _
  have hderiv : deriv (fun t : ℂ => t ^ m * p.2 ^ n * f (t, p.2)) p.1 =
      (((m : ℂ) * p.1 ^ (m - 1)) * p.2 ^ n) * f p +
        (p.1 ^ m * p.2 ^ n) * deriv (fun t : ℂ => f (t, p.2)) p.1 := by
    change deriv ((fun t : ℂ => t ^ m * p.2 ^ n) *
      (fun t : ℂ => f (t, p.2))) p.1 = _
    rw [deriv_mul hpowc.differentiableAt hf, hpowc.deriv]
  unfold logNablaFirst partialZ1
  rw [hderiv, zpow_sub_one₀ h1]
  field_simp [h1]
  ring

/-- Multivariate coefficient modification by the frame `z^m w^n` in the second
coordinate. -/
theorem logNablaSecond_zpow_mul_zpow {A f : ℂ × ℂ → ℂ} {m n : ℤ} {p : ℂ × ℂ}
    (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0)
    (hf : DifferentiableAt ℂ (fun t : ℂ => f (p.1, t)) p.2) :
    logNablaSecond A (fun q : ℂ × ℂ => q.1 ^ m * q.2 ^ n * f q) p =
      p.1 ^ m * p.2 ^ n *
        logNablaSecond (fun q : ℂ × ℂ => A q - (n : ℂ)) f p := by
  have hpow : HasDerivAt (fun t : ℂ => t ^ n) ((n : ℂ) * p.2 ^ (n - 1)) p.2 :=
    hasDerivAt_zpow n p.2 (Or.inl h2)
  have hpowc : HasDerivAt (fun t : ℂ => p.1 ^ m * t ^ n)
      (p.1 ^ m * ((n : ℂ) * p.2 ^ (n - 1))) p.2 :=
    hpow.const_mul _
  have hderiv : deriv (fun t : ℂ => p.1 ^ m * t ^ n * f (p.1, t)) p.2 =
      (p.1 ^ m * ((n : ℂ) * p.2 ^ (n - 1))) * f p +
        (p.1 ^ m * p.2 ^ n) * deriv (fun t : ℂ => f (p.1, t)) p.2 := by
    change deriv ((fun t : ℂ => p.1 ^ m * t ^ n) *
      (fun t : ℂ => f (p.1, t))) p.2 = _
    rw [deriv_mul hpowc.differentiableAt hf, hpowc.deriv]
  unfold logNablaSecond partialZ2
  rw [hderiv, zpow_sub_one₀ h2]
  field_simp [h2]
  ring

/-- The pair form of the two-coordinate shift law. -/
theorem logNablaPair_zpow_mul_zpow {A : ℂ × ℂ → ℂ × ℂ} {f : ℂ × ℂ → ℂ}
    {m n : ℤ} {p : ℂ × ℂ}
    (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0)
    (hf1 : DifferentiableAt ℂ (fun t : ℂ => f (t, p.2)) p.1)
    (hf2 : DifferentiableAt ℂ (fun t : ℂ => f (p.1, t)) p.2) :
    logNablaPair A (fun q : ℂ × ℂ => q.1 ^ m * q.2 ^ n * f q) p =
      (p.1 ^ m * p.2 ^ n) •
        logNablaPair (fun q : ℂ × ℂ =>
          ((A q).1 - (m : ℂ), (A q).2 - (n : ℂ))) f p := by
  apply Prod.ext
  · simp only [logNablaPair]
    exact logNablaFirst_zpow_mul_zpow h1 h2 hf1
  · simp only [logNablaPair]
    exact logNablaSecond_zpow_mul_zpow h1 h2 hf2

/-- A zero frame exponent in the second coordinate leaves the second
coefficient unchanged. -/
theorem logNablaSecond_zpow_one {A f : ℂ × ℂ → ℂ} {n : ℤ} {p : ℂ × ℂ}
    (h2 : p.2 ≠ 0)
    (hf : DifferentiableAt ℂ (fun t : ℂ => f (p.1, t)) p.2) :
    logNablaSecond A (fun q : ℂ × ℂ => q.1 ^ (0 : ℤ) * q.2 ^ n * f q) p =
      p.2 ^ n * logNablaSecond (fun q : ℂ × ℂ => A q - (n : ℂ)) f p := by
  have h := logNabla_zpow_mul (B := fun t : ℂ => A (p.1, t))
    (f := fun t : ℂ => f (p.1, t)) (m := n) h2 hf
  simpa [logNablaSecond, logNabla, partialZ2] using h

/-- Residue pair at the origin of a two-component logarithmic coefficient. -/
def logResiduePair (A : ℂ × ℂ → ℂ × ℂ) : ℂ × ℂ := A (0, 0)

@[simp] theorem logResiduePair_shift (A : ℂ × ℂ → ℂ × ℂ) (m n : ℤ) :
    logResiduePair (fun q => ((A q).1 - (m : ℂ), (A q).2 - (n : ℂ))) =
      ((A (0, 0)).1 - (m : ℂ), (A (0, 0)).2 - (n : ℂ)) := rfl

/-- A zero frame exponent in one coordinate leaves that coordinate's
coefficient unchanged. -/
theorem logNablaFirst_zpow_mul_one {A f : ℂ × ℂ → ℂ} {m : ℤ} {p : ℂ × ℂ}
    (h1 : p.1 ≠ 0)
    (hf : DifferentiableAt ℂ (fun t : ℂ => f (t, p.2)) p.1) :
    logNablaFirst A (fun q : ℂ × ℂ => q.1 ^ m * q.2 ^ (0 : ℤ) * f q) p =
      p.1 ^ m * logNablaFirst (fun q : ℂ × ℂ => A q - (m : ℂ)) f p := by
  have h := logNabla_zpow_mul (B := fun t : ℂ => A (t, p.2))
    (f := fun t : ℂ => f (t, p.2)) (m := m) h1 hf
  simpa [logNablaFirst, logNabla, partialZ1] using h

end

end Mochizuki
