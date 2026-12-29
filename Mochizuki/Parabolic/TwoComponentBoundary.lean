module

public import Mochizuki.Parabolic.BidiscWeightedLattice
public import Mochizuki.Parabolic.TwoCoordinateLogConnection
public import Mochizuki.Parabolic.LogarithmicForms

/-!
Rank-one boundary theorem at a two-component normal crossing.  Weighted growth
in the product frame produces the holomorphic lattice factor with exponents
`latticeOrder αᵢ bᵢ`, and simultaneously the two logarithmic connection
coefficients transform by the corresponding integral shifts.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology Metric Set
open scoped Topology

/-- **Two-component boundary packaging.**  In a product frame of norm
`|z|^{-α₁}|w|^{-α₂}`, weighted growth of a holomorphic section gives a joint
holomorphic factor with monomial `z^m₁ w^m₂`, and the logarithmic connection
on the modified lattice has coefficient shifted by `(m₁,m₂)`. -/
theorem twoComponent_lattice_and_connection
    {f : ℂ × ℂ → ℂ} {r s α₁ α₂ b₁ b₂ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hf : MultiVariableTests.HolomorphicOnPuncturedBidisc f r s)
    (hgrowth : BidiscWeightedSectionGrowth f α₁ α₂ b₁ b₂)
    {A : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ} (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0)
    (hf1 : DifferentiableAt ℂ (fun t : ℂ => f (t, p.2)) p.1)
    (hf2 : DifferentiableAt ℂ (fun t : ℂ => f (p.1, t)) p.2) :
    (∃ ρ > 0, ∃ g : ℂ × ℂ → ℂ,
        DifferentiableOn ℂ g (ball 0 ρ ×ˢ ball 0 ρ) ∧
          ∀ z w : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → 0 < ‖w‖ → ‖w‖ < ρ →
            f (z, w) = z ^ latticeOrder α₁ b₁ * w ^ latticeOrder α₂ b₂ * g (z, w)) ∧
      logNablaPair A
          (fun q : ℂ × ℂ => q.1 ^ latticeOrder α₁ b₁ * q.2 ^ latticeOrder α₂ b₂ * f q) p =
        (p.1 ^ latticeOrder α₁ b₁ * p.2 ^ latticeOrder α₂ b₂) •
          logNablaPair
            (fun q : ℂ × ℂ => ((A q).1 - (latticeOrder α₁ b₁ : ℂ),
              (A q).2 - (latticeOrder α₂ b₂ : ℂ))) f p := by
  have hfac :=
    (bidiscWeightedSectionGrowth_iff_factor hr hs hf).mp hgrowth
  rcases hfac with ⟨ρ, hρ, g, hg, hEq⟩
  refine ⟨⟨ρ, hρ, g, hg, ?_⟩, ?_⟩
  · intro z w hzpos hzρ hwpos hwρ
    have h := hEq z w hzpos hzρ hwpos hwρ
    simpa [latticeOrder] using h
  · simpa [latticeOrder] using
      logNablaPair_zpow_mul_zpow (A := A) (f := f)
        (m := latticeOrder α₁ b₁) (n := latticeOrder α₂ b₂) hp1 hp2 hf1 hf2

/-- The residue pair on the modified two-component lattice is shifted by the
integer lattice exponents. -/
theorem twoComponent_residuePair_shift
    (A : ℂ × ℂ → ℂ × ℂ) (α₁ α₂ b₁ b₂ : ℝ) :
    logResiduePair
        (fun q : ℂ × ℂ => ((A q).1 - (latticeOrder α₁ b₁ : ℂ),
          (A q).2 - (latticeOrder α₂ b₂ : ℂ))) =
      ((A (0, 0)).1 - (latticeOrder α₁ b₁ : ℂ),
        (A (0, 0)).2 - (latticeOrder α₂ b₂ : ℂ)) :=
  logResiduePair_shift A (latticeOrder α₁ b₁) (latticeOrder α₂ b₂)

/-- If one component has zero lattice exponent, the corresponding coefficient
is unchanged and the monomial does not involve that coordinate. -/
theorem twoComponent_lattice_and_connection_zero_weight
    {f : ℂ × ℂ → ℂ} {α₁ b₁ : ℝ}
    {A : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ} (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0)
    (hf1 : DifferentiableAt ℂ (fun t : ℂ => f (t, p.2)) p.1)
    (hf2 : DifferentiableAt ℂ (fun t : ℂ => f (p.1, t)) p.2) :
    logNablaPair A
        (fun q : ℂ × ℂ => q.1 ^ latticeOrder α₁ b₁ * q.2 ^ (0 : ℤ) * f q) p =
      (p.1 ^ latticeOrder α₁ b₁ * p.2 ^ (0 : ℤ)) •
        logNablaPair
          (fun q : ℂ × ℂ => ((A q).1 - (latticeOrder α₁ b₁ : ℂ), (A q).2)) f p := by
  simpa using logNablaPair_zpow_mul_zpow (A := A) (f := f)
    (m := latticeOrder α₁ b₁) (n := 0) hp1 hp2 hf1 hf2

end Mochizuki
