module

public import Mochizuki.Parabolic.Removable
public import Mochizuki.Parabolic.LatticeOrder

/-!
One-variable growth lattices in a unitary eigenframe. For a holomorphic frame
with norm `|z|^{-α}`, a holomorphic section `f e` lies in the growth sheaf of
exponent `b` precisely when `f` factors through the integral power
`z ^ (latticeOrder α b)`.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology Metric Set
open scoped Topology

/-- Boundary growth condition for a coefficient `f` relative to a frame of
norm `|z|^{-α}` with lattice exponent `b`: for every `ε > 0`,
`|f| |z|^{-α} ≤ Cε |z|^{-b-ε}` near `0`. -/
def WeightedSectionGrowth (f : ℂ → ℂ) (α b : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    ‖f z‖ * ‖z‖ ^ (-α) ≤ C * ‖z‖ ^ (-b - ε)

lemma norm_mul_rpow_neg_le_iff {r x C α b ε : ℝ} (hr : 0 < r) :
    x * r ^ (-α) ≤ C * r ^ (-b - ε) ↔
      x ≤ C * r ^ ((α - b) - ε) := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le α)
    have hx : x * r ^ (-α) * r ^ α = x := by
      rw [mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
    have hc : C * r ^ (-b - ε) * r ^ α = C * r ^ ((α - b) - ε) := by
      rw [mul_assoc, ← Real.rpow_add hr]
      congr 2
      ring
    rw [hx, hc] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le (-α))
    have hc : C * r ^ ((α - b) - ε) * r ^ (-α) = C * r ^ (-b - ε) := by
      rw [mul_assoc, ← Real.rpow_add hr]
      congr 2
      ring
    simpa [hc] using h1

theorem weightedSectionGrowth_iff_growthBoundAtZero (f : ℂ → ℂ) (α b : ℝ) :
    WeightedSectionGrowth f α b ↔ GrowthBoundAtZero f (α - b) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h ε hε
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound, self_mem_nhdsWithin] with z hz hzne
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hzne)
    exact (norm_mul_rpow_neg_le_iff hzpos).mp hz
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h ε hε
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound, self_mem_nhdsWithin] with z hz hzne
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hzne)
    exact (norm_mul_rpow_neg_le_iff hzpos).mpr hz

/-- A holomorphic coefficient with the weighted growth bound factors through
the lattice monomial `z ^ latticeOrder α b`; conversely such a factorization
gives the weighted growth bound. -/
theorem weightedSectionGrowth_iff_hasHolomorphicFactor {f : ℂ → ℂ} {α b : ℝ}
    (hf : HolomorphicOnPuncturedAtZero f) :
    WeightedSectionGrowth f α b ↔ HasHolomorphicFactorAtZero f (α - b) :=
  (weightedSectionGrowth_iff_growthBoundAtZero f α b).trans
    (growthBound_iff_hasHolomorphicFactor hf)

/-- The factor produced by the growth bound uses the lattice order
`ceil (α - b) = latticeOrder α b`. -/
theorem weightedSectionGrowth_hasHolomorphicFactor {f : ℂ → ℂ} {α b : ℝ}
    (hf : HolomorphicOnPuncturedAtZero f) (h : WeightedSectionGrowth f α b) :
    ∃ ρ > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 ρ) ∧
      ∀ z ∈ ball 0 ρ \ {0},
        f z = z ^ (latticeOrder α b : ℤ) * g z := by
  have hfac := (weightedSectionGrowth_iff_hasHolomorphicFactor hf).mp h
  rcases hfac with ⟨ρ, hρ, g, hg, heq⟩
  exact ⟨ρ, hρ, g, hg, heq⟩

end Mochizuki
