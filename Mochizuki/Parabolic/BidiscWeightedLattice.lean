module

public import Mochizuki.Parabolic.GrowthLattice
public import Mochizuki.Parabolic.TwoVariableBoundaryBridge
public import Mathlib.Tactic.Ring

/-!
Two-component weighted growth lattices in a product unitary frame.

In a frame of norm `|z|^{-α₁}|w|^{-α₂}`, the boundary growth condition with
two lattice exponents `b₁,b₂` is equivalent to the exact punctured-bidisc
growth predicate at exponents `α₁-b₁` and `α₂-b₂`, and hence by
`TwoVariableBoundaryBridge` to a joint holomorphic factor with monomial
`z^latticeOrder(α₁,b₁) w^latticeOrder(α₂,b₂)`.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology Metric Set
open scoped Topology

/-- Weighted boundary growth in a two-component product frame. -/
def BidiscWeightedSectionGrowth (f : ℂ × ℂ → ℂ)
    (α₁ α₂ b₁ b₂ : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0,
    ∀ z w : ℂ, 0 < ‖z‖ → ‖z‖ < δ → 0 < ‖w‖ → ‖w‖ < δ →
      ‖f (z, w)‖ * ‖z‖ ^ (-α₁) * ‖w‖ ^ (-α₂) ≤
        C * ‖z‖ ^ (-b₁ - ε) * ‖w‖ ^ (-b₂ - ε)

/-- Move two negative real-power factors from the left side to the right. -/
lemma mul_two_rpow_neg_le_iff {r s x C α β b d ε : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    x * r ^ (-α) * s ^ (-β) ≤ C * r ^ (-b - ε) * s ^ (-d - ε) ↔
      x ≤ C * r ^ ((α - b) - ε) * s ^ ((β - d) - ε) := by
  have h1 := norm_mul_rpow_neg_le_iff (r := r) (x := x * s ^ (-β))
    (C := C * s ^ (-d - ε)) (α := α) (b := b) (ε := ε) hr
  have h2 := norm_mul_rpow_neg_le_iff (r := s) (x := x)
    (C := C * r ^ ((α - b) - ε)) (α := β) (b := d) (ε := ε) hs
  have e1 : (x * s ^ (-β)) * r ^ (-α) = x * r ^ (-α) * s ^ (-β) := by ring
  have e2 : (C * s ^ (-d - ε)) * r ^ (-b - ε) =
      C * r ^ (-b - ε) * s ^ (-d - ε) := by ring
  have e3 : (C * s ^ (-d - ε)) * r ^ ((α - b) - ε) =
      C * r ^ ((α - b) - ε) * s ^ (-d - ε) := by ring
  rw [e1, e2, e3] at h1
  exact h1.trans h2

/-- Weighted growth is equivalent to the exact punctured-bidisc growth
predicate at exponents `α_i - b_i`. -/
theorem bidiscWeightedSectionGrowth_iff_bidiscGrowthBoundAtZero
    (f : ℂ × ℂ → ℂ) (α₁ α₂ b₁ b₂ : ℝ) :
    BidiscWeightedSectionGrowth f α₁ α₂ b₁ b₂ ↔
      MultiVariableTests.BidiscGrowthBoundAtZero f (α₁ - b₁) (α₂ - b₂) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
    refine ⟨C, hC, δ, hδ, ?_⟩
    intro z w hz hzδ hw hwδ
    have hzpos : 0 < ‖z‖ := hz
    have hwpos : 0 < ‖w‖ := hw
    exact (mul_two_rpow_neg_le_iff hzpos hwpos).mp (hb z w hz hzδ hw hwδ)
  · intro h ε hε
    obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
    refine ⟨C, hC, δ, hδ, ?_⟩
    intro z w hz hzδ hw hwδ
    exact (mul_two_rpow_neg_le_iff hz hw).mpr (hb z w hz hzδ hw hwδ)

/-- Two-component lattice-factor theorem in the weighted frame, obtained from
the analytic bidisc removable-singularity theorem. -/
theorem bidiscWeightedSectionGrowth_iff_factor
    {f : ℂ × ℂ → ℂ} {r s α₁ α₂ b₁ b₂ : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hf : MultiVariableTests.HolomorphicOnPuncturedBidisc f r s) :
    BidiscWeightedSectionGrowth f α₁ α₂ b₁ b₂ ↔
      MultiVariableTests.HasBidiscHolomorphicFactorAtZero f (α₁ - b₁) (α₂ - b₂) :=
  (bidiscWeightedSectionGrowth_iff_bidiscGrowthBoundAtZero f α₁ α₂ b₁ b₂).trans
    (MultiVariableTests.bidiscGrowthBoundAtZero_iff_hasBidiscHolomorphicFactorAtZero
      hr hs hf)

end Mochizuki
