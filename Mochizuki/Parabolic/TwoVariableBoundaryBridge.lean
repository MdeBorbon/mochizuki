module

public import Mochizuki.Parabolic.BidiscGrowth
public import Mochizuki.Parabolic.MultiVariableRemovable
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
Bridge between the Plan D statement layer `BidiscGrowth` and the analytic
two-variable removable-singularity theorem in `MultiVariableRemovable`.

For a function holomorphic on a punctured bidisc, the exact all-epsilon
`BidiscGrowthBoundAtZero` predicate is equivalent to the full-bidisc
holomorphic factor predicate `HasBidiscHolomorphicFactorAtZero`.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology Metric Set
open scoped Topology

namespace MultiVariableTests

/-- Forward direction: growth on a punctured bidisc produces a joint
holomorphic factor on a full bidisc. -/
theorem hasBidiscHolomorphicFactorAtZero_of_bidiscGrowthBoundAtZero
    {f : ℂ × ℂ → ℂ} {q₁ q₂ : ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hf : HolomorphicOnPuncturedBidisc f r s)
    (hgrowth : BidiscGrowthBoundAtZero f q₁ q₂) :
    HasBidiscHolomorphicFactorAtZero f q₁ q₂ := by
  let fc : ℂ → ℂ → ℂ := fun z w => f (z, w)
  let r' : ℝ := min r 1
  let s' : ℝ := min s 1
  have hr' : 0 < r' := lt_min hr zero_lt_one
  have hs' : 0 < s' := lt_min hs zero_lt_one
  have hfcur : DifferentiableOn ℂ (fun p : ℂ × ℂ => fc p.1 p.2)
      ((ball 0 r' \ {0}) ×ˢ (ball 0 s' \ {0})) := by
    have hsub : ((ball 0 r' \ {0}) ×ˢ (ball 0 s' \ {0})) ⊆ PuncturedBidisc r s := by
      rintro ⟨z, w⟩ ⟨hz, hw⟩
      change (z, w) ∈ (ball (0 : ℂ) r \ {0}) ×ˢ (ball (0 : ℂ) s \ {0})
      exact ⟨⟨Metric.ball_subset_ball (min_le_left r 1) hz.1, hz.2⟩,
        ⟨Metric.ball_subset_ball (min_le_left s 1) hw.1, hw.2⟩⟩
    simpa [fc] using hf.mono hsub
  have hA : PuncturedBidiscGrowth fc q₁ q₂ := by
    intro ε hε
    obtain ⟨C, hC, δ, hδ, hb⟩ := hgrowth ε hε
    refine ⟨C, hC, δ, hδ, ?_⟩
    intro z w hz hzδ hw hwδ
    simpa [fc] using hb z w hz hzδ hw hwδ
  obtain ⟨ρ, hρ, g, hg, hEq⟩ :=
    exists_joint_factor_punctured_bidisc (q₁ := q₁) (q₂ := q₂) hr' hs' hfcur hA
  refine ⟨ρ, hρ, g, hg, ?_⟩
  intro z w hzpos hzρ hwpos hwρ
  have hzmem : z ∈ ball (0 : ℂ) ρ \ {0} :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using hzρ, norm_pos_iff.mp hzpos⟩
  have hwmem : w ∈ ball (0 : ℂ) ρ \ {0} :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using hwρ, norm_pos_iff.mp hwpos⟩
  have h := hEq z hzmem w hwmem
  simpa [fc] using h

/-- Converse direction: a joint holomorphic factor gives the all-epsilon growth
bound. -/
theorem bidiscGrowthBoundAtZero_of_hasBidiscHolomorphicFactorAtZero
    {f : ℂ × ℂ → ℂ} {q₁ q₂ : ℝ}
    (hfac : HasBidiscHolomorphicFactorAtZero f q₁ q₂) :
    BidiscGrowthBoundAtZero f q₁ q₂ := by
  intro ε hε
  obtain ⟨ρ, hρ, g, hg, hEq⟩ := hfac
  have h0mem : ((0 : ℂ), (0 : ℂ)) ∈ (ball 0 ρ ×ˢ ball 0 ρ) :=
    ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩
  have hopen : IsOpen (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hcont : ContinuousAt g ((0 : ℂ), (0 : ℂ)) :=
    (hg.differentiableAt (hopen.mem_nhds h0mem)).continuousAt
  obtain ⟨δg, hδg, hclose⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  refine ⟨max (‖g ((0 : ℂ), (0 : ℂ))‖ + 1) 0, le_max_right _ _,
    min ρ (min 1 δg), lt_min hρ (lt_min zero_lt_one hδg), ?_⟩
  intro z w hzpos hzρ hwpos hwρ
  have hzρ' : ‖z‖ < ρ := lt_of_lt_of_le hzρ (min_le_left _ _)
  have hwρ' : ‖w‖ < ρ := lt_of_lt_of_le hwρ (min_le_left _ _)
  have hz1 : ‖z‖ < 1 := by
    have : ‖z‖ < min 1 δg := lt_of_lt_of_le hzρ (min_le_right _ _)
    exact lt_of_lt_of_le this (min_le_left _ _)
  have hw1 : ‖w‖ < 1 := by
    have : ‖w‖ < min 1 δg := lt_of_lt_of_le hwρ (min_le_right _ _)
    exact lt_of_lt_of_le this (min_le_left _ _)
  have hzdg : ‖z‖ < δg := by
    have : ‖z‖ < min 1 δg := lt_of_lt_of_le hzρ (min_le_right _ _)
    exact lt_of_lt_of_le this (min_le_right _ _)
  have hwdg : ‖w‖ < δg := by
    have : ‖w‖ < min 1 δg := lt_of_lt_of_le hwρ (min_le_right _ _)
    exact lt_of_lt_of_le this (min_le_right _ _)
  have hEqzw := hEq z w hzpos hzρ' hwpos hwρ'
  have hdist : dist ((z, w) : ℂ × ℂ) ((0 : ℂ), (0 : ℂ)) < δg := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa [dist_zero_right] using hzdg)
      (by simpa [dist_zero_right] using hwdg)
  have hgnear := hclose hdist
  have hM : ‖g (z, w)‖ ≤ ‖g ((0 : ℂ), (0 : ℂ))‖ + 1 := by
    have hdiff : ‖g (z, w) - g ((0 : ℂ), (0 : ℂ))‖ < 1 := by
      simpa [dist_eq_norm] using hgnear
    have htri : ‖g (z, w)‖ ≤ ‖g (z, w) - g ((0 : ℂ), (0 : ℂ))‖ +
        ‖g ((0 : ℂ), (0 : ℂ))‖ := by
      calc
        ‖g (z, w)‖ = ‖(g (z, w) - g ((0 : ℂ), (0 : ℂ))) +
            g ((0 : ℂ), (0 : ℂ))‖ := by rw [sub_add_cancel]
        _ ≤ ‖g (z, w) - g ((0 : ℂ), (0 : ℂ))‖ +
            ‖g ((0 : ℂ), (0 : ℂ))‖ := norm_add_le _ _
    linarith [norm_nonneg (g ((0 : ℂ), (0 : ℂ)))]
  have hMnonneg : 0 ≤ ‖g ((0 : ℂ), (0 : ℂ))‖ + 1 := by
    linarith [norm_nonneg (g ((0 : ℂ), (0 : ℂ)))]
  have hMle : ‖g (z, w)‖ ≤ max (‖g ((0 : ℂ), (0 : ℂ))‖ + 1) 0 :=
    hM.trans (le_max_left _ _)
  have hzpow : ‖z‖ ^ ((⌈q₁⌉ : ℤ) : ℝ) ≤ ‖z‖ ^ (q₁ - ε) := by
    apply Real.rpow_le_rpow_of_exponent_ge hzpos (le_of_lt hz1)
    have hceil := Int.le_ceil q₁
    linarith
  have hwpow : ‖w‖ ^ ((⌈q₂⌉ : ℤ) : ℝ) ≤ ‖w‖ ^ (q₂ - ε) := by
    apply Real.rpow_le_rpow_of_exponent_ge hwpos (le_of_lt hw1)
    have hceil := Int.le_ceil q₂
    linarith
  have hzpow_nonneg : 0 ≤ ‖z‖ ^ (q₁ - ε) := Real.rpow_nonneg (norm_nonneg z) _
  have hwpow_nonneg : 0 ≤ ‖w‖ ^ (q₂ - ε) := Real.rpow_nonneg (norm_nonneg w) _
  have hzpow0_nonneg : 0 ≤ ‖z‖ ^ ((⌈q₁⌉ : ℤ) : ℝ) :=
    Real.rpow_nonneg (norm_nonneg z) _
  have hwpow0_nonneg : 0 ≤ ‖w‖ ^ ((⌈q₂⌉ : ℤ) : ℝ) :=
    Real.rpow_nonneg (norm_nonneg w) _
  calc
    ‖f (z, w)‖ = ‖z ^ (⌈q₁⌉ : ℤ) * w ^ (⌈q₂⌉ : ℤ) * g (z, w)‖ := by rw [hEqzw]
    _ = ‖z ^ (⌈q₁⌉ : ℤ)‖ * ‖w ^ (⌈q₂⌉ : ℤ)‖ * ‖g (z, w)‖ := by
      simp only [norm_mul]
    _ = ‖z‖ ^ ((⌈q₁⌉ : ℤ) : ℝ) * ‖w‖ ^ ((⌈q₂⌉ : ℤ) : ℝ) * ‖g (z, w)‖ := by
      rw [Complex.norm_zpow, Complex.norm_zpow, ← Real.rpow_intCast,
        ← Real.rpow_intCast]
    _ ≤ ‖z‖ ^ (q₁ - ε) * ‖w‖ ^ (q₂ - ε) *
        max (‖g ((0 : ℂ), (0 : ℂ))‖ + 1) 0 := by
      have hzwle : ‖z‖ ^ ((⌈q₁⌉ : ℤ) : ℝ) * ‖w‖ ^ ((⌈q₂⌉ : ℤ) : ℝ) ≤
          ‖z‖ ^ (q₁ - ε) * ‖w‖ ^ (q₂ - ε) := by
        exact mul_le_mul hzpow hwpow hwpow0_nonneg hzpow_nonneg
      exact mul_le_mul hzwle hMle (norm_nonneg _) (mul_nonneg hzpow_nonneg hwpow_nonneg)
    _ = max (‖g ((0 : ℂ), (0 : ℂ))‖ + 1) 0 *
        ‖z‖ ^ (q₁ - ε) * ‖w‖ ^ (q₂ - ε) := by ring

/-- **Two-variable boundary theorem** in the exact predicates of
`BidiscGrowth`: on a punctured bidisc around the origin, growth for all
positive `ε` is equivalent to a joint holomorphic factor on a full bidisc. -/
theorem bidiscGrowthBoundAtZero_iff_hasBidiscHolomorphicFactorAtZero
    {f : ℂ × ℂ → ℂ} {q₁ q₂ : ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hf : HolomorphicOnPuncturedBidisc f r s) :
    BidiscGrowthBoundAtZero f q₁ q₂ ↔
      HasBidiscHolomorphicFactorAtZero f q₁ q₂ := by
  constructor
  · exact hasBidiscHolomorphicFactorAtZero_of_bidiscGrowthBoundAtZero hr hs hf
  · exact bidiscGrowthBoundAtZero_of_hasBidiscHolomorphicFactorAtZero

end MultiVariableTests

end Mochizuki
