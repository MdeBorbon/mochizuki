module

public import Mochizuki.Parabolic.GrowthLattice
public import Mochizuki.Parabolic.Removable
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith

/-!
Intersection of a one-component growth lattice with the original holomorphic
bundle at the origin.  In a unitary eigenframe of norm `|z|^{-α}`, the
growth lattice `P_b` has factor exponent `latticeOrder α b`; intersecting it
with the original extension (holomorphic sections across `0`) replaces that
exponent by `max 0 (latticeOrder α b)`.  This is the single-component,
rank-one form of Plan C item 1 and the `E ∩ E_b` step of the boundary
construction.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology Metric Set
open scoped Topology

/-- `f` on a punctured neighbourhood of `0` agrees there with a holomorphic
function on a full ball around `0`: the rank-one membership condition for the
original holomorphic extension `E`. -/
def HasHolomorphicExtensionAtZero (f : ℂ → ℂ) : Prop :=
  ∃ ρ > 0, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 ρ) ∧
    ∀ z ∈ ball 0 ρ \ {0}, f z = h z

/-- A holomorphic extension supplies punctured holomorphy of `f`. -/
theorem HasHolomorphicExtensionAtZero.holomorphicOnPuncturedAtZero {f : ℂ → ℂ}
    (hE : HasHolomorphicExtensionAtZero f) : HolomorphicOnPuncturedAtZero f := by
  rcases hE with ⟨ρ, hρ, h, hh, hEq⟩
  have hball : ball (0 : ℂ) ρ ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hρ)
  filter_upwards [hball, self_mem_nhdsWithin] with z hzball hzne
  have hzne' : z ≠ 0 := by simpa using hzne
  have hzball' : z ∈ ball (0 : ℂ) ρ := hzball
  have hfd : DifferentiableAt ℂ h z :=
    hh.differentiableAt (Metric.isOpen_ball.mem_nhds hzball')
  have hopen : {0}ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hzne'
  have hev : f =ᶠ[𝓝 z] h := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzball', hopen] with w hw hwne
    have hwne' : w ≠ 0 := by simpa using hwne
    exact hEq w ⟨hw, hwne'⟩
  exact hfd.congr_of_eventuallyEq hev

/-- A holomorphic function on a ball satisfies the all-positive-`ε` growth
bound with nonpositive exponent `q`. -/
lemma growthBoundAtZero_of_holomorphicOnBall_of_nonpos {h : ℂ → ℂ} {ρ q : ℝ}
    (hρ : 0 < ρ) (hh : DifferentiableOn ℂ h (ball 0 ρ)) (hq : q ≤ 0) :
    GrowthBoundAtZero h q := by
  have hcont : ContinuousOn h (ball 0 ρ) := hh.continuousOn
  have hAt0 : ContinuousAt h 0 :=
    (hh.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).continuousAt
  obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.continuousAt_iff.mp hAt0 (1 : ℝ) zero_lt_one
  refine fun ε hε => ⟨‖h 0‖ + 1, by linarith [norm_nonneg (h 0)], ?_⟩
  have hball1 : ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one)
  have hballδ : ball (0 : ℂ) (min δ₀ ρ) ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (lt_min hδ₀ hρ))
  filter_upwards [hball1, hballδ, self_mem_nhdsWithin] with z hz1 hzδ hzne
  have hzne' : z ≠ 0 := by simpa using hzne
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne'
  have hzle1 : ‖z‖ ≤ 1 := by
    have hzmem : z ∈ ball (0 : ℂ) 1 := hz1
    exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hzmem)
  have hzδ0 : ‖z‖ < min δ₀ ρ := by
    have hzmem : z ∈ ball (0 : ℂ) (min δ₀ ρ) := hzδ
    simpa [Metric.mem_ball, dist_zero_right] using hzmem
  have hdist : dist z 0 < δ₀ := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hzδ0 (min_le_left _ _)
  have hnorm : ‖h z‖ ≤ ‖h 0‖ + 1 := by
    have hdist_h : dist (h z) (h 0) < 1 := by
      apply hclose
      simpa [dist_zero_right] using hdist
    have hdiff : ‖h z - h 0‖ < 1 := by simpa [dist_eq_norm] using hdist_h
    have htri : ‖h z‖ ≤ ‖h z - h 0‖ + ‖h 0‖ := by
      calc
        ‖h z‖ = ‖(h z - h 0) + h 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖h z - h 0‖ + ‖h 0‖ := norm_add_le _ _
    linarith [norm_nonneg (h 0)]
  have hpow : (1 : ℝ) ≤ ‖z‖ ^ (q - ε) := by
    have hneg : q - ε < 0 := by linarith
    have h := Real.rpow_le_rpow_of_exponent_ge hzpos hzle1
      (show q - ε ≤ 0 by linarith)
    simpa using h
  calc
    ‖h z‖ ≤ ‖h 0‖ + 1 := hnorm
    _ ≤ (‖h 0‖ + 1) * ‖z‖ ^ (q - ε) := by
      have hc : 0 ≤ ‖h 0‖ + 1 := by linarith [norm_nonneg (h 0)]
      simpa using mul_le_mul_of_nonneg_left hpow hc
    _ = (‖h 0‖ + 1) * ‖z‖ ^ (q - ε) := rfl

/-- **Lattice intersection with the original extension.**  For a holomorphic
section of the original bundle, weighted growth in the frame of norm
`|z|^{-α}` holds exactly when it factors through the integral power
`z ^ max 0 (latticeOrder α b)`. -/
theorem weightedSectionGrowth_inter_holomorphic_iff {f : ℂ → ℂ} {α b : ℝ}
    (hE : HasHolomorphicExtensionAtZero f) :
    WeightedSectionGrowth f α b ↔
      ∃ ρ > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 ρ) ∧
        ∀ z ∈ ball 0 ρ \ {0},
          f z = z ^ (max (0 : ℤ) (latticeOrder α b)) * g z := by
  constructor
  · intro hgrowth
    have holo := hE.holomorphicOnPuncturedAtZero
    rcases weightedSectionGrowth_hasHolomorphicFactor holo hgrowth with
      ⟨ρ, hρ, g, hg, heq⟩
    by_cases hm : 0 ≤ latticeOrder α b
    · refine ⟨ρ, hρ, g, hg, ?_⟩
      have hmax : max (0 : ℤ) (latticeOrder α b) = latticeOrder α b :=
        max_eq_right hm
      intro z hz
      simpa [hmax] using heq z hz
    · have hm' : latticeOrder α b < 0 := lt_of_not_ge hm
      have hmax : max (0 : ℤ) (latticeOrder α b) = 0 :=
        max_eq_left hm'.le
      rcases hE with ⟨ρ₂, hρ₂, h, hhdiff, hheq⟩
      refine ⟨ρ₂, hρ₂, h, hhdiff, ?_⟩
      intro z hz
      rw [hmax]
      simpa using hheq z hz
  · rintro ⟨ρ, hρ, g, hg, heq⟩
    by_cases hm : 0 ≤ latticeOrder α b
    · have hmax : max (0 : ℤ) (latticeOrder α b) = latticeOrder α b :=
        max_eq_right hm
      have heq' : ∀ z ∈ ball (0 : ℂ) ρ \ {0},
          f z = z ^ (⌈α - b⌉ : ℤ) * g z := by
        intro z hz
        have hzEq := heq z hz
        rw [hmax] at hzEq
        simpa [latticeOrder] using hzEq
      have hfac : HasHolomorphicFactorAtZero f (α - b) :=
        ⟨ρ, hρ, g, hg, heq'⟩
      rcases (hasHolomorphicFactor_iff_hasAnalyticFactor f (α - b)).mp hfac with
        ⟨G, hG, hGeq⟩
      exact (weightedSectionGrowth_iff_growthBoundAtZero f α b).mpr
        (growthBound_of_hasAnalyticFactor hG hGeq)
    · have hm' : latticeOrder α b < 0 := lt_of_not_ge hm
      have hq : α - b ≤ 0 := by
        have hle : α - b ≤ (⌈α - b⌉ : ℝ) := Int.le_ceil (α - b)
        have hceil_neg : ⌈α - b⌉ < (0 : ℤ) := by simpa [latticeOrder] using hm'
        have hceil_le : (⌈α - b⌉ : ℝ) ≤ -1 := by
          have : ⌈α - b⌉ ≤ (-1 : ℤ) := by omega
          exact_mod_cast this
        linarith
      rcases hE with ⟨ρ₂, hρ₂, h, hhdiff, hheq⟩
      have hgb : GrowthBoundAtZero h (α - b) :=
        growthBoundAtZero_of_holomorphicOnBall_of_nonpos hρ₂ hhdiff hq
      have hball : ball (0 : ℂ) ρ₂ ∈ 𝓝[≠] (0 : ℂ) :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hρ₂)
      have hgb_f : GrowthBoundAtZero f (α - b) := by
        intro ε hε
        obtain ⟨C, hC, hEv⟩ := hgb ε hε
        refine ⟨C, hC, ?_⟩
        filter_upwards [hEv, hball, self_mem_nhdsWithin] with z hz hzball hzne
        have hzne' : z ≠ 0 := by simpa using hzne
        have hzball' : z ∈ ball (0 : ℂ) ρ₂ := hzball
        rw [hheq z ⟨hzball', hzne'⟩]
        exact hz
      exact (weightedSectionGrowth_iff_growthBoundAtZero f α b).mpr hgb_f

/-- The original-extension exponent `max 0 (latticeOrder α b)` in the special
two-step range `α < 1`, `0 ≤ t` coincides with the fixed-lattice order
`if α ≤ t then 0 else 1`. -/
theorem weightedSectionGrowth_inter_holomorphic_exponent {α t : ℝ}
    (ha : α < 1) (ht : 0 ≤ t) :
    max (0 : ℤ) (latticeOrder α t) = if α ≤ t then 0 else 1 :=
  fixedOrder ha ht

end Mochizuki
