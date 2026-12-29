module

public import Mochizuki.Parabolic.LogarithmicForms
public import Mochizuki.Parabolic.Removable
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
Rank-one residue sequence exactness at the local logarithmic level.

A holomorphic coefficient `B` on a ball represents the logarithmic form
`B(z) dz/z`.  Its residue `B(0)` vanishes if and only if `B(z) = z C(z)` for a
holomorphic function `C` near zero, i.e. the logarithmic form is an ordinary
holomorphic differential `C(z) dz`.  The proof uses the removable-singularity
factorization at exponent `1`.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology Metric Set
open scoped Topology

/-- If `B` is complex differentiable at `0` with `B 0 = 0`, then it satisfies
the all-`ε` growth bound with exponent `1`. -/
theorem growthBoundAtZero_one_of_differentiableAt_zero_eq_zero {B : ℂ → ℂ}
    (hB : DifferentiableAt ℂ B 0) (hB0 : B 0 = 0) :
    GrowthBoundAtZero B 1 := by
  have hO : B =O[𝓝 (0 : ℂ)] fun z : ℂ => z := by
    have h := hB.hasDerivAt.isBigO_sub
    simpa [hB0] using h
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨c, hc⟩ := hO
  intro ε hε
  refine ⟨max c 0, le_max_right c 0, ?_⟩
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), ‖z‖ ≤ 1 :=
    tendsto_norm_nhdsNE_zero_nhds.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds, hsmall,
    self_mem_nhdsWithin] with z hz hz1 hzne
  have hzne' : z ≠ 0 := by simpa using hzne
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne'
  have hpow : ‖z‖ ^ (1 : ℝ) ≤ ‖z‖ ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (by linarith)
  calc
    ‖B z‖ ≤ c * ‖z‖ := hz
    _ ≤ max c 0 * ‖z‖ :=
      mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg z)
    _ = max c 0 * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ ≤ max c 0 * ‖z‖ ^ (1 - ε) :=
      mul_le_mul_of_nonneg_left hpow (le_max_right c 0)

/-- **Rank-one residue exactness.**  For a holomorphic coefficient `B` on a
ball around zero, the residue vanishes iff `B` factors through `z` by a
holomorphic function on a possibly smaller ball. -/
theorem logResidue_zero_iff_factor_holomorphic {B : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hB : DifferentiableOn ℂ B (ball 0 ρ)) :
    B 0 = 0 ↔
      ∃ ρ' > 0, ∃ C : ℂ → ℂ, DifferentiableOn ℂ C (ball 0 ρ') ∧
        ∀ z ∈ ball 0 ρ' \ {0}, B z = z * C z := by
  constructor
  · intro hB0
    have hdiff0 : DifferentiableAt ℂ B 0 :=
      hB.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
    have hgb : GrowthBoundAtZero B 1 :=
      growthBoundAtZero_one_of_differentiableAt_zero_eq_zero hdiff0 hB0
    have holo : HolomorphicOnPuncturedAtZero B := by
      have hball : ball (0 : ℂ) ρ ∈ 𝓝[≠] (0 : ℂ) :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hρ)
      filter_upwards [hball, self_mem_nhdsWithin] with z hz hzne
      have hzball : z ∈ ball (0 : ℂ) ρ := hz
      exact hB.differentiableAt (Metric.isOpen_ball.mem_nhds hzball)
    obtain ⟨ρ', hρ', C, hC, hEq⟩ :=
      (growthBound_iff_hasHolomorphicFactor holo).mp hgb
    refine ⟨ρ', hρ', C, hC, ?_⟩
    intro z hz
    have hceil : (⌈(1 : ℝ)⌉ : ℤ) = 1 := by norm_num
    simpa [hceil] using hEq z hz
  · rintro ⟨ρ', hρ', C, hC, hEq⟩
    have hdiff0 : DifferentiableAt ℂ B 0 :=
      hB.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
    have hcont : ContinuousAt B 0 := hdiff0.continuousAt
    have hCcont : ContinuousAt C 0 :=
      (hC.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ'))).continuousAt
    have hEq_ev : B =ᶠ[𝓝[≠] (0 : ℂ)] fun z : ℂ => z * C z := by
      have hball' : ball (0 : ℂ) ρ' ∈ 𝓝[≠] (0 : ℂ) :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hρ')
      filter_upwards [hball', self_mem_nhdsWithin] with z hz hzne
      have hzne' : z ≠ 0 := by simpa using hzne
      exact hEq z ⟨hz, hzne'⟩
    have hz0 : Tendsto (fun z : ℂ => z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      change Tendsto (id : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝 0)
      exact (continuous_id.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    have hClim : Tendsto C (𝓝[≠] (0 : ℂ)) (𝓝 (C 0)) :=
      hCcont.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun z : ℂ => z * C z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa using hz0.mul hClim
    have hBlim : Tendsto B (𝓝[≠] (0 : ℂ)) (𝓝 0) := hprod.congr' hEq_ev.symm
    have hBlim0 : Tendsto B (𝓝[≠] (0 : ℂ)) (𝓝 (B 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hBlim0 hBlim

/-- The same exactness stated with the logarithmic form coefficient residue
notation `logResidue`. -/
theorem logResidue_form_zero_iff_factor_holomorphic {B : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hB : DifferentiableOn ℂ B (ball 0 ρ)) :
    logResidue B = 0 ↔
      ∃ ρ' > 0, ∃ C : ℂ → ℂ, DifferentiableOn ℂ C (ball 0 ρ') ∧
        ∀ z ∈ ball 0 ρ' \ {0}, B z = z * C z :=
  logResidue_zero_iff_factor_holomorphic hρ hB

end Mochizuki
