module

public import Mochizuki.Parabolic.InitialSingularMetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
Local integrability of the rank-one singular power metric on `ℂ`.

The squared norm `rankOneMetric a z = (normSq z)^(-a)` has norm
`‖z‖^(-2a)`.  In real dimension two this is locally integrable precisely for
`a < 1`; the theorem below proves the sufficient direction `a < 1` using the
general norm-bound criterion `MeasureTheory.locallyIntegrable_of_norm_le_rpow`,
together with measurability and integrability on every ball.  This closes the
elementary local-integrability part of the Plan E singular-metric gap.  It does
not compute a divisor current or a global Chern–Weil mass.
-/

@[expose] public section

namespace Mochizuki

open MeasureTheory Complex Filter Topology
open scoped Topology

noncomputable section

/-- Measurability of the rank-one singular metric; away from zero it is a
continuous power of the norm. -/
theorem measurable_rankOneMetric (a : ℝ) :
    Measurable (fun z : ℂ => rankOneMetric a z) := by
  have hcont : ContinuousOn (fun z : ℂ => rankOneMetric a z) ({0}ᶜ : Set ℂ) := by
    apply ContinuousOn.congr
      (ContinuousOn.rpow_const (f := fun z : ℂ => ‖z‖)
        continuous_norm.continuousOn (p := -2 * a) ?_)
    · intro z _
      exact rankOneMetric_eq_norm_rpow a z
    · intro z hz
      left
      exact norm_ne_zero_iff.mpr (by simpa using hz)
  exact measurable_of_continuousOn_compl_singleton (0 : ℂ) hcont

/-- The singular power metric `|z|^{-2a}` is locally integrable on `ℂ` for
`a < 1` (real dimension two). -/
theorem locallyIntegrable_rankOneMetric_of_lt_one {a : ℝ} (ha : a < 1) :
    LocallyIntegrable (fun z : ℂ => rankOneMetric a z) volume := by
  have hdim : 1 ≤ Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex]
    norm_num
  have hα : 2 * a < (Module.finrank ℝ ℂ : ℝ) := by
    rw [Complex.finrank_real_complex]
    norm_num
    linarith
  apply MeasureTheory.locallyIntegrable_of_norm_le_rpow (μ := volume)
    (f := fun z : ℂ => rankOneMetric a z) (C := 1) (α := 2 * a) hdim hα ?_ ?_
  · refine Filter.Eventually.of_forall ?_
    intro z
    rw [rankOneMetric_eq_norm_rpow]
    have hnonneg : 0 ≤ ‖z‖ ^ (-2 * a) := Real.rpow_nonneg (norm_nonneg z) _
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, one_mul]
    norm_num
  · exact (measurable_rankOneMetric a).aestronglyMeasurable

/-- Every closed ball is integrable for `a < 1`. -/
theorem integrableOn_closedBall_rankOneMetric_of_lt_one {a : ℝ} (ha : a < 1)
    (R : ℝ) :
    IntegrableOn (fun z : ℂ => rankOneMetric a z) (Metric.closedBall (0 : ℂ) R)
      volume :=
  (locallyIntegrable_iff.mp (locallyIntegrable_rankOneMetric_of_lt_one ha)) _
    (isCompact_closedBall 0 R)

/-- Every open ball is integrable for `a < 1`. -/
theorem integrableOn_ball_rankOneMetric_of_lt_one {a : ℝ} (ha : a < 1)
    (R : ℝ) :
    IntegrableOn (fun z : ℂ => rankOneMetric a z) (Metric.ball (0 : ℂ) R)
      volume :=
  (integrableOn_closedBall_rankOneMetric_of_lt_one ha R).mono_set
    Metric.ball_subset_closedBall

/-- In particular the integrand is integrable near every point for
`a < 1`. -/
theorem integrableAt_rankOneMetric_of_lt_one {a : ℝ} (ha : a < 1) (z : ℂ) :
    IntegrableAtFilter (fun w : ℂ => rankOneMetric a w) (𝓝 z) volume :=
  locallyIntegrable_rankOneMetric_of_lt_one ha z

/-- Local integrability of the two-factor product metric in the split surface
chart: if both weights are `< 1`, the product `rankOneMetric a₁ z₁ *
rankOneMetric a₂ z₂` is integrable on every ball of `ℂ × ℂ`. -/
theorem integrableOn_ball_productInitialMetric_of_lt_one {a₁ a₂ : ℝ}
    (h₁ : a₁ < 1) (h₂ : a₂ < 1) (R : ℝ) :
    IntegrableOn (fun p : ℂ × ℂ => productInitialMetric a₁ a₂ p)
      (Metric.ball (0 : ℂ × ℂ) R) volume := by
  have h₁int : Integrable (fun z : ℂ => rankOneMetric a₁ z)
      (volume.restrict (Metric.closedBall (0 : ℂ) R)) :=
    integrableOn_closedBall_rankOneMetric_of_lt_one h₁ R
  have h₂int : Integrable (fun z : ℂ => rankOneMetric a₂ z)
      (volume.restrict (Metric.closedBall (0 : ℂ) R)) :=
    integrableOn_closedBall_rankOneMetric_of_lt_one h₂ R
  have hprod := h₁int.mul_prod h₂int
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℂ ℂ] at hprod
  have hball : Metric.ball (0 : ℂ × ℂ) R ⊆
      Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) R := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hp
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt ((le_max_left _ _).trans_lt hp)
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt ((le_max_right _ _).trans_lt hp)
  exact IntegrableOn.mono_set hprod hball

/-- The product initial metric is therefore locally integrable on the split
chart whenever both weights are below `1`. -/
theorem locallyIntegrable_productInitialMetric_of_lt_one {a₁ a₂ : ℝ}
    (h₁ : a₁ < 1) (h₂ : a₂ < 1) :
    LocallyIntegrable (fun p : ℂ × ℂ => productInitialMetric a₁ a₂ p) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ × ℂ)
  exact IntegrableOn.mono_set
    (integrableOn_ball_productInitialMetric_of_lt_one h₁ h₂ R) hR

end

end Mochizuki
