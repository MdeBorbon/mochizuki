module

public import Mochizuki.Parabolic.InitialSingularMetric
public import Mochizuki.Parabolic.ProjectiveLineBundle
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Two-chart singular Hermitian metrics for `O(m)` on the projective line

This module supplies the genuine two-chart metric/connection layer adjoining
`ProjectiveLineBundle` and `InitialSingularMetric`.

A metric datum for `O(m)` consists of local squared norms `h₀` on chart `0`
(coordinate `z`) and `h₁` on chart `1` (coordinate `w = z⁻¹`).  The overlap
compatibility law is
`h₁ w = ‖w‖ ^ (-2 m) * h₀ w⁻¹`, which makes the pointwise squared norm of a
section chart-independent by `sectionNormSq_chart_independent`.

The singular monomial metric `|z|^{-2 a}` on chart `0` and `|w|^{-2(m-a)}` on
chart `1` is `singularLineMetric m a`.  Its connection coefficients are the
holomorphic functions `a/z` and `(m-a)/w`; we prove the overlap transformation
law with the Jacobian `dw/dz = -1/z²` and the frame factor `z^m`.  The smooth
curvature vanishes off the two divisors.  Tensor product adds the weights and
the second weights, so `TwoChartLineMetric.mul` is compatible with `O(m) ⊗
O(n) = O(m+n)`.  All statements are unconditional.

This is the local metric/connection input for the singular Chern–Weil current
of `docs/Plan.md` Plan E, Step 2 (`InitialSingularMetric`).
-/

@[expose] public section

namespace Mochizuki

open Complex Filter Topology Metric Set
open scoped Topology

noncomputable section

/-! ## Two-chart line metrics and section norm compatibility -/

/-- A two-chart Hermitian metric datum on the holomorphic line bundle `O(m)`.
The local squared norms are `h0` on the `z`-chart and `h1` on the `w`-chart;
they are positive off the respective origin (the divisor of the singular
model), and satisfy the transition law on the overlap `w ≠ 0`. -/
structure TwoChartLineMetric (m : ℤ) where
  h0 : ℂ → ℝ
  h1 : ℂ → ℝ
  compat : ∀ w : ℂ, w ≠ 0 → h1 w = ‖w‖ ^ (-2 * (m : ℝ)) * h0 w⁻¹
  pos0 : ∀ z : ℂ, z ≠ 0 → 0 < h0 z

namespace TwoChartLineMetric

variable {m n : ℤ}

/-- Positivity of the second chart follows from overlap compatibility and
positivity of the first chart off the origin. -/
theorem pos1 (M : TwoChartLineMetric m) {w : ℂ} (hw : w ≠ 0) : 0 < M.h1 w := by
  rw [M.compat w hw]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) _)
    (M.pos0 w⁻¹ (inv_ne_zero hw))

/-- The identity metric on `O(0)`: both chart weights are `1`. -/
def one : TwoChartLineMetric 0 where
  h0 := fun _ => 1
  h1 := fun _ => 1
  compat := by
    intro w _
    simp
  pos0 := by
    intro _ _
    norm_num

/-- Tensor product of metric data: local squared norms multiply and degrees add. -/
def mul (M : TwoChartLineMetric m) (N : TwoChartLineMetric n) :
    TwoChartLineMetric (m + n) where
  h0 := fun z => M.h0 z * N.h0 z
  h1 := fun w => M.h1 w * N.h1 w
  compat := by
    intro w hw
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [M.compat w hw, N.compat w hw]
    have hpow : ‖w‖ ^ (-2 * ((m + n : ℤ) : ℝ))
        = ‖w‖ ^ (-2 * (m : ℝ)) * ‖w‖ ^ (-2 * (n : ℝ)) := by
      push_cast
      rw [← Real.rpow_add hwnorm]
      congr 1
      ring
    rw [hpow]
    ring
  pos0 := by
    intro z hz
    exact mul_pos (M.pos0 z hz) (N.pos0 z hz)

/-- Product of two local squared norms is additive at the level of Chern
coefficients: `∂̄` becomes `∂̄` plus `∂̄`.  This is the connection version of
`TwoChartLineMetric.mul`. -/
theorem mul_h0 (M : TwoChartLineMetric m) (N : TwoChartLineMetric n) (z : ℂ) :
    (M.mul N).h0 z = M.h0 z * N.h0 z := rfl

theorem mul_h1 (M : TwoChartLineMetric m) (N : TwoChartLineMetric n) (w : ℂ) :
    (M.mul N).h1 w = M.h1 w * N.h1 w := rfl

/-- The singular monomial metric with weight `a` at `z=0` and `m-a` at
`w=0` (the point at infinity). -/
def singular (m : ℤ) (a : ℝ) : TwoChartLineMetric m where
  h0 := rankOneMetric a
  h1 := rankOneMetric ((m : ℝ) - a)
  compat := by
    intro w hw
    rw [rankOneMetric_eq_norm_rpow, rankOneMetric_eq_norm_rpow]
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hinv : ‖w⁻¹‖ = ‖w‖⁻¹ := norm_inv w
    rw [hinv, Real.inv_rpow hnorm.le]
    have hneg : ‖w‖ ^ (-2 * ((m : ℝ) - a)) =
        ‖w‖ ^ (-2 * (m : ℝ)) * ‖w‖ ^ (2 * a) := by
      rw [← Real.rpow_add hnorm]
      congr 1
      ring
    have hpow : (‖w‖ ^ (-2 * a))⁻¹ = ‖w‖ ^ (2 * a) := by
      have hneg' : -(2 * a) = -2 * a := by ring
      rw [← hneg', Real.rpow_neg hnorm.le, inv_inv]
    rw [hneg, hpow]
  pos0 := by
    intro z hz
    exact rankOneMetric_pos hz

@[simp] theorem singular_h0 (m : ℤ) (a : ℝ) (z : ℂ) :
    (singular m a).h0 z = rankOneMetric a z := rfl

@[simp] theorem singular_h1 (m : ℤ) (a : ℝ) (w : ℂ) :
    (singular m a).h1 w = rankOneMetric ((m : ℝ) - a) w := rfl

/-- The two chart weights of the singular metric sum to the degree `m`:
`a + (m - a) = m`.  The analytic meaning of the two summands as curvature
masses is proved later in `ChernWeilCurrent`. -/
theorem singular_weight_sum (m : ℤ) (a : ℝ) :
    a + ((m : ℝ) - a) = (m : ℝ) := by
  ring

end TwoChartLineMetric

/-! ## Pointwise squared norm of a section in the two charts -/

/-- Squared norm of a section in the `z`-chart. -/
def sectionNormSqChart0 (M : TwoChartLineMetric m) (s0 : ℂ → ℂ) (z : ℂ) : ℝ :=
  M.h0 z * ‖s0 z‖ ^ 2

/-- Squared norm of a section in the `w`-chart. -/
def sectionNormSqChart1 (M : TwoChartLineMetric m) (s1 : ℂ → ℂ) (w : ℂ) : ℝ :=
  M.h1 w * ‖s1 w‖ ^ 2

/-- The two-chart squared norm of a section is chart-independent on the
overlap, provided the section satisfies the `O(m)` transition relation
`s₁(w) = w^m s₀(w⁻¹)`. -/
theorem sectionNormSq_chart_independent {m : ℤ} (M : TwoChartLineMetric m)
    {s0 s1 : ℂ → ℂ} (hs : projLineOverlapRelation m s0 s1)
    {w : ℂ} (hw : w ≠ 0) :
    sectionNormSqChart1 M s1 w = sectionNormSqChart0 M s0 w⁻¹ := by
  unfold sectionNormSqChart1 sectionNormSqChart0
  have htr : s1 w = w ^ m * s0 w⁻¹ := hs w hw
  rw [htr, M.compat w hw, norm_mul, Complex.norm_zpow]
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsquare : (‖w‖ ^ m) ^ 2 = ‖w‖ ^ (2 * (m : ℝ)) := by
    rw [← Real.rpow_intCast (‖w‖) m]
    rw [show (2 * (m : ℝ)) = (m : ℝ) * 2 by ring]
    rw [Real.rpow_mul hnorm.le, Real.rpow_two]
  rw [mul_pow, hsquare]
  have hexp : ‖w‖ ^ (-2 * (m : ℝ)) * ‖w‖ ^ (2 * (m : ℝ)) = 1 := by
    rw [← Real.rpow_add hnorm]
    have : -2 * (m : ℝ) + 2 * (m : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc
    ‖w‖ ^ (-2 * (m : ℝ)) * M.h0 w⁻¹ * (‖w‖ ^ (2 * (m : ℝ)) * ‖s0 w⁻¹‖ ^ 2)
        = (‖w‖ ^ (-2 * (m : ℝ)) * ‖w‖ ^ (2 * (m : ℝ))) *
            (M.h0 w⁻¹ * ‖s0 w⁻¹‖ ^ 2) := by ring
    _ = M.h0 w⁻¹ * ‖s0 w⁻¹‖ ^ 2 := by rw [hexp, one_mul]

/-! ## Singular connection coefficients and overlap law -/

/-- Chern connection coefficient `Ω₀ = a dz/z` in the `z`-chart. -/
def singularChernCoeff0 (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) / z

/-- Chern connection coefficient `Ω₁ = (m-a) dw/w` in the `w`-chart. -/
def singularChernCoeff1 (m : ℤ) (a : ℝ) (w : ℂ) : ℂ :=
  (((m : ℝ) - a : ℝ) : ℂ) / w

@[simp] theorem singularChernCoeff0_apply (a : ℝ) (z : ℂ) :
    singularChernCoeff0 a z = (a : ℂ) / z := rfl

@[simp] theorem singularChernCoeff1_apply (m : ℤ) (a : ℝ) (w : ℂ) :
    singularChernCoeff1 m a w = (((m : ℝ) - a : ℝ) : ℂ) / w := rfl

/-- The local Chern coefficient of the singular metric in the `z`-chart. -/
theorem chernCoeff_singular_h0 (m : ℤ) (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    chernCoeff (TwoChartLineMetric.singular m a).h0 z = singularChernCoeff0 a z := by
  change chernCoeff (rankOneMetric a) z = (a : ℂ) / z
  exact chernCoeff_rankOneMetric hz

/-- The local Chern coefficient of the singular metric in the `w`-chart. -/
theorem chernCoeff_singular_h1 (m : ℤ) (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    chernCoeff (TwoChartLineMetric.singular m a).h1 w = singularChernCoeff1 m a w := by
  change chernCoeff (rankOneMetric ((m : ℝ) - a)) w = (((m : ℝ) - a : ℝ) : ℂ) / w
  exact chernCoeff_rankOneMetric hw

/-- Frame transition from chart `1` to chart `0`: `g(z) = z^m`. -/
def frameTransition (m : ℤ) (z : ℂ) : ℂ := z ^ m

/-- Derivative of the frame transition divided by its value is `m/z`. -/
theorem deriv_frameTransition_div (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    deriv (frameTransition m) z / frameTransition m z = (m : ℂ) / z := by
  unfold frameTransition
  rw [deriv_zpow]
  have hcoe : (m : ℂ) * z ^ (m - 1) = (m : ℂ) * (z ^ m / z) := by
    congr 1
    rw [zpow_sub_one₀ hz, div_eq_mul_inv]
  rw [hcoe]
  field_simp [hz]

/-- **Overlap transformation of the Chern connection coefficient.**  Under the
coordinate change `w = z⁻¹` (`dw/dz = -z⁻²`), the `w`-chart coefficient
`(m-a)/w` pulls back to `a/z - g'(z)/g(z)` with `g(z)=z^m`.  This is the
rank-one gauge transformation law with the frame factor `z^m`. -/
theorem singularConnection_overlap_pullback (m : ℤ) (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    singularChernCoeff1 m a z⁻¹ * (-(1 / z ^ 2)) =
      singularChernCoeff0 a z - deriv (frameTransition m) z / frameTransition m z := by
  rw [singularChernCoeff1_apply, singularChernCoeff0_apply,
    deriv_frameTransition_div m hz]
  have hzpow : z⁻¹ ^ (-1 : ℤ) = z := by
    rw [zpow_neg, zpow_one, inv_inv]
  push_cast
  field_simp [hz]
  ring

/-! ## Smooth curvature vanishes off the divisor -/

/-- The `(1,1)` curvature coefficient `∂̄ Ω` in the `z`-chart, away from `z=0`,
vanishes. -/
theorem singularCurvature0_eq_zero (m : ℤ) (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    partialZbar (fun w => chernCoeff (TwoChartLineMetric.singular m a).h0 w) z = 0 := by
  have hev : (fun w => chernCoeff (TwoChartLineMetric.singular m a).h0 w)
      =ᶠ[𝓝 z] (fun w => (a : ℂ) / w) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    have hw' : w ≠ 0 := by simpa using hw
    rw [chernCoeff_singular_h0 m a hw']
    rfl
  unfold partialZbar
  rw [hev.fderiv_eq]
  exact partialZbar_div (a := a) hz

/-- The `(1,1)` curvature coefficient `∂̄ Ω` in the `w`-chart, away from `w=0`,
vanishes. -/
theorem singularCurvature1_eq_zero (m : ℤ) (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    partialZbar (fun v => chernCoeff (TwoChartLineMetric.singular m a).h1 v) w = 0 := by
  have hev : (fun v => chernCoeff (TwoChartLineMetric.singular m a).h1 v)
      =ᶠ[𝓝 w] (fun v => (((m : ℝ) - a : ℝ) : ℂ) / v) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with v hv
    have hv' : v ≠ 0 := by simpa using hv
    rw [chernCoeff_singular_h1 m a hv']
    rfl
  unfold partialZbar
  rw [hev.fderiv_eq]
  exact partialZbar_div (a := (m : ℝ) - a) hw

/-! ## Tensor product and elementary regressions -/

/-- Off the origin, tensor product of singular monomial metrics is the singular
metric with summed weights in the `z`-chart: `|z|^{-2a}|z|^{-2b} =
|z|^{-2(a+b)}`. -/
theorem singular_mul_singular_h0 {m n : ℤ} (a b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ((TwoChartLineMetric.singular m a).mul (TwoChartLineMetric.singular n b)).h0 z =
      (TwoChartLineMetric.singular (m + n) (a + b)).h0 z := by
  simp only [TwoChartLineMetric.mul, TwoChartLineMetric.singular_h0,
    rankOneMetric_eq_norm_rpow]
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [← Real.rpow_add hpos]
  congr 1
  ring

/-- Off the origin, tensor product of singular monomial metrics is the singular
metric with summed weights in the `w`-chart. -/
theorem singular_mul_singular_h1 {m n : ℤ} (a b : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ((TwoChartLineMetric.singular m a).mul (TwoChartLineMetric.singular n b)).h1 w =
      (TwoChartLineMetric.singular (m + n) (a + b)).h1 w := by
  simp only [TwoChartLineMetric.mul, TwoChartLineMetric.singular_h1,
    rankOneMetric_eq_norm_rpow]
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [← Real.rpow_add hpos]
  congr 1
  push_cast
  ring

/-- Tensor product of singular monomial metrics is the singular metric with
summed weights on the entire punctured overlap. -/
theorem singular_mul_singular_off {m n : ℤ} (a b : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ((TwoChartLineMetric.singular m a).mul (TwoChartLineMetric.singular n b)).h1 w =
      (TwoChartLineMetric.singular (m + n) (a + b)).h1 w :=
  singular_mul_singular_h1 a b hw

end

end Mochizuki
