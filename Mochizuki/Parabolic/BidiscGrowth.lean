module

public import Mochizuki.Parabolic.Removable
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Statement and nonvacuity tests for punctured-bidisc factorization

This module deliberately separates the elementary statement/test layer from the
analytic existence theorem.  The growth quantifiers are the ones in Plan D:
one constant and one common radius for each positive `ε`, with both coordinates
punctured.  No value on either coordinate axis enters any of the predicates.
-/

namespace Mochizuki.MultiVariableTests

noncomputable section

open Filter Topology Metric Set Function
open scoped Topology ComplexConjugate

/-- The punctured bidisc, as a subset of the complex product space. -/
def PuncturedBidisc (r s : ℝ) : Set (ℂ × ℂ) :=
  (ball 0 r \ {0}) ×ˢ (ball 0 s \ {0})

/-- Joint complex differentiability on a punctured bidisc. -/
def HolomorphicOnPuncturedBidisc (f : ℂ × ℂ → ℂ) (r s : ℝ) : Prop :=
  DifferentiableOn ℂ f (PuncturedBidisc r s)

/-- The Plan D two-variable growth bound at the origin.  For every `ε > 0`
there are `C ≥ 0` and `δ > 0` such that the estimate holds whenever
`0 < ‖z‖ < δ` and `0 < ‖w‖ < δ`. -/
def BidiscGrowthBoundAtZero (f : ℂ × ℂ → ℂ) (q₁ q₂ : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0,
    ∀ z w : ℂ, 0 < ‖z‖ → ‖z‖ < δ → 0 < ‖w‖ → ‖w‖ < δ →
      ‖f (z, w)‖ ≤ C * ‖z‖ ^ (q₁ - ε) * ‖w‖ ^ (q₂ - ε)

/-- A joint holomorphic factor on a full bidisc, with the required identity
only on the punctured bidisc. -/
def HasBidiscHolomorphicFactorAtZero (f : ℂ × ℂ → ℂ) (q₁ q₂ : ℝ) : Prop :=
  ∃ ρ > 0, ∃ g : ℂ × ℂ → ℂ,
    DifferentiableOn ℂ g (ball 0 ρ ×ˢ ball 0 ρ) ∧
      ∀ z w : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → 0 < ‖w‖ → ‖w‖ < ρ →
        f (z, w) = z ^ (⌈q₁⌉ : ℤ) * w ^ (⌈q₂⌉ : ℤ) * g (z, w)

/-- Arbitrary replacement values on the two coordinate axes.  The first axis
has priority at the origin; this convention is irrelevant on the punctured
bidisc. -/
def updateAxes (f : ℂ × ℂ → ℂ) (a b : ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  if p.1 = 0 then a p.2 else if p.2 = 0 then b p.1 else f p

@[simp] lemma updateAxes_of_ne {f : ℂ × ℂ → ℂ} {a b : ℂ → ℂ}
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    updateAxes f a b (z, w) = f (z, w) := by
  simp [updateAxes, hz, hw]

/-- Integral monomials satisfy every growth bound whose two exponents are no
larger than the corresponding integral orders. -/
theorem bidiscGrowthBoundAtZero_zpow_mul_zpow {n m : ℤ} {q₁ q₂ : ℝ}
    (hq₁ : q₁ ≤ (n : ℝ)) (hq₂ : q₂ ≤ (m : ℝ)) :
    BidiscGrowthBoundAtZero (fun p : ℂ × ℂ => p.1 ^ n * p.2 ^ m) q₁ q₂ := by
  intro ε hε
  refine ⟨1, zero_le_one, 1, zero_lt_one, ?_⟩
  intro z w hz hzδ hw hwδ
  have hz1 : ‖z‖ ≤ 1 := by simpa using hzδ.le
  have hw1 : ‖w‖ ≤ 1 := by simpa using hwδ.le
  have hzn : ‖z‖ ^ (n : ℝ) ≤ ‖z‖ ^ (q₁ - ε) :=
    Real.rpow_le_rpow_of_exponent_ge hz hz1 (by linarith)
  have hwm : ‖w‖ ^ (m : ℝ) ≤ ‖w‖ ^ (q₂ - ε) :=
    Real.rpow_le_rpow_of_exponent_ge hw hw1 (by linarith)
  change ‖z ^ n * w ^ m‖ ≤ 1 * ‖z‖ ^ (q₁ - ε) * ‖w‖ ^ (q₂ - ε)
  rw [norm_mul, Complex.norm_zpow, Complex.norm_zpow,
    ← Real.rpow_intCast, ← Real.rpow_intCast, one_mul]
  calc
    ‖z‖ ^ (n : ℝ) * ‖w‖ ^ (m : ℝ)
        ≤ ‖z‖ ^ (q₁ - ε) * ‖w‖ ^ (m : ℝ) :=
      mul_le_mul_of_nonneg_right hzn (Real.rpow_nonneg hw.le _)
    _ ≤ ‖z‖ ^ (q₁ - ε) * ‖w‖ ^ (q₂ - ε) :=
      mul_le_mul_of_nonneg_left hwm (Real.rpow_nonneg hz.le _)

/-- An integral monomial has the evident joint holomorphic factor at its own
integral orders. -/
theorem hasBidiscHolomorphicFactorAtZero_zpow_mul_zpow (n m : ℤ) :
    HasBidiscHolomorphicFactorAtZero
      (fun p : ℂ × ℂ => p.1 ^ n * p.2 ^ m) (n : ℝ) (m : ℝ) := by
  refine ⟨1, zero_lt_one, fun _ => 1, differentiableOn_const _, ?_⟩
  intro z w hz hzρ hw hwρ
  simp

/-- The same monomial factor at arbitrary real orders with prescribed
ceilings. -/
theorem hasBidiscHolomorphicFactorAtZero_zpow_mul_zpow_of_ceil_eq
    {n m : ℤ} {q₁ q₂ : ℝ} (hq₁ : ⌈q₁⌉ = n) (hq₂ : ⌈q₂⌉ = m) :
    HasBidiscHolomorphicFactorAtZero
      (fun p : ℂ × ℂ => p.1 ^ n * p.2 ^ m) q₁ q₂ := by
  refine ⟨1, zero_lt_one, fun _ => 1, differentiableOn_const _, ?_⟩
  intro z w hz hzρ hw hwρ
  rw [hq₁, hq₂]
  simp

/-- For every real `q₁ ∈ (n-1,n]` and `q₂ ∈ (m-1,m]`, the integral monomial
of orders `(n,m)` satisfies both the growth hypothesis and the factor
conclusion with ceilings `(n,m)`.  This is the general real/integer exponent
algebra test, including integral and fractional orders. -/
theorem monomial_growthAndFactor_of_mem_Ioc {n m : ℤ} {q₁ q₂ : ℝ}
    (hq₁ : q₁ ∈ Ioc ((n : ℝ) - 1) (n : ℝ))
    (hq₂ : q₂ ∈ Ioc ((m : ℝ) - 1) (m : ℝ)) :
    BidiscGrowthBoundAtZero (fun p : ℂ × ℂ => p.1 ^ n * p.2 ^ m) q₁ q₂ ∧
      HasBidiscHolomorphicFactorAtZero
        (fun p : ℂ × ℂ => p.1 ^ n * p.2 ^ m) q₁ q₂ := by
  have hceil₁ : ⌈q₁⌉ = n := Int.ceil_eq_iff.mpr hq₁
  have hceil₂ : ⌈q₂⌉ = m := Int.ceil_eq_iff.mpr hq₂
  exact ⟨bidiscGrowthBoundAtZero_zpow_mul_zpow hq₁.2 hq₂.2,
    hasBidiscHolomorphicFactorAtZero_zpow_mul_zpow_of_ceil_eq hceil₁ hceil₂⟩

/-- Negative integral orders are nonvacuous. -/
theorem negative_monomial_growth :
    BidiscGrowthBoundAtZero
      (fun p : ℂ × ℂ => p.1 ^ (-2 : ℤ) * p.2 ^ (-1 : ℤ)) (-2) (-1) :=
  bidiscGrowthBoundAtZero_zpow_mul_zpow (by norm_num) (by norm_num)

/-- Negative integral orders also have the predicted factorization. -/
theorem negative_monomial_factor :
    HasBidiscHolomorphicFactorAtZero
      (fun p : ℂ × ℂ => p.1 ^ (-2 : ℤ) * p.2 ^ (-1 : ℤ)) (-2) (-1) := by
  simpa using hasBidiscHolomorphicFactorAtZero_zpow_mul_zpow (-2) (-1)

/-- The fractional exponents `q₁ = q₂ = 1/2` give ceiling exponents one. -/
theorem fractional_monomial_growth :
    BidiscGrowthBoundAtZero (fun p : ℂ × ℂ => p.1 * p.2) (1 / 2) (1 / 2) := by
  simpa using
    (bidiscGrowthBoundAtZero_zpow_mul_zpow (n := 1) (m := 1)
      (q₁ := (1 / 2 : ℝ)) (q₂ := (1 / 2 : ℝ)) (by norm_num) (by norm_num))

/-- The fractional-order monomial factors as `z * w * 1`. -/
theorem fractional_monomial_factor :
    HasBidiscHolomorphicFactorAtZero (fun p : ℂ × ℂ => p.1 * p.2) (1 / 2) (1 / 2) := by
  refine ⟨1, zero_lt_one, fun _ => 1, differentiableOn_const _, ?_⟩
  intro z w hz hzρ hw hwρ
  norm_num

/-- The real-valued function `|z| ^ (-1/2)`, coerced to `ℂ`.  Lean's
convention for `0` to a negative real power determines its irrelevant value at
zero. -/
def normRpowCounterexample (z : ℂ) : ℂ := ((‖z‖ ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

/-- The non-holomorphic norm power satisfies the scalar quantified growth
bound at exponent `-1/2`. -/
theorem growthBoundAtZero_normRpowCounterexample :
    GrowthBoundAtZero normRpowCounterexample (-1 / 2) := by
  intro ε hε
  refine ⟨1, zero_le_one, ?_⟩
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ ≤ 1 :=
    Mochizuki.tendsto_norm_nhdsNE_zero_nhds.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hsmall, self_mem_nhdsWithin] with z hz1 hz0
  have hz : z ≠ 0 := by simpa using hz0
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  change ‖((‖z‖ ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
    1 * ‖z‖ ^ ((-1 / 2 : ℝ) - ε)
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hpos.le _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge hpos hz1 (by linarith)

/-- Along positive real points, the norm of `normRpowCounterexample` tends to
`atTop`. -/
theorem tendsto_norm_normRpowCounterexample_atTop :
    Tendsto (fun x : ℝ => ‖normRpowCounterexample (x : ℂ)‖) (𝓝[>] 0) atTop := by
  refine (tendsto_rpow_neg_nhdsGT_zero (y := (-1 / 2 : ℝ)) (by norm_num)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [normRpowCounterexample, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx.le _), Complex.norm_of_nonneg hx.le]

/-- The coercion of the positive real axis to `ℂ` tends to the punctured
neighbourhood filter at zero. -/
theorem tendsto_ofReal_nhdsGT_zero_nhdsNE_zero :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using Complex.ofReal_ne_zero.mpr (ne_of_gt hx)

/-- No analytic factor exists: at `q = -1/2` the ceiling is zero, so such a
factor would bound the unbounded norm power near the origin. -/
theorem not_hasAnalyticFactorAtZero_normRpowCounterexample :
    ¬ HasAnalyticFactorAtZero normRpowCounterexample (-1 / 2) := by
  rintro ⟨g, hg, heq⟩
  have hmap_nhds : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have heq_real : ∀ᶠ x : ℝ in 𝓝[>] 0,
      normRpowCounterexample (x : ℂ) = g (x : ℂ) := by
    filter_upwards [tendsto_ofReal_nhdsGT_zero_nhdsNE_zero.eventually heq] with x hx
    have hceil : ⌈(-1 / 2 : ℝ)⌉ = 0 := by norm_num
    simpa [hceil] using hx
  have htop : Tendsto (fun x : ℝ => ‖g (x : ℂ)‖) (𝓝[>] 0) atTop := by
    refine tendsto_norm_normRpowCounterexample_atTop.congr' ?_
    filter_upwards [heq_real] with x hx
    rw [hx]
  have hfinite : Tendsto (fun x : ℝ => ‖g (x : ℂ)‖) (𝓝[>] 0) (𝓝 ‖g 0‖) := by
    simpa using (Filter.Tendsto.comp hg.continuousAt hmap_nhds).norm
  exact (not_tendsto_atTop_of_tendsto_nhds hfinite) htop

/-- Explicit-ball factorization is impossible as well. -/
theorem not_hasHolomorphicFactorAtZero_normRpowCounterexample :
    ¬ HasHolomorphicFactorAtZero normRpowCounterexample (-1 / 2) := by
  rw [Mochizuki.hasHolomorphicFactor_iff_hasAnalyticFactor]
  exact not_hasAnalyticFactorAtZero_normRpowCounterexample

/-- Thus the growth bound alone cannot be dropped from the holomorphy
hypothesis: this function is not holomorphic on any punctured neighbourhood
of zero. -/
theorem not_holomorphicOnPuncturedAtZero_normRpowCounterexample :
    ¬ HolomorphicOnPuncturedAtZero normRpowCounterexample := by
  intro hf
  exact not_hasAnalyticFactorAtZero_normRpowCounterexample
    (Mochizuki.hasAnalyticFactor_of_growthBound hf
      growthBoundAtZero_normRpowCounterexample)

/-- The one-variable counterexample, regarded as a function on the bidisc and
independent of the second coordinate. -/
def bidiscNormRpowCounterexample (p : ℂ × ℂ) : ℂ := normRpowCounterexample p.1

@[simp] lemma norm_normRpowCounterexample {z : ℂ} (hz : 0 < ‖z‖) :
    ‖normRpowCounterexample z‖ = ‖z‖ ^ (-1 / 2 : ℝ) := by
  simp [normRpowCounterexample, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hz.le _)]

/-- The bidisc lift satisfies the two-variable growth bound with exponents
`(-1/2, 0)`.  The second factor is at least one because its exponent is
negative and `0 < ‖w‖ < 1`. -/
theorem bidiscGrowthBoundAtZero_normRpowCounterexample :
    BidiscGrowthBoundAtZero bidiscNormRpowCounterexample (-1 / 2) 0 := by
  intro ε hε
  refine ⟨1, zero_le_one, 1, zero_lt_one, ?_⟩
  intro z w hz hzδ hw hwδ
  have hz1 : ‖z‖ ≤ 1 := by simpa using hzδ.le
  have hw1 : ‖w‖ ≤ 1 := by simpa using hwδ.le
  have hzr : ‖z‖ ^ (-1 / 2 : ℝ) ≤ ‖z‖ ^ ((-1 / 2 : ℝ) - ε) :=
    Real.rpow_le_rpow_of_exponent_ge hz hz1 (by linarith)
  have hw0 : (1 : ℝ) ≤ ‖w‖ ^ ((0 : ℝ) - ε) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hw hw1
      (show (0 : ℝ) - ε ≤ 0 by linarith)
    simpa using h
  change ‖normRpowCounterexample z‖ ≤
    1 * ‖z‖ ^ ((-1 / 2 : ℝ) - ε) * ‖w‖ ^ ((0 : ℝ) - ε)
  rw [norm_normRpowCounterexample hz]
  calc
    ‖z‖ ^ (-1 / 2 : ℝ) ≤ ‖z‖ ^ ((-1 / 2 : ℝ) - ε) := hzr
    _ = ‖z‖ ^ ((-1 / 2 : ℝ) - ε) * 1 := by ring
    _ ≤ ‖z‖ ^ ((-1 / 2 : ℝ) - ε) * ‖w‖ ^ ((0 : ℝ) - ε) :=
      mul_le_mul_of_nonneg_left hw0 (Real.rpow_nonneg hz.le _)
    _ = 1 * ‖z‖ ^ ((-1 / 2 : ℝ) - ε) * ‖w‖ ^ ((0 : ℝ) - ε) := by ring

/-- The bidisc lift has no joint holomorphic factor.  Fixing a nonzero second
coordinate would otherwise give the forbidden one-variable analytic factor. -/
theorem not_hasBidiscHolomorphicFactorAtZero_normRpowCounterexample :
    ¬ HasBidiscHolomorphicFactorAtZero bidiscNormRpowCounterexample (-1 / 2) 0 := by
  rintro ⟨ρ, hρ, g, hg, heq⟩
  let w : ℂ := (ρ / 2 : ℝ)
  have hwpos_real : 0 < ρ / 2 := by linarith
  have hwpos : 0 < ‖w‖ := by
    rw [show w = (ρ / 2 : ℝ) from rfl, Complex.norm_of_nonneg hwpos_real.le]
    exact hwpos_real
  have hwρ : ‖w‖ < ρ := by
    rw [show w = (ρ / 2 : ℝ) from rfl, Complex.norm_of_nonneg hwpos_real.le]
    linarith
  let g₁ : ℂ → ℂ := fun z => g (z, w)
  have hg₁on : DifferentiableOn ℂ g₁ (ball 0 ρ) := by
    intro z hz
    have hwball : w ∈ ball (0 : ℂ) ρ := by
      simpa [Metric.mem_ball, dist_zero_right] using hwρ
    have hpair : (z, w) ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ := ⟨hz, hwball⟩
    have hdat : DifferentiableAt ℂ g (z, w) :=
      (hg (z, w) hpair).differentiableAt
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hpair)
    exact (hdat.comp z (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt
  have hg₁ : AnalyticAt ℂ g₁ 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)] with z hz
    exact hg₁on.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  apply not_hasAnalyticFactorAtZero_normRpowCounterexample
  refine ⟨g₁, hg₁, ?_⟩
  have hmem : ball (0 : ℂ) ρ ∈ 𝓝[≠] 0 :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hρ)
  filter_upwards [hmem, self_mem_nhdsWithin] with z hzball hz0
  have hz : z ≠ 0 := by simpa using hz0
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzρ : ‖z‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hzball
  have h := heq z w hzpos hzρ hwpos hwρ
  norm_num [bidiscNormRpowCounterexample, g₁] at h ⊢
  exact h

/-- Changing arbitrary values on the axes preserves punctured holomorphy. -/
theorem holomorphicOnPuncturedBidisc_updateAxes {f : ℂ × ℂ → ℂ} {r s : ℝ}
    (a b : ℂ → ℂ) (hf : HolomorphicOnPuncturedBidisc f r s) :
    HolomorphicOnPuncturedBidisc (updateAxes f a b) r s := by
  apply hf.congr
  intro p hp
  have hp₁ : p.1 ≠ 0 := by
    exact hp.1.2
  have hp₂ : p.2 ≠ 0 := by
    exact hp.2.2
  change updateAxes f a b (p.1, p.2) = f (p.1, p.2)
  exact updateAxes_of_ne hp₁ hp₂

/-- Arbitrary axis values do not affect the quantified growth bound. -/
theorem bidiscGrowthBoundAtZero_updateAxes {f : ℂ × ℂ → ℂ} {q₁ q₂ : ℝ}
    (a b : ℂ → ℂ) (hf : BidiscGrowthBoundAtZero f q₁ q₂) :
    BidiscGrowthBoundAtZero (updateAxes f a b) q₁ q₂ := by
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hbound⟩ := hf ε hε
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro z w hz hzδ hw hwδ
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz
  have hw0 : w ≠ 0 := norm_pos_iff.mp hw
  simpa only [updateAxes_of_ne hz0 hw0] using hbound z w hz hzδ hw hwδ

/-- Arbitrary axis values do not affect the punctured factor identity or the
joint holomorphy required of the factor. -/
theorem hasBidiscHolomorphicFactorAtZero_updateAxes {f : ℂ × ℂ → ℂ} {q₁ q₂ : ℝ}
    (a b : ℂ → ℂ) (hf : HasBidiscHolomorphicFactorAtZero f q₁ q₂) :
    HasBidiscHolomorphicFactorAtZero (updateAxes f a b) q₁ q₂ := by
  obtain ⟨ρ, hρ, g, hg, heq⟩ := hf
  refine ⟨ρ, hρ, g, hg, ?_⟩
  intro z w hz hzρ hw hwρ
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz
  have hw0 : w ≠ 0 := norm_pos_iff.mp hw
  rw [updateAxes_of_ne hz0 hw0]
  exact heq z w hz hzρ hw hwρ

/-- Combining the tests: after arbitrary axis replacement, the negative
monomial still satisfies both the analytic hypothesis on the punctured bidisc
and the growth/factor conclusions. -/
theorem negative_monomial_arbitrary_axes (a b : ℂ → ℂ) :
    HolomorphicOnPuncturedBidisc
        (updateAxes (fun p : ℂ × ℂ => p.1 ^ (-2 : ℤ) * p.2 ^ (-1 : ℤ)) a b) 2 2 ∧
      BidiscGrowthBoundAtZero
        (updateAxes (fun p : ℂ × ℂ => p.1 ^ (-2 : ℤ) * p.2 ^ (-1 : ℤ)) a b) (-2) (-1) ∧
      HasBidiscHolomorphicFactorAtZero
        (updateAxes (fun p : ℂ × ℂ => p.1 ^ (-2 : ℤ) * p.2 ^ (-1 : ℤ)) a b) (-2) (-1) := by
  have holo : HolomorphicOnPuncturedBidisc
      (fun p : ℂ × ℂ => p.1 ^ (-2 : ℤ) * p.2 ^ (-1 : ℤ)) 2 2 := by
    intro p hp
    have hp₁ : p.1 ≠ 0 := hp.1.2
    have hp₂ : p.2 ≠ 0 := hp.2.2
    exact ((differentiableAt_fst.zpow (Or.inl hp₁)).mul
      (differentiableAt_snd.zpow (Or.inl hp₂))).differentiableWithinAt
  exact ⟨holomorphicOnPuncturedBidisc_updateAxes a b holo,
    bidiscGrowthBoundAtZero_updateAxes a b negative_monomial_growth,
    hasBidiscHolomorphicFactorAtZero_updateAxes a b negative_monomial_factor⟩


end
end Mochizuki.MultiVariableTests
