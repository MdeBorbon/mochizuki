module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Scalar boundary lemma on a punctured disc

For a real exponent `q`, we relate the growth condition
`‖f z‖ ≤ C_ε * ‖z‖ ^ (q - ε)` for every `ε > 0` to the existence of a
holomorphic function `g` on a neighbourhood of `0` such that
`f z = z ^ ⌈q⌉ * g z` on a punctured neighbourhood of `0`.

The proof uses Riemann's removable singularity theorem in the little-o form
`Complex.differentiableOn_update_limUnder_of_isLittleO` applied to
`z ↦ z ^ (-⌈q⌉) * f z`.

Integration note: the definitions and analytic proof through
`growthBound_iff_hasHolomorphicFactor` are from swarm member m3's
`.ultramath/smy8ml60u/m3/Removable.lean`. Member m11 read the complete
argument, independently re-elaborated it, and added the concrete tests at the
end of this file. No repository source outside `.ultramath` is modified.
-/

@[expose] public section

namespace Mochizuki

noncomputable section

open Filter Topology Metric Set
open scoped Topology

/-- `f` is complex differentiable on a punctured neighbourhood of `0`.
No value of `f` at `0` is required. -/
def HolomorphicOnPuncturedAtZero (f : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] 0, DifferentiableAt ℂ f z

/-- Big-O form of the growth condition at `0` for exponent `q`:
for every `ε > 0`, `‖f z‖ ≤ C * ‖z‖ ^ (q - ε)` on a punctured neighbourhood. -/
def GrowthBoundAtZero (f : ℂ → ℂ) (q : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝[≠] 0, ‖f z‖ ≤ C * ‖z‖ ^ (q - ε)

/-- Little-o form of the growth condition at `0` for exponent `q`:
`‖f z‖ / ‖z‖ ^ (q - ε) → 0` as `z → 0` in the punctured sense, for every `ε > 0`. -/
def LittleOGrowthBoundAtZero (f : ℂ → ℂ) (q : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun z : ℂ => ‖f z‖ / ‖z‖ ^ (q - ε)) (𝓝[≠] 0) (𝓝 0)

/-- Existence of a holomorphic factor on an explicit ball around `0`. -/
def HasHolomorphicFactorAtZero (f : ℂ → ℂ) (q : ℝ) : Prop :=
  ∃ ρ > 0, ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (ball 0 ρ) ∧
      ∀ z ∈ ball 0 ρ \ {0}, f z = z ^ (⌈q⌉ : ℤ) * g z

/-- Existence of a function analytic at `0` which factors `f` on a punctured
neighbourhood of `0`. -/
def HasAnalyticFactorAtZero (f : ℂ → ℂ) (q : ℝ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    ∀ᶠ z in 𝓝[≠] 0, f z = z ^ (⌈q⌉ : ℤ) * g z

/-- `‖z‖` tends to `0` along the punctured neighbourhood filter. -/
lemma tendsto_norm_nhdsNE_zero_nhds :
    Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖(0 : ℂ)‖) :=
    (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  simpa using h

/-- `‖z‖ ^ a → 0` along the punctured neighbourhood filter for `a > 0`. -/
lemma tendsto_norm_rpow_nhdsNE_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℂ => ‖z‖ ^ a) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_norm_nhdsNE_zero_nhds.rpow_const_nhds_zero ha

/-- Big-O for every `ε > 0` is equivalent to little-o for every `ε > 0`. -/
theorem growthBoundAtZero_iff_littleOGrowthBoundAtZero (f : ℂ → ℂ) (q : ℝ) :
    GrowthBoundAtZero f q ↔ LittleOGrowthBoundAtZero f q := by
  constructor
  · intro hA ε hε
    obtain ⟨C, _, hC⟩ := hA (ε / 2) (half_pos hε)
    have hupper : Tendsto (fun z : ℂ => C * ‖z‖ ^ (ε / 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_norm_rpow_nhdsNE_zero (half_pos hε)).const_mul C
    have hnonneg : ∀ᶠ z in 𝓝[≠] 0, 0 ≤ ‖f z‖ / ‖z‖ ^ (q - ε) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz)
      exact div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hzpos _).le
    have hbound : ∀ᶠ z in 𝓝[≠] 0,
        ‖f z‖ / ‖z‖ ^ (q - ε) ≤ C * ‖z‖ ^ (ε / 2) := by
      filter_upwards [hC, self_mem_nhdsWithin] with z hfz hz
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz)
      have hdenpos : 0 < ‖z‖ ^ (q - ε) := Real.rpow_pos_of_pos hzpos _
      rw [div_le_iff₀ hdenpos]
      have hexp : q - ε / 2 = (q - ε) + ε / 2 := by ring
      calc
        ‖f z‖ ≤ C * ‖z‖ ^ (q - ε / 2) := hfz
        _ = C * ‖z‖ ^ ((q - ε) + ε / 2) := by rw [hexp]
        _ = C * (‖z‖ ^ (q - ε) * ‖z‖ ^ (ε / 2)) := by rw [Real.rpow_add hzpos]
        _ = C * ‖z‖ ^ (ε / 2) * ‖z‖ ^ (q - ε) := by ring
    exact squeeze_zero' hnonneg hbound hupper
  · intro hL ε hε
    have hεt : Tendsto (fun z : ℂ => ‖f z‖ / ‖z‖ ^ (q - ε)) (𝓝[≠] 0) (𝓝 0) :=
      hL ε hε
    have hev : ∀ᶠ z in 𝓝[≠] 0, ‖f z‖ / ‖z‖ ^ (q - ε) < 1 :=
      hεt.eventually (Iio_mem_nhds zero_lt_one)
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hev, self_mem_nhdsWithin] with z hz1 hz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz)
    have hdenpos : 0 < ‖z‖ ^ (q - ε) := Real.rpow_pos_of_pos hzpos _
    have hle : ‖f z‖ / ‖z‖ ^ (q - ε) ≤ 1 := le_of_lt hz1
    rw [div_le_iff₀ hdenpos] at hle
    simpa using hle

/-- Elementary estimate: dividing by `z ^ n` changes the real exponent by `-n`. -/
lemma norm_zpow_inv_mul_le {n : ℤ} {a C : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (hf : ‖f z‖ ≤ C * ‖z‖ ^ a) :
    ‖(z ^ n)⁻¹ * f z‖ ≤ C * ‖z‖ ^ (a - (n : ℝ)) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_inv : ‖(z ^ n)⁻¹‖ = ‖z‖ ^ (-(n : ℝ)) := by
    rw [norm_inv, Complex.norm_zpow, ← Real.rpow_intCast,
      ← Real.rpow_neg (le_of_lt hzpos)]
  calc
    ‖(z ^ n)⁻¹ * f z‖ = ‖(z ^ n)⁻¹‖ * ‖f z‖ := norm_mul _ _
    _ = ‖z‖ ^ (-(n : ℝ)) * ‖f z‖ := by rw [hnorm_inv]
    _ ≤ ‖z‖ ^ (-(n : ℝ)) * (C * ‖z‖ ^ a) := by
      exact mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg (le_of_lt hzpos) _)
    _ = C * (‖z‖ ^ (-(n : ℝ)) * ‖z‖ ^ a) := by ring
    _ = C * ‖z‖ ^ (-(n : ℝ) + a) := by rw [← Real.rpow_add hzpos]
    _ = C * ‖z‖ ^ (a - (n : ℝ)) := by
      have hexp : -(n : ℝ) + a = a - (n : ℝ) := by ring
      rw [hexp]

/-- Converse direction: an analytic factor gives the growth bound. -/
theorem growthBound_of_hasAnalyticFactor {f : ℂ → ℂ} {q : ℝ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0)
    (heq : ∀ᶠ z in 𝓝[≠] 0, f z = z ^ (⌈q⌉ : ℤ) * g z) :
    GrowthBoundAtZero f q := by
  intro ε hε
  have hgcont : Tendsto (fun z : ℂ => ‖g z‖) (𝓝 0) (𝓝 ‖g 0‖) :=
    (show ContinuousAt (fun z : ℂ => ‖g z‖) 0 from hg.continuousAt.norm)
  have hgbound : ∀ᶠ z in 𝓝 0, ‖g z‖ < ‖g 0‖ + 1 :=
    hgcont.eventually (Iio_mem_nhds (lt_add_one (‖g 0‖)))
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), ‖z‖ ≤ (1 : ℝ) :=
    tendsto_norm_nhdsNE_zero_nhds.eventually (Iic_mem_nhds zero_lt_one)
  refine ⟨‖g 0‖ + 1, by linarith [norm_nonneg (g 0)], ?_⟩
  filter_upwards [heq, Eventually.filter_mono nhdsWithin_le_nhds hgbound, hsmall,
    self_mem_nhdsWithin] with z hzeq hgz hzle hzne
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hzne)
  have hceil : q ≤ ((⌈q⌉ : ℤ) : ℝ) := Int.le_ceil q
  have hexp : q - ε ≤ ((⌈q⌉ : ℤ) : ℝ) := by linarith
  have hpowle : ‖z‖ ^ ((⌈q⌉ : ℤ) : ℝ) ≤ ‖z‖ ^ (q - ε) :=
    Real.rpow_le_rpow_of_exponent_ge hzpos hzle hexp
  have hMnonneg : 0 ≤ ‖g 0‖ + 1 := by linarith [norm_nonneg (g 0)]
  calc
    ‖f z‖ = ‖z ^ (⌈q⌉ : ℤ) * g z‖ := by rw [hzeq]
    _ = ‖z ^ (⌈q⌉ : ℤ)‖ * ‖g z‖ := norm_mul _ _
    _ = ‖z‖ ^ ((⌈q⌉ : ℤ) : ℝ) * ‖g z‖ := by
      rw [Complex.norm_zpow, Real.rpow_intCast]
    _ ≤ ‖z‖ ^ ((⌈q⌉ : ℤ) : ℝ) * (‖g 0‖ + 1) := by
      exact mul_le_mul_of_nonneg_left (le_of_lt hgz)
        (Real.rpow_nonneg (norm_nonneg z) _)
    _ ≤ ‖z‖ ^ (q - ε) * (‖g 0‖ + 1) := by
      exact mul_le_mul_of_nonneg_right hpowle hMnonneg
    _ = (‖g 0‖ + 1) * ‖z‖ ^ (q - ε) := by ring

/-- Forward direction: the growth bound produces an analytic factor, using
Riemann's removable singularity theorem in the little-o form. -/
theorem hasAnalyticFactor_of_growthBound {f : ℂ → ℂ} {q : ℝ}
    (hf : HolomorphicOnPuncturedAtZero f) (hA : GrowthBoundAtZero f q) :
    HasAnalyticFactorAtZero f q := by
  -- Localize holomorphy to a ball around `0`.
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → DifferentiableAt ℂ f z :=
    eventually_nhdsWithin_iff.mp hf
  rw [Metric.eventually_nhds_iff] at hf'
  obtain ⟨r, hr, hrball⟩ := hf'
  let n : ℤ := ⌈q⌉
  let ε₀ : ℝ := (q - (n : ℝ) + 1) / 2
  have hceil : (n : ℝ) - 1 < q ∧ q ≤ (n : ℝ) := by
    dsimp [n]
    exact Int.ceil_eq_iff.mp rfl
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    linarith [hceil.1]
  obtain ⟨C, hC0, hbound⟩ := hA ε₀ hε₀
  let F : ℂ → ℂ := fun z => if z = 0 then 0 else (z ^ n)⁻¹ * f z
  have hF0 : F 0 = 0 := by simp [F]
  have hFdiff : DifferentiableOn ℂ F (ball 0 r \ {0}) := by
    intro z hz
    have hzball : z ∈ ball 0 r := hz.1
    have hzne : z ≠ 0 := hz.2
    have hzr : dist z 0 < r := by simpa [mem_ball] using hzball
    have hfd : DifferentiableAt ℂ f z := hrball hzr hzne
    have hzd : DifferentiableAt ℂ (fun w : ℂ => w ^ n) z :=
      differentiableAt_zpow.mpr (Or.inl hzne)
    have hinv : DifferentiableAt ℂ (fun w : ℂ => (w ^ n)⁻¹) z :=
      hzd.inv (zpow_ne_zero n hzne)
    have hprod : DifferentiableAt ℂ (fun w : ℂ => (w ^ n)⁻¹ * f w) z :=
      hinv.mul hfd
    have heqf : F =ᶠ[𝓝 z] fun w : ℂ => (w ^ n)⁻¹ * f w := by
      have hopen : {0}ᶜ ∈ 𝓝 z := (isOpen_compl_singleton).mem_nhds hzne
      filter_upwards [hopen] with w hw
      have hwne : w ≠ 0 := by simpa using hw
      simp [F, hwne]
    exact (hprod.congr_of_eventuallyEq heqf).differentiableWithinAt
  -- Show `F z = o(z⁻¹)` at `0`.
  have hratio_tendsto : Tendsto (fun z : ℂ => F z / z⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero'
    · exact Eventually.of_forall fun z => norm_nonneg _
    · filter_upwards [hbound, self_mem_nhdsWithin] with z hfz hz
      have hzne : z ≠ 0 := by simpa using hz
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      have hFz : F z = (z ^ n)⁻¹ * f z := by simp [F, hzne]
      have hFbound : ‖F z‖ ≤ C * ‖z‖ ^ (q - ε₀ - (n : ℝ)) := by
        rw [hFz]
        exact norm_zpow_inv_mul_le hzne hfz
      calc
        ‖F z / z⁻¹‖ = ‖F z‖ * ‖z‖ := by
          rw [norm_div, norm_inv, div_eq_mul_inv, inv_inv]
        _ ≤ (C * ‖z‖ ^ (q - ε₀ - (n : ℝ))) * ‖z‖ := by
          exact mul_le_mul_of_nonneg_right hFbound (norm_nonneg z)
        _ = C * ‖z‖ ^ (q - ε₀ - (n : ℝ) + 1) := by
          rw [mul_assoc, ← Real.rpow_add_one (ne_of_gt hzpos)]
        _ = C * ‖z‖ ^ ε₀ := by
          have hexp : q - ε₀ - (n : ℝ) + 1 = ε₀ := by
            dsimp [ε₀]
            ring
          rw [hexp]
    · have hlim : Tendsto (fun z : ℂ => C * ‖z‖ ^ ε₀) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (tendsto_norm_rpow_nhdsNE_zero hε₀).const_mul C
      exact hlim
  have hlittle : F =o[𝓝[≠] 0] fun z : ℂ => (z - 0)⁻¹ := by
    apply Asymptotics.isLittleO_of_tendsto'
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro hzero
      have hzne : z ≠ 0 := by simpa using hz
      exfalso
      exact hzne (inv_eq_zero.mp (by simpa using hzero))
    · simpa using hratio_tendsto
  have ho : (fun z : ℂ => F z - F 0) =o[𝓝[≠] 0] fun z : ℂ => (z - 0)⁻¹ := by
    have hcongr : (fun z : ℂ => F z - F 0) = fun z : ℂ => F z := by
      funext z
      simp [hF0]
    rw [hcongr]
    simpa using hlittle
  have hupd : DifferentiableOn ℂ
      (Function.update F 0 ((𝓝[≠] 0).limUnder F)) (ball 0 r) :=
    Complex.differentiableOn_update_limUnder_of_isLittleO
      (s := ball 0 r) (c := 0) (ball_mem_nhds 0 hr) hFdiff ho
  refine ⟨Function.update F 0 ((𝓝[≠] 0).limUnder F), ?_, ?_⟩
  · -- `AnalyticAt` at `0` from differentiability on the ball.
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
    exact hupd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  · -- Equality on the punctured neighbourhood.
    have hmem : ball 0 r ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr)
    filter_upwards [hmem, self_mem_nhdsWithin] with z hzball hzne
    have hzne' : z ≠ 0 := by simpa using hzne
    rw [Function.update_of_ne hzne']
    have hFz : F z = (z ^ n)⁻¹ * f z := by simp [F, hzne']
    rw [hFz]
    have hzn : z ^ n ≠ 0 := zpow_ne_zero n hzne'
    calc
      f z = (z ^ n * (z ^ n)⁻¹) * f z := by rw [mul_inv_cancel₀ hzn, one_mul]
      _ = z ^ n * ((z ^ n)⁻¹ * f z) := by ring
      _ = z ^ n * ((z ^ n)⁻¹ * f z) := rfl

/-- Main theorem in the analytic-factor formulation. -/
theorem growthBound_iff_hasAnalyticFactor {f : ℂ → ℂ} {q : ℝ}
    (hf : HolomorphicOnPuncturedAtZero f) :
    GrowthBoundAtZero f q ↔ HasAnalyticFactorAtZero f q := by
  constructor
  · exact hasAnalyticFactor_of_growthBound hf
  · rintro ⟨g, hg, heq⟩
    exact growthBound_of_hasAnalyticFactor hg heq

/-- The explicit-ball and analytic-at-zero formulations of the factor condition
are equivalent. -/
theorem hasHolomorphicFactor_iff_hasAnalyticFactor (f : ℂ → ℂ) (q : ℝ) :
    HasHolomorphicFactorAtZero f q ↔ HasAnalyticFactorAtZero f q := by
  constructor
  · rintro ⟨ρ, hρ, g, hg, heq⟩
    refine ⟨g, ?_, ?_⟩
    · rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)] with z hz
      exact hg.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    · have hmem : ball 0 ρ ∈ 𝓝[≠] (0 : ℂ) :=
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hρ)
      filter_upwards [hmem, self_mem_nhdsWithin] with z hzball hzne
      have hzne' : z ≠ 0 := by simpa using hzne
      exact heq z ⟨hzball, hzne'⟩
  · rintro ⟨g, hg, heq⟩
    have hgdiff : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ g z :=
      Complex.analyticAt_iff_eventually_differentiableAt.mp hg
    rw [Metric.eventually_nhds_iff] at hgdiff
    obtain ⟨ρ₁, hρ₁, hρ₁ball⟩ := hgdiff
    rw [eventually_nhdsWithin_iff] at heq
    rw [Metric.eventually_nhds_iff] at heq
    obtain ⟨ρ₂, hρ₂, hρ₂ball⟩ := heq
    let ρ : ℝ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    refine ⟨ρ, hρ, g, ?_, ?_⟩
    · intro z hz
      have hzball : z ∈ ball 0 ρ := hz
      have hzr : dist z 0 < ρ := by simpa [mem_ball] using hzball
      have hzr₁ : dist z 0 < ρ₁ := lt_of_lt_of_le hzr (min_le_left _ _)
      exact (hρ₁ball hzr₁).differentiableWithinAt
    · intro z hz
      have hzne : z ≠ 0 := hz.2
      have hzr : dist z 0 < ρ := by simpa [mem_ball] using hz.1
      have hzr₂ : dist z 0 < ρ₂ := lt_of_lt_of_le hzr (min_le_right _ _)
      exact hρ₂ball hzr₂ hzne

/-- Main theorem in the explicit-ball holomorphic-factor formulation. -/
theorem growthBound_iff_hasHolomorphicFactor {f : ℂ → ℂ} {q : ℝ}
    (hf : HolomorphicOnPuncturedAtZero f) :
    GrowthBoundAtZero f q ↔ HasHolomorphicFactorAtZero f q :=
  (growthBound_iff_hasAnalyticFactor hf).trans
    (hasHolomorphicFactor_iff_hasAnalyticFactor f q).symm

end


/-! Basic examples and independence of the value at zero. -/

open Filter Topology Metric Set Function
open scoped Topology

/-- Integral powers are holomorphic on every punctured neighbourhood of zero,
including negative powers. -/
theorem holomorphicOnPuncturedAtZero_zpow (n : ℤ) :
    HolomorphicOnPuncturedAtZero (fun z : ℂ => z ^ n) := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact differentiableAt_zpow.mpr (Or.inl (by simpa using hz))

/-- Direct monomial growth estimate, independent of the main equivalence.
If `q ≤ n`, then `z ^ n` satisfies every requested big-O bound with `C = 1`. -/
theorem growthBoundAtZero_zpow_of_le {n : ℤ} {q : ℝ} (hq : q ≤ (n : ℝ)) :
    GrowthBoundAtZero (fun z : ℂ => z ^ n) q := by
  intro ε hε
  refine ⟨1, zero_le_one, ?_⟩
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ ≤ 1 :=
    tendsto_norm_nhdsNE_zero_nhds.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hsmall, self_mem_nhdsWithin] with z hz1 hz0
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz0)
  rw [Complex.norm_zpow, ← Real.rpow_intCast, one_mul]
  apply Real.rpow_le_rpow_of_exponent_ge hzpos hz1
  linarith

/-- Direct factorization of an integral monomial at its own order. -/
theorem hasHolomorphicFactorAtZero_zpow_intCast (n : ℤ) :
    HasHolomorphicFactorAtZero (fun z : ℂ => z ^ n) (n : ℝ) := by
  refine ⟨1, zero_lt_one, fun _ => 1, differentiableOn_const _, ?_⟩
  intro z hz
  simp

/-- Changing only the value at zero preserves every punctured growth bound. -/
theorem growthBoundAtZero_update_zero {f : ℂ → ℂ} {q : ℝ} {c : ℂ}
    (h : GrowthBoundAtZero f q) : GrowthBoundAtZero (Function.update f 0 c) q := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, self_mem_nhdsWithin] with z hz hz0
  have hzne : z ≠ 0 := by simpa using hz0
  simpa only [Function.update_of_ne hzne] using hz

/-- Changing only the value at zero preserves the explicit-ball factorization. -/
theorem hasHolomorphicFactorAtZero_update_zero {f : ℂ → ℂ} {q : ℝ} {c : ℂ}
    (h : HasHolomorphicFactorAtZero f q) :
    HasHolomorphicFactorAtZero (Function.update f 0 c) q := by
  rcases h with ⟨ρ, hρ, g, hg, heq⟩
  refine ⟨ρ, hρ, g, hg, ?_⟩
  intro z hz
  have hzne : z ≠ 0 := by simpa using hz.2
  rw [Function.update_of_ne hzne]
  exact heq z hz

end Mochizuki
