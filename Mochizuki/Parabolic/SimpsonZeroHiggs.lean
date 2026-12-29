module

public import Mochizuki.Parabolic.GrowthLattice
public import Mochizuki.Parabolic.ChernChart
public import Mochizuki.Parabolic.SurfaceBG
public import Mochizuki.Parabolic.ZeroHiggsResidue
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The zero-Higgs Simpson output interface

This module isolates the output of M06 Proposition 2.5 in the zero-Higgs
case. It does not assert that the nonlinear analytic existence problem has a
solution. Instead, `ZeroHiggsSimpsonOutput` packages that output as explicit
data and laws, and all consequences are proved from such a package.

The metric comparison is pointwise for positive Hermitian matrices. The two
integral identities are stated for integrable real densities. On a complex
surface these are the scalar densities obtained after wedging with the
zero-th power of the Kähler form. Integrability is part of the interface, so
the integral identities cannot hold merely because a nonintegrable Bochner
integral is defined to be zero.

The main proved consequences are transport of every punctured-disc growth
exponent between mutually bounded metrics, vanishing from a zero `L²` bound,
the scalar form of a trace-free contracted curvature, and rigidity of a
positive conformal factor with fixed determinant.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology Metric Set MeasureTheory
open scoped Topology ComplexOrder

noncomputable section

/-- A matrix-valued Hermitian metric on an abstract base. -/
abbrev HermitianMetric (X : Type*) (r : ℕ) :=
  X → Matrix (Fin r) (Fin r) ℂ

/-- Squared norm of a vector in a Hermitian matrix model. -/
def hermitianNormSq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (v : Fin r → ℂ) : ℝ :=
  (dotProduct (star v) (A.mulVec v)).re

/-- Norm in a Hermitian matrix model. -/
noncomputable def hermitianNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (v : Fin r → ℂ) : ℝ :=
  Real.sqrt (hermitianNormSq A v)

lemma hermitianNormSq_nonneg {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.PosDef) (v : Fin r → ℂ) : 0 ≤ hermitianNormSq A v := by
  unfold hermitianNormSq
  exact (RCLike.nonneg_iff.mp (hA.posSemidef.dotProduct_mulVec_nonneg v)).1

lemma hermitianNormSq_pos {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.PosDef) {v : Fin r → ℂ} (hv : v ≠ 0) : 0 < hermitianNormSq A v := by
  unfold hermitianNormSq
  exact (RCLike.pos_iff.mp (hA.dotProduct_mulVec_pos hv)).1

lemma hermitianNorm_nonneg {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (v : Fin r → ℂ) : 0 ≤ hermitianNorm A v :=
  Real.sqrt_nonneg _

lemma hermitianNorm_pos {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.PosDef) {v : Fin r → ℂ} (hv : v ≠ 0) : 0 < hermitianNorm A v :=
  Real.sqrt_pos.2 (hermitianNormSq_pos hA hv)

@[simp] lemma hermitianNormSq_zero_vector {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℂ) : hermitianNormSq A 0 = 0 := by
  simp [hermitianNormSq]

@[simp] lemma hermitianNorm_zero_vector {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℂ) : hermitianNorm A 0 = 0 := by
  simp [hermitianNorm]

/-- Explicit two-sided constants for two real-valued norm functions. -/
structure MutualNormBound {X : Type*} (n₀ n : X → ℝ) where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  lower_le : ∀ x, lower * n₀ x ≤ n x
  le_upper : ∀ x, n x ≤ upper * n₀ x

/-- Every norm function is mutually bounded with itself. -/
protected def MutualNormBound.refl {X : Type*} (n : X → ℝ) : MutualNormBound n n where
  lower := 1
  upper := 1
  lower_pos := zero_lt_one
  upper_pos := zero_lt_one
  lower_le := by intro x; simp
  le_upper := by intro x; simp

/-- Multiply both sides of a norm comparison by a nonnegative function. -/
protected def MutualNormBound.mul_left {X : Type*} {n₀ n : X → ℝ}
    (B : MutualNormBound n₀ n) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    MutualNormBound (fun x => g x * n₀ x) (fun x => g x * n x) where
  lower := B.lower
  upper := B.upper
  lower_pos := B.lower_pos
  upper_pos := B.upper_pos
  lower_le := by
    intro x
    calc
      B.lower * (g x * n₀ x) = g x * (B.lower * n₀ x) := by ring
      _ ≤ g x * n x := mul_le_mul_of_nonneg_left (B.lower_le x) (hg x)
  le_upper := by
    intro x
    calc
      g x * n x ≤ g x * (B.upper * n₀ x) :=
        mul_le_mul_of_nonneg_left (B.le_upper x) (hg x)
      _ = B.upper * (g x * n₀ x) := by ring

/-- Explicit two-sided constants for matrix-valued Hermitian metrics. -/
structure MutualMetricBound {X : Type*} {r : ℕ}
    (h₀ h : HermitianMetric X r) where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  lower_le : ∀ x v, lower * hermitianNormSq (h₀ x) v ≤ hermitianNormSq (h x) v
  le_upper : ∀ x v, hermitianNormSq (h x) v ≤ upper * hermitianNormSq (h₀ x) v

/-- Every metric is mutually bounded with itself, with constants one. -/
protected def MutualMetricBound.refl {X : Type*} {r : ℕ}
    (h : HermitianMetric X r) : MutualMetricBound h h where
  lower := 1
  upper := 1
  lower_pos := zero_lt_one
  upper_pos := zero_lt_one
  lower_le := by intro x v; simp
  le_upper := by intro x v; simp

/-- Reverse the two sides of a norm comparison. -/
protected def MutualNormBound.symm {X : Type*} {n₀ n : X → ℝ}
    (B : MutualNormBound n₀ n) : MutualNormBound n n₀ where
  lower := B.upper⁻¹
  upper := B.lower⁻¹
  lower_pos := inv_pos.mpr B.upper_pos
  upper_pos := inv_pos.mpr B.lower_pos
  lower_le := by
    intro x
    calc
      B.upper⁻¹ * n x ≤ B.upper⁻¹ * (B.upper * n₀ x) :=
        mul_le_mul_of_nonneg_left (B.le_upper x) (inv_nonneg.mpr B.upper_pos.le)
      _ = n₀ x := by
        rw [← mul_assoc, inv_mul_cancel₀ B.upper_pos.ne', one_mul]
  le_upper := by
    intro x
    calc
      n₀ x = B.lower⁻¹ * (B.lower * n₀ x) := by
        rw [← mul_assoc, inv_mul_cancel₀ B.lower_pos.ne', one_mul]
      _ ≤ B.lower⁻¹ * n x :=
        mul_le_mul_of_nonneg_left (B.lower_le x) (inv_nonneg.mpr B.lower_pos.le)

/-- Compose two-sided norm comparisons. -/
protected def MutualNormBound.trans {X : Type*} {n₀ n₁ n₂ : X → ℝ}
    (B₁ : MutualNormBound n₀ n₁) (B₂ : MutualNormBound n₁ n₂) :
    MutualNormBound n₀ n₂ where
  lower := B₂.lower * B₁.lower
  upper := B₂.upper * B₁.upper
  lower_pos := mul_pos B₂.lower_pos B₁.lower_pos
  upper_pos := mul_pos B₂.upper_pos B₁.upper_pos
  lower_le := by
    intro x
    calc
      (B₂.lower * B₁.lower) * n₀ x = B₂.lower * (B₁.lower * n₀ x) := by ring
      _ ≤ B₂.lower * n₁ x :=
        mul_le_mul_of_nonneg_left (B₁.lower_le x) B₂.lower_pos.le
      _ ≤ n₂ x := B₂.lower_le x
  le_upper := by
    intro x
    calc
      n₂ x ≤ B₂.upper * n₁ x := B₂.le_upper x
      _ ≤ B₂.upper * (B₁.upper * n₀ x) :=
        mul_le_mul_of_nonneg_left (B₁.le_upper x) B₂.upper_pos.le
      _ = (B₂.upper * B₁.upper) * n₀ x := by ring

/-- Mutual boundedness of squared Hermitian norms implies mutual boundedness
of the norms of any vector field, with square-root constants. -/
def MutualMetricBound.toNormBound {X : Type*} {r : ℕ}
    {h₀ h : HermitianMetric X r} (B : MutualMetricBound h₀ h)
    (v : X → Fin r → ℂ) :
    MutualNormBound (fun x => hermitianNorm (h₀ x) (v x))
      (fun x => hermitianNorm (h x) (v x)) where
  lower := Real.sqrt B.lower
  upper := Real.sqrt B.upper
  lower_pos := Real.sqrt_pos.2 B.lower_pos
  upper_pos := Real.sqrt_pos.2 B.upper_pos
  lower_le := by
    intro x
    unfold hermitianNorm
    rw [← Real.sqrt_mul B.lower_pos.le]
    exact Real.sqrt_le_sqrt (B.lower_le x (v x))
  le_upper := by
    intro x
    unfold hermitianNorm
    rw [← Real.sqrt_mul B.upper_pos.le]
    exact Real.sqrt_le_sqrt (B.le_upper x (v x))

/-- Big-O growth of a real-valued norm at a punctured complex origin. -/
def NormGrowthAtZero (n : ℂ → ℝ) (q : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    n z ≤ C * ‖z‖ ^ (q - ε)

/-- The upper comparison transfers a growth estimate from `n₀` to `n`. -/
theorem MutualNormBound.growth {n₀ n : ℂ → ℝ}
    (B : MutualNormBound n₀ n) {q : ℝ}
    (hg : NormGrowthAtZero n₀ q) : NormGrowthAtZero n q := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hg ε hε
  refine ⟨B.upper * C, mul_nonneg B.upper_pos.le hC, ?_⟩
  filter_upwards [hbound] with z hz
  calc
    n z ≤ B.upper * n₀ z := B.le_upper z
    _ ≤ B.upper * (C * ‖z‖ ^ (q - ε)) :=
      mul_le_mul_of_nonneg_left hz B.upper_pos.le
    _ = (B.upper * C) * ‖z‖ ^ (q - ε) := by ring

/-- Mutually bounded norms have exactly the same admissible growth exponent. -/
theorem MutualNormBound.growth_iff {n₀ n : ℂ → ℝ}
    (B : MutualNormBound n₀ n) (q : ℝ) :
    NormGrowthAtZero n₀ q ↔ NormGrowthAtZero n q :=
  ⟨B.growth, B.symm.growth⟩

/-- Growth in a vector-valued Hermitian metric. The eigenframe weight is
already encoded in `h`; `b` is the lattice test weight. -/
def MetricWeightedGrowth {r : ℕ} (h : HermitianMetric ℂ r)
    (s : ℂ → Fin r → ℂ) (b : ℝ) : Prop :=
  NormGrowthAtZero (fun z => hermitianNorm (h z) (s z)) (-b)

/-- Mutual boundedness identifies all metric growth lattices. -/
theorem metricWeightedGrowth_iff_of_mutualMetricBound {r : ℕ}
    {h₀ h : HermitianMetric ℂ r} (B : MutualMetricBound h₀ h)
    (s : ℂ → Fin r → ℂ) (b : ℝ) :
    MetricWeightedGrowth h₀ s b ↔ MetricWeightedGrowth h s b :=
  (B.toNormBound s).growth_iff (-b)

/-- The real-valued norm growth predicate is definitionally the existing
complex-coefficient growth predicate. -/
theorem normGrowthAtZero_norm_iff_growthBoundAtZero (f : ℂ → ℂ) (q : ℝ) :
    NormGrowthAtZero (fun z => ‖f z‖) q ↔ GrowthBoundAtZero f q :=
  Iff.rfl

/-- The norm, rather than the squared norm, of the singular rank-one metric. -/
lemma sqrt_rankOneMetric (a : ℝ) (z : ℂ) :
    Real.sqrt (rankOneMetric a z) = ‖z‖ ^ (-a) := by
  unfold rankOneMetric
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Complex.normSq_nonneg z)]
  rw [show -a * (1 / 2 : ℝ) = -a / 2 by ring,
    Real.rpow_div_two_eq_sqrt (-a) (Complex.normSq_nonneg z)]
  rw [← Complex.norm_def]

/-- Growth of a complex coefficient in a scalar norm factor `w`. -/
def ScalarMetricWeightedGrowth (w : ℂ → ℝ) (f : ℂ → ℂ) (b : ℝ) : Prop :=
  NormGrowthAtZero (fun z => ‖f z‖ * w z) (-b)

/-- The square root of `rankOneMetric α` gives exactly the existing
`WeightedSectionGrowth` predicate from `GrowthLattice`. -/
theorem scalarMetricWeightedGrowth_sqrt_rankOneMetric (f : ℂ → ℂ) (α b : ℝ) :
    ScalarMetricWeightedGrowth (fun z => Real.sqrt (rankOneMetric α z)) f b ↔
      WeightedSectionGrowth f α b := by
  unfold ScalarMetricWeightedGrowth NormGrowthAtZero WeightedSectionGrowth
  simp_rw [sqrt_rankOneMetric]

/-- Mutual boundedness of scalar norm factors identifies weighted growth. -/
theorem scalarMetricWeightedGrowth_iff_of_mutualNormBound
    {w₀ w : ℂ → ℝ} (B : MutualNormBound w₀ w) (f : ℂ → ℂ) (b : ℝ) :
    ScalarMetricWeightedGrowth w₀ f b ↔ ScalarMetricWeightedGrowth w f b :=
  (B.mul_left (fun z => ‖f z‖) (fun z => norm_nonneg (f z))).growth_iff (-b)

/-- Direct boundary-lattice formulation: replacing the singular rank-one norm
by a mutually bounded norm preserves `WeightedSectionGrowth`. -/
theorem weightedSectionGrowth_iff_of_mutualNormBound_rankOneMetric
    {α : ℝ} {w : ℂ → ℝ}
    (B : MutualNormBound (fun z => Real.sqrt (rankOneMetric α z)) w)
    (f : ℂ → ℂ) (b : ℝ) :
    WeightedSectionGrowth f α b ↔ ScalarMetricWeightedGrowth w f b :=
  (scalarMetricWeightedGrowth_sqrt_rankOneMetric f α b).symm.trans
    (scalarMetricWeightedGrowth_iff_of_mutualNormBound B f b)

/-- A nonnegative density with an honest integrable global `L²` bound. -/
structure L2Estimate {X : Type*} [MeasureSpace X] (U : Set X)
    (density : X → ℝ) where
  bound : ℝ
  nonneg : ∀ x, 0 ≤ density x
  integrable : IntegrableOn density U volume
  integral_le : ∫ x in U, density x ∂volume ≤ bound

namespace L2Estimate

variable {X : Type*} [MeasureSpace X] {U : Set X} {density : X → ℝ}

theorem setIntegral_nonneg (L : L2Estimate U density) :
    0 ≤ ∫ x in U, density x ∂volume :=
  integral_nonneg (fun x => L.nonneg x)

theorem bound_nonneg (L : L2Estimate U density) : 0 ≤ L.bound :=
  L.setIntegral_nonneg.trans L.integral_le

theorem integral_eq_zero_of_bound_eq_zero (L : L2Estimate U density)
    (hbound : L.bound = 0) : ∫ x in U, density x ∂volume = 0 := by
  apply le_antisymm
  · simpa [hbound] using L.integral_le
  · exact L.setIntegral_nonneg

theorem ae_eq_zero_of_bound_eq_zero (L : L2Estimate U density)
    (hbound : L.bound = 0) : density =ᵐ[volume.restrict U] 0 := by
  apply (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun x => L.nonneg x)) L.integrable).mp
  exact L.integral_eq_zero_of_bound_eq_zero hbound

end L2Estimate

/-- On an open set with an open-positive measure, a zero `L²` bound makes a
continuous nonnegative density vanish at every point. -/
theorem L2Estimate.eq_zero_on_of_bound_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsOpenPosMeasure (volume : Measure E)]
    {U : Set E} (hU : IsOpen U) {density : E → ℝ}
    (L : L2Estimate U density) (hcont : ContinuousOn density U)
    (hbound : L.bound = 0) : ∀ x ∈ U, density x = 0 :=
  continuousOn_eq_zero_of_setIntegral_eq_zero hU hcont
    (fun x _ => L.nonneg x) L.integrable
    (L.integral_eq_zero_of_bound_eq_zero hbound)


/-- The integrable surface forms of Simpson's identities (2) and (3).
The first pair of densities represents `tr(F(h)^2)` and its initial analogue;
the second pair represents the squares of the trace-free curvature parts. -/
structure SimpsonIntegralIdentities {X : Type*} [MeasureSpace X] (U : Set X)
    (fullSquare initialFullSquare traceFreeSquare initialTraceFreeSquare : X → ℝ) where
  fullSquare_integrable : IntegrableOn fullSquare U volume
  initialFullSquare_integrable : IntegrableOn initialFullSquare U volume
  traceFreeSquare_integrable : IntegrableOn traceFreeSquare U volume
  initialTraceFreeSquare_integrable : IntegrableOn initialTraceFreeSquare U volume
  fullSquare_eq : ∫ x in U, fullSquare x ∂volume =
    ∫ x in U, initialFullSquare x ∂volume
  traceFreeSquare_eq : ∫ x in U, traceFreeSquare x ∂volume =
    ∫ x in U, initialTraceFreeSquare x ∂volume

namespace SimpsonIntegralIdentities

variable {X : Type*} [MeasureSpace X] {U : Set X}
  {fullSquare initialFullSquare traceFreeSquare initialTraceFreeSquare : X → ℝ}

/-- Chern–Weil normalizations can be transported through identity (2). -/
theorem fullSquare_normalized_eq
    (H : SimpsonIntegralIdentities U fullSquare initialFullSquare
      traceFreeSquare initialTraceFreeSquare) (c : ℝ) :
    ∫ x in U, c * fullSquare x ∂volume =
      ∫ x in U, c * initialFullSquare x ∂volume := by
  rw [integral_const_mul, integral_const_mul, H.fullSquare_eq]

/-- Chern–Weil normalizations can be transported through identity (3). -/
theorem traceFreeSquare_normalized_eq
    (H : SimpsonIntegralIdentities U fullSquare initialFullSquare
      traceFreeSquare initialTraceFreeSquare) (c : ℝ) :
    ∫ x in U, c * traceFreeSquare x ∂volume =
      ∫ x in U, c * initialTraceFreeSquare x ∂volume := by
  rw [integral_const_mul, integral_const_mul, H.traceFreeSquare_eq]

end SimpsonIntegralIdentities

/-- Trace-free part of an endomorphism in rank `r`. -/
def traceFreePart {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  A - ((r : ℂ)⁻¹ * A.trace) • 1

lemma traceFreePart_eq_zero_iff {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} :
    traceFreePart A = 0 ↔ A = ((r : ℂ)⁻¹ * A.trace) • 1 := by
  exact sub_eq_zero

lemma trace_traceFreePart {r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin r) (Fin r) ℂ) : (traceFreePart A).trace = 0 := by
  classical
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [traceFreePart, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

lemma eq_zero_of_traceFreePart_eq_zero_of_trace_eq_zero {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℂ}
    (hfree : traceFreePart A = 0) (htrace : A.trace = 0) : A = 0 := by
  have h := traceFreePart_eq_zero_iff.mp hfree
  simpa [htrace] using h

/-- A positive conformal rescaling with the same nonzero determinant at a
point is necessarily trivial in positive rank. -/
theorem conformalFactor_eq_one_of_det_ne_zero {r : ℕ} (hr : 0 < r)
    {c : ℝ} (hc : 0 < c) {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.det ≠ 0) (hdet : ((c : ℂ) • A).det = A.det) : c = 1 := by
  rw [Matrix.det_smul] at hdet
  simp only [Fintype.card_fin] at hdet
  have hpowC : (c : ℂ) ^ r = 1 := by
    apply mul_right_cancel₀ hA
    calc
      (c : ℂ) ^ r * A.det = A.det := hdet
      _ = 1 * A.det := by simp
  have hpowR : c ^ r = 1 := by exact_mod_cast hpowC
  exact (pow_eq_one_iff_of_nonneg hc.le hr.ne').mp hpowR

/-- Positive-definiteness supplies the nonzero determinant needed for
conformal rigidity. -/
theorem conformalFactor_eq_one_of_posDef {r : ℕ} (hr : 0 < r)
    {c : ℝ} (hc : 0 < c) {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.PosDef) (hdet : ((c : ℂ) • A).det = A.det) : c = 1 :=
  conformalFactor_eq_one_of_det_ne_zero hr hc
    (hA.posSemidef.posDef_iff_det_ne_zero.mp hA) hdet

/-- The complete output package used downstream from M06 Proposition 2.5.
The field `contraction` is `Λω F(h)` in a unitary frame, while
`derivativeDensity` is `|D''(s)|²`. -/
structure ZeroHiggsSimpsonOutput {X : Type*} [MeasureSpace X] (U : Set X)
    {r : ℕ} (initialMetric harmonicMetric : HermitianMetric X r)
    (contraction : X → Matrix (Fin r) (Fin r) ℂ)
    (derivativeDensity fullSquare initialFullSquare
      traceFreeSquare initialTraceFreeSquare : X → ℝ) where
  initial_posDef : ∀ x, (initialMetric x).PosDef
  harmonic_posDef : ∀ x, (harmonicMetric x).PosDef
  mutualBound : MutualMetricBound initialMetric harmonicMetric
  fixedDeterminant : ∀ x, (harmonicMetric x).det = (initialMetric x).det
  derivativeL2 : L2Estimate U derivativeDensity
  traceFreeContraction : ∀ x, traceFreePart (contraction x) = 0
  integralIdentities : SimpsonIntegralIdentities U fullSquare initialFullSquare
    traceFreeSquare initialTraceFreeSquare

/-- Named analytic-existence hypothesis: all hard PDE content is contained in
producing a term of this proposition. -/
def ZeroHiggsSimpsonExistence {X : Type*} [MeasureSpace X] (U : Set X)
    {r : ℕ} (initialMetric : HermitianMetric X r) : Prop :=
  ∃ (harmonicMetric : HermitianMetric X r)
    (contraction : X → Matrix (Fin r) (Fin r) ℂ)
    (derivativeDensity fullSquare initialFullSquare
      traceFreeSquare initialTraceFreeSquare : X → ℝ),
    Nonempty (ZeroHiggsSimpsonOutput U initialMetric harmonicMetric contraction
      derivativeDensity fullSquare initialFullSquare
      traceFreeSquare initialTraceFreeSquare)

namespace ZeroHiggsSimpsonOutput

variable {X : Type*} [MeasureSpace X] {U : Set X} {r : ℕ}
  {initialMetric harmonicMetric : HermitianMetric X r}
  {contraction : X → Matrix (Fin r) (Fin r) ℂ}
  {derivativeDensity fullSquare initialFullSquare
    traceFreeSquare initialTraceFreeSquare : X → ℝ}

/-- Vanishing of the trace-free contraction gives the scalar-Einstein form. -/
theorem contraction_eq_normalizedTrace_smul_one
    (O : ZeroHiggsSimpsonOutput U initialMetric harmonicMetric contraction
      derivativeDensity fullSquare initialFullSquare
      traceFreeSquare initialTraceFreeSquare) (x : X) :
    contraction x = ((r : ℂ)⁻¹ * (contraction x).trace) • 1 :=
  traceFreePart_eq_zero_iff.mp (O.traceFreeContraction x)

/-- With zero contracted trace, the harmonic contraction itself vanishes. -/
theorem contraction_eq_zero_of_trace_eq_zero
    (O : ZeroHiggsSimpsonOutput U initialMetric harmonicMetric contraction
      derivativeDensity fullSquare initialFullSquare
      traceFreeSquare initialTraceFreeSquare) {x : X}
    (htrace : (contraction x).trace = 0) : contraction x = 0 :=
  eq_zero_of_traceFreePart_eq_zero_of_trace_eq_zero
    (O.traceFreeContraction x) htrace

end ZeroHiggsSimpsonOutput

/-- Growth transport from a Simpson package on the complex local chart. -/
theorem ZeroHiggsSimpsonOutput.metricWeightedGrowth_iff
    {U : Set ℂ} {r : ℕ}
    {initialMetric harmonicMetric : HermitianMetric ℂ r}
    {contraction : ℂ → Matrix (Fin r) (Fin r) ℂ}
    {derivativeDensity fullSquare initialFullSquare
      traceFreeSquare initialTraceFreeSquare : ℂ → ℝ}
    (O : ZeroHiggsSimpsonOutput U initialMetric harmonicMetric contraction
      derivativeDensity fullSquare initialFullSquare
      traceFreeSquare initialTraceFreeSquare)
    (s : ℂ → Fin r → ℂ) (b : ℝ) :
    MetricWeightedGrowth initialMetric s b ↔ MetricWeightedGrowth harmonicMetric s b :=
  metricWeightedGrowth_iff_of_mutualMetricBound O.mutualBound s b

/-- Conditional growth-lattice reduction from the explicitly named Simpson
analytic-existence hypothesis. -/
theorem metricWeightedGrowth_iff_of_simpsonExistence
    {U : Set ℂ} {r : ℕ} {initialMetric : HermitianMetric ℂ r}
    (H : ZeroHiggsSimpsonExistence U initialMetric) :
    ∃ harmonicMetric : HermitianMetric ℂ r,
      ∀ (s : ℂ → Fin r → ℂ) (b : ℝ),
        MetricWeightedGrowth initialMetric s b ↔ MetricWeightedGrowth harmonicMetric s b := by
  obtain ⟨harmonicMetric, contraction, derivativeDensity, fullSquare,
    initialFullSquare, traceFreeSquare, initialTraceFreeSquare, ⟨O⟩⟩ := H
  exact ⟨harmonicMetric, fun s b =>
    ZeroHiggsSimpsonOutput.metricWeightedGrowth_iff O s b⟩

/-- The flat rank-`r` example satisfies the complete interface over any
measured base. Its metric is the nondegenerate identity matrix. -/
def flatZeroHiggsSimpsonOutput {X : Type*} [MeasureSpace X] (U : Set X)
    (r : ℕ) :
    ZeroHiggsSimpsonOutput U
      (fun _ => (1 : Matrix (Fin r) (Fin r) ℂ))
      (fun _ => (1 : Matrix (Fin r) (Fin r) ℂ))
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) where
  initial_posDef := fun _ => Matrix.PosDef.one
  harmonic_posDef := fun _ => Matrix.PosDef.one
  mutualBound := MutualMetricBound.refl _
  fixedDeterminant := by intro x; rfl
  derivativeL2 :=
    { bound := 0
      nonneg := by intro x; rfl
      integrable := by simp
      integral_le := by simp }
  traceFreeContraction := by intro x; simp [traceFreePart]
  integralIdentities :=
    { fullSquare_integrable := by simp
      initialFullSquare_integrable := by simp
      traceFreeSquare_integrable := by simp
      initialTraceFreeSquare_integrable := by simp
      fullSquare_eq := by simp
      traceFreeSquare_eq := by simp }

/-- The named existence proposition is inhabited by the flat model. -/
theorem flatZeroHiggsSimpsonExistence {X : Type*} [MeasureSpace X] (U : Set X)
    (r : ℕ) :
    ZeroHiggsSimpsonExistence U (fun _ => (1 : Matrix (Fin r) (Fin r) ℂ)) := by
  exact ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => 0, fun _ => 0, ⟨flatZeroHiggsSimpsonOutput U r⟩⟩

/-- Zero-weight rank-one metrics are the flat Euclidean metric. -/
@[simp] lemma rankOneMetric_zero_weight (z : ℂ) : rankOneMetric 0 z = 1 := by
  simp [rankOneMetric]

/-- Positive-weight regression: the singular rank-one metric is positive away
from the divisor and has the expected logarithmic Chern residue. -/
example {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) :
    0 < a ∧ 0 < rankOneMetric a z ∧
      chernCoeff (rankOneMetric a) z = (a : ℂ) / z :=
  ⟨ha, rankOneMetric_pos hz, chernCoeff_rankOneMetric hz⟩

/-- The flat two-by-two identity is a nondegenerate example of the metric data. -/
example : (1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp


end

end Mochizuki
