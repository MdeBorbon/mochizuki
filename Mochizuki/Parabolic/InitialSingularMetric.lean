module

public import Mochizuki.Parabolic.ChernChart
public import Mochizuki.Parabolic.BidiscWeightedLattice
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The initial singular Hermitian metric in a split surface chart

This is the local metric part of Plan E, Step 2.  A point of the chart is a
pair `(z₁,z₂) : ℂ × ℂ`.  For weights `a₁,a₂`, the squared norm of the
corresponding line frame is

`(normSq z₁)^(-a₁) * (normSq z₂)^(-a₂)`,

so its norm is `‖z₁‖^(-a₁) * ‖z₂‖^(-a₂)`.  The rank-two construction puts
two such line metrics, with independent pairs of weights, on the diagonal.

All positivity and regularity statements are on the complement of the two
coordinate axes.  In particular, no nonsingular extension across the divisor
is asserted.  The norm formula is the exact normalization used by
`BidiscWeightedSectionGrowth` and hence by the existing bidisc lattice-factor
theorem.  No Simpson or analytic-existence statement is assumed here.
-/

@[expose] public section

namespace Mochizuki

open Complex Filter Topology Metric Set
open scoped Topology

noncomputable section

/-- The complement of both coordinate divisors in the split chart. -/
def puncturedBidisc : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}

/-- The product line metric whose squared norm is
`|z₁|^(-2a₁)|z₂|^(-2a₂)`. -/
def productInitialMetric (a₁ a₂ : ℝ) (p : ℂ × ℂ) : ℝ :=
  rankOneMetric a₁ p.1 * rankOneMetric a₂ p.2

/-- The (unsquared) norm determined by `productInitialMetric`. -/
def productInitialNorm (a₁ a₂ : ℝ) (p : ℂ × ℂ) : ℝ :=
  ‖p.1‖ ^ (-a₁) * ‖p.2‖ ^ (-a₂)

/-- Chern coefficient in the first coordinate, with the second coordinate
frozen. -/
def chernCoeffFirst (h : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℂ :=
  chernCoeff (fun z => h (z, p.2)) p.1

/-- Chern coefficient in the second coordinate, with the first coordinate
frozen. -/
def chernCoeffSecond (h : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℂ :=
  chernCoeff (fun w => h (p.1, w)) p.2

/-- The antiholomorphic derivative, normalized like `partialZ`. -/
def partialZbar (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I)

/-- The four components of the smooth Chern curvature in the split chart.
The first index is the coefficient direction and the second is the
antiholomorphic derivative direction. -/
def chernCurvatureFirstFirst (h : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℂ :=
  partialZbar (fun z => chernCoeffFirst h (z, p.2)) p.1

def chernCurvatureFirstSecond (h : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℂ :=
  partialZbar (fun w => chernCoeffFirst h (p.1, w)) p.2

def chernCurvatureSecondFirst (h : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℂ :=
  partialZbar (fun z => chernCoeffSecond h (z, p.2)) p.1

def chernCurvatureSecondSecond (h : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℂ :=
  partialZbar (fun w => chernCoeffSecond h (p.1, w)) p.2

/-- Independent weights on two diagonal line summands: `a j i` is the weight
of summand `j` along coordinate `i`. -/
abbrev SplitWeights := Fin 2 → Fin 2 → ℝ

/-- Squared norm on one diagonal summand of the split rank-two metric. -/
def splitInitialSquaredNorm (a : SplitWeights) (p : ℂ × ℂ) (j : Fin 2) : ℝ :=
  productInitialMetric (a j 0) (a j 1) p

/-- The diagonal real matrix of squared norms. -/
def splitInitialMatrix (a : SplitWeights) (p : ℂ × ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun j => splitInitialSquaredNorm a p j

/-- The same diagonal metric as a complex matrix. -/
def splitInitialMatrixComplex (a : SplitWeights) (p : ℂ × ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j => (splitInitialSquaredNorm a p j : ℂ)

/-- The complex Hermitian quadratic form associated to the diagonal metric. -/
def splitInitialForm (a : SplitWeights) (p : ℂ × ℂ) (v : Fin 2 → ℂ) : ℝ :=
  ∑ j, splitInitialSquaredNorm a p j * Complex.normSq (v j)

@[simp] theorem mem_puncturedBidisc {p : ℂ × ℂ} :
    p ∈ puncturedBidisc ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 := Iff.rfl

/-- The one-variable squared norm is exactly `‖z‖^(-2a)`, including Lean's
conventional value at zero. -/
theorem rankOneMetric_eq_norm_rpow (a : ℝ) (z : ℂ) :
    rankOneMetric a z = ‖z‖ ^ (-2 * a) := by
  unfold rankOneMetric
  rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast]
  rw [← Real.rpow_mul (norm_nonneg z)]
  congr 1
  ring

/-- Squaring the explicit product norm gives the product squared norm. -/
theorem productInitialNorm_sq (a₁ a₂ : ℝ) (p : ℂ × ℂ) :
    productInitialNorm a₁ a₂ p ^ 2 = productInitialMetric a₁ a₂ p := by
  unfold productInitialNorm productInitialMetric
  rw [mul_pow, rankOneMetric_eq_norm_rpow, rankOneMetric_eq_norm_rpow]
  congr 1
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg p.1)]
    congr 1
    ring
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg p.2)]
    congr 1
    ring

@[simp] theorem productInitialMetric_pos {a₁ a₂ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) : 0 < productInitialMetric a₁ a₂ p :=
  mul_pos (rankOneMetric_pos hp.1) (rankOneMetric_pos hp.2)

@[simp] theorem productInitialNorm_pos {a₁ a₂ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) : 0 < productInitialNorm a₁ a₂ p :=
  mul_pos
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp.1) _)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp.2) _)

@[simp] theorem splitInitialSquaredNorm_pos {a : SplitWeights} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) (j : Fin 2) :
    0 < splitInitialSquaredNorm a p j :=
  productInitialMetric_pos hp

/-- The complex diagonal matrix is Hermitian. -/
theorem splitInitialMatrixComplex_isHermitian (a : SplitWeights) (p : ℂ × ℂ) :
    (splitInitialMatrixComplex a p).IsHermitian := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [splitInitialMatrixComplex, Matrix.conjTranspose_apply]
  · simp [splitInitialMatrixComplex, Matrix.conjTranspose_apply, h, Ne.symm h]

/-- The complex quadratic form is a positive real multiple of the squared
coordinates; in particular it is positive on every nonzero complex vector. -/
theorem splitInitialForm_pos {a : SplitWeights} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    0 < splitInitialForm a p v := by
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (splitInitialSquaredNorm_pos hp j).le (Complex.normSq_nonneg _)
  · obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      funext j
      exact h j
    exact ⟨j, Finset.mem_univ _, mul_pos (splitInitialSquaredNorm_pos hp j)
      (Complex.normSq_pos.mpr hj)⟩

/-- The real quadratic form is exactly the complex quadratic form of the
diagonal Hermitian matrix. -/
theorem splitInitialMatrixComplex_mulVec_form (a : SplitWeights) (p : ℂ × ℂ)
    (v : Fin 2 → ℂ) :
    ∑ i, star (v i) * ((splitInitialMatrixComplex a p).mulVec v i) =
      (splitInitialForm a p v : ℂ) := by
  rw [splitInitialForm, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [splitInitialMatrixComplex, Matrix.mulVec_diagonal]
  rw [Complex.ofReal_mul]
  calc
    star (v i) * ((splitInitialSquaredNorm a p i : ℂ) * v i) =
        (splitInitialSquaredNorm a p i : ℂ) * (v i * star (v i)) := by ring
    _ = (splitInitialSquaredNorm a p i : ℂ) * (Complex.normSq (v i) : ℂ) := by
      change (splitInitialSquaredNorm a p i : ℂ) *
        (v i * starRingEnd ℂ (v i)) = _
      rw [Complex.mul_conj]

/-- The determinant of the split metric is the product of its two line
squared norms. -/
theorem splitInitialMatrix_det {a : SplitWeights} (p : ℂ × ℂ) :
    (splitInitialMatrix a p).det =
      splitInitialSquaredNorm a p 0 * splitInitialSquaredNorm a p 1 := by
  simp [splitInitialMatrix, Matrix.det_diagonal, Fin.prod_univ_two]

theorem splitInitialMatrix_det_pos {a : SplitWeights} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) : 0 < (splitInitialMatrix a p).det := by
  rw [splitInitialMatrix_det]
  exact mul_pos (splitInitialSquaredNorm_pos hp 0) (splitInitialSquaredNorm_pos hp 1)

/-- The one-variable initial metric is smooth of every finite or infinite
order at every point away from its coordinate axis. -/
theorem contDiffAt_rankOneMetric {n : WithTop ℕ∞} (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ n (rankOneMetric a) z := by
  have hre : ContDiff ℝ n (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ n (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  have hsq : ContDiffAt ℝ n (fun w : ℂ => Complex.normSq w) z := by
    simpa [Complex.normSq_apply] using
      ((hre.mul hre).add (him.mul him)).contDiffAt
  exact hsq.rpow_const_of_ne (Complex.normSq_pos.mpr hz).ne'

/-- The product initial metric is smooth of every order away from both axes. -/
theorem contDiffAt_productInitialMetric {n : WithTop ℕ∞} (a₁ a₂ : ℝ)
    {p : ℂ × ℂ} (hp : p ∈ puncturedBidisc) :
    ContDiffAt ℝ n (productInitialMetric a₁ a₂) p := by
  apply ContDiffAt.mul
  · exact (contDiffAt_rankOneMetric a₁ hp.1).comp p contDiffAt_fst
  · exact (contDiffAt_rankOneMetric a₂ hp.2).comp p contDiffAt_snd

/-- Every diagonal coefficient of the split rank-two metric is smooth away
from the divisor. -/
theorem contDiffAt_splitInitialSquaredNorm {n : WithTop ℕ∞} (a : SplitWeights)
    {p : ℂ × ℂ} (hp : p ∈ puncturedBidisc) (j : Fin 2) :
    ContDiffAt ℝ n (fun q => splitInitialSquaredNorm a q j) p :=
  contDiffAt_productInitialMetric _ _ hp

/-- Multiplication of a line metric by a nonzero constant frame factor does
not change its Chern coefficient.  Differentiability is stated explicitly;
it is verified for the initial metric below. -/
lemma chernCoeff_mul_const_of_differentiable {c : ℝ} {h : ℂ → ℝ} {z : ℂ}
    (hc : c ≠ 0) (hh : DifferentiableAt ℝ (fun w => (h w : ℂ)) z) :
    chernCoeff (fun w => h w * c) z = chernCoeff h z := by
  have hpartial : partialZ (fun w => (((h w * c : ℝ) : ℂ))) z =
      (c : ℂ) * partialZ (fun w => (h w : ℂ)) z := by
    unfold partialZ
    simp_rw [Complex.ofReal_mul]
    rw [fderiv_mul_const hh]
    change (1 / 2 : ℂ) *
      ((c : ℂ) * fderiv ℝ (fun w => (h w : ℂ)) z 1 -
        Complex.I * ((c : ℂ) * fderiv ℝ (fun w => (h w : ℂ)) z Complex.I)) = _
    ring
  unfold chernCoeff
  rw [hpartial]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  simp_rw [Complex.ofReal_mul]
  field_simp

/-- First Chern coefficient of the product initial metric. -/
theorem chernCoeffFirst_productInitialMetric {a₁ a₂ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) :
    chernCoeffFirst (productInitialMetric a₁ a₂) p = (a₁ : ℂ) / p.1 := by
  unfold chernCoeffFirst productInitialMetric
  change chernCoeff (fun z => rankOneMetric a₁ z * rankOneMetric a₂ p.2) p.1 = _
  rw [chernCoeff_mul_const_of_differentiable
    (c := rankOneMetric a₂ p.2) (h := rankOneMetric a₁)
    (rankOneMetric_pos hp.2).ne'
    (hasFDerivAt_rankOneMetric_cast hp.1).differentiableAt]
  exact chernCoeff_rankOneMetric hp.1

/-- Second Chern coefficient of the product initial metric. -/
theorem chernCoeffSecond_productInitialMetric {a₁ a₂ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) :
    chernCoeffSecond (productInitialMetric a₁ a₂) p = (a₂ : ℂ) / p.2 := by
  unfold chernCoeffSecond productInitialMetric
  simp_rw [mul_comm (rankOneMetric a₁ p.1)]
  change chernCoeff (fun w => rankOneMetric a₂ w * rankOneMetric a₁ p.1) p.2 = _
  rw [chernCoeff_mul_const_of_differentiable
    (c := rankOneMetric a₁ p.1) (h := rankOneMetric a₂)
    (rankOneMetric_pos hp.1).ne'
    (hasFDerivAt_rankOneMetric_cast hp.2).differentiableAt]
  exact chernCoeff_rankOneMetric hp.2

/-- In a split rank-two metric, the Chern coefficients are diagonal and each
summand sees exactly its two assigned weights. -/
theorem chernCoeffFirst_splitInitialSquaredNorm {a : SplitWeights} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) (j : Fin 2) :
    chernCoeffFirst (fun q => splitInitialSquaredNorm a q j) p = (a j 0 : ℂ) / p.1 :=
  chernCoeffFirst_productInitialMetric hp

theorem chernCoeffSecond_splitInitialSquaredNorm {a : SplitWeights} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) (j : Fin 2) :
    chernCoeffSecond (fun q => splitInitialSquaredNorm a q j) p = (a j 1 : ℂ) / p.2 :=
  chernCoeffSecond_productInitialMetric hp

/-- The antiholomorphic derivative of a complex-differentiable function is
zero.  This is the Cauchy--Riemann equation in the `partialZ` normalization. -/
lemma partialZbar_eq_zero_of_differentiableAt {φ : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ φ z) : partialZbar φ z = 0 := by
  have hreal : fderiv ℝ φ z = (fderiv ℂ φ z).restrictScalars ℝ :=
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  have hI : fderiv ℝ φ z Complex.I = Complex.I * fderiv ℝ φ z 1 := by
    rw [hreal]
    change (fderiv ℂ φ z) Complex.I = Complex.I * (fderiv ℂ φ z) 1
    calc
      (fderiv ℂ φ z) Complex.I =
          (fderiv ℂ φ z) (Complex.I • (1 : ℂ)) := by simp
      _ = Complex.I • (fderiv ℂ φ z) 1 := (fderiv ℂ φ z).map_smul _ _
      _ = Complex.I * (fderiv ℂ φ z) 1 := rfl
  unfold partialZbar
  rw [hI]
  ring_nf
  simp [Complex.I_sq]

lemma partialZbar_div {a : ℝ} {z : ℂ} (hz : z ≠ 0) :
    partialZbar (fun w => (a : ℂ) / w) z = 0 := by
  apply partialZbar_eq_zero_of_differentiableAt
  exact (differentiableAt_const (a : ℂ)).div differentiableAt_id hz

lemma eventually_chernCoeffFirst_productInitialMetric {a₁ a₂ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) :
    (fun z => chernCoeffFirst (productInitialMetric a₁ a₂) (z, p.2)) =ᶠ[𝓝 p.1]
      (fun z => (a₁ : ℂ) / z) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hp.1] with z hz
  have hz' : z ≠ 0 := by simpa using hz
  exact chernCoeffFirst_productInitialMetric (p := (z, p.2)) ⟨hz', hp.2⟩

lemma eventually_chernCoeffSecond_productInitialMetric {a₁ a₂ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) :
    (fun w => chernCoeffSecond (productInitialMetric a₁ a₂) (p.1, w)) =ᶠ[𝓝 p.2]
      (fun w => (a₂ : ℂ) / w) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hp.2] with w hw
  have hw' : w ≠ 0 := by simpa using hw
  exact chernCoeffSecond_productInitialMetric (p := (p.1, w)) ⟨hp.1, hw'⟩

/-- The `(1,1)` Chern-curvature component in the first coordinate vanishes
away from its axis. -/
theorem chernCurvatureFirstFirst_productInitialMetric {a₁ a₂ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) :
    chernCurvatureFirstFirst (productInitialMetric a₁ a₂) p = 0 := by
  unfold chernCurvatureFirstFirst partialZbar
  rw [(eventually_chernCoeffFirst_productInitialMetric hp).fderiv_eq]
  simpa [partialZbar] using (partialZbar_div (a := a₁) hp.1)

/-- The `(2,2)` Chern-curvature component in the second coordinate vanishes
away from its axis. -/
theorem chernCurvatureSecondSecond_productInitialMetric {a₁ a₂ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) :
    chernCurvatureSecondSecond (productInitialMetric a₁ a₂) p = 0 := by
  unfold chernCurvatureSecondSecond partialZbar
  rw [(eventually_chernCoeffSecond_productInitialMetric hp).fderiv_eq]
  simpa [partialZbar] using (partialZbar_div (a := a₂) hp.2)

/-- The mixed `(1,2)` component vanishes because the first Chern coefficient
is locally independent of the second coordinate. -/
theorem chernCurvatureFirstSecond_productInitialMetric {a₁ a₂ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) :
    chernCurvatureFirstSecond (productInitialMetric a₁ a₂) p = 0 := by
  have hev : (fun w => chernCoeffFirst (productInitialMetric a₁ a₂) (p.1, w)) =ᶠ[𝓝 p.2]
      (fun _ => (a₁ : ℂ) / p.1) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hp.2] with w hw
    have hw' : w ≠ 0 := by simpa using hw
    exact chernCoeffFirst_productInitialMetric (p := (p.1, w)) ⟨hp.1, hw'⟩
  unfold chernCurvatureFirstSecond partialZbar
  rw [hev.fderiv_eq]
  simp

/-- The mixed `(2,1)` component vanishes because the second Chern coefficient
is locally independent of the first coordinate. -/
theorem chernCurvatureSecondFirst_productInitialMetric {a₁ a₂ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) :
    chernCurvatureSecondFirst (productInitialMetric a₁ a₂) p = 0 := by
  have hev : (fun z => chernCoeffSecond (productInitialMetric a₁ a₂) (z, p.2)) =ᶠ[𝓝 p.1]
      (fun _ => (a₂ : ℂ) / p.2) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hp.1] with z hz
    have hz' : z ≠ 0 := by simpa using hz
    exact chernCoeffSecond_productInitialMetric (p := (z, p.2)) ⟨hz', hp.2⟩
  unfold chernCurvatureSecondFirst partialZbar
  rw [hev.fderiv_eq]
  simp

/-- The complete smooth Chern curvature of each split line vanishes on the
punctured bidisc.  This does **not** assert removability or vanishing of the
divisor currents in a global Chern--Weil formula. -/
theorem smoothChernCurvature_productInitialMetric {a₁ a₂ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ puncturedBidisc) :
    chernCurvatureFirstFirst (productInitialMetric a₁ a₂) p = 0 ∧
    chernCurvatureFirstSecond (productInitialMetric a₁ a₂) p = 0 ∧
    chernCurvatureSecondFirst (productInitialMetric a₁ a₂) p = 0 ∧
    chernCurvatureSecondSecond (productInitialMetric a₁ a₂) p = 0 :=
  ⟨chernCurvatureFirstFirst_productInitialMetric hp,
    chernCurvatureFirstSecond_productInitialMetric hp,
    chernCurvatureSecondFirst_productInitialMetric hp,
    chernCurvatureSecondSecond_productInitialMetric hp⟩

/-- The weighted lattice theorem stated directly with the norm of the
initial metric.  This is the same statement as
`bidiscWeightedSectionGrowth_iff_factor`; the definition
`productInitialNorm` makes the normalization visible. -/
theorem bidiscWeightedSectionGrowth_iff_factor_initialNorm
    {f : ℂ × ℂ → ℂ} {r s a₁ a₂ b₁ b₂ : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hf : MultiVariableTests.HolomorphicOnPuncturedBidisc f r s) :
    (∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0,
      ∀ z w : ℂ, 0 < ‖z‖ → ‖z‖ < δ → 0 < ‖w‖ → ‖w‖ < δ →
        ‖f (z, w)‖ * productInitialNorm a₁ a₂ (z, w) ≤
          C * ‖z‖ ^ (-b₁ - ε) * ‖w‖ ^ (-b₂ - ε)) ↔
      MultiVariableTests.HasBidiscHolomorphicFactorAtZero f (a₁ - b₁) (a₂ - b₂) := by
  simpa only [BidiscWeightedSectionGrowth, productInitialNorm, mul_assoc] using
    (bidiscWeightedSectionGrowth_iff_factor
      (f := f) (r := r) (s := s) (α₁ := a₁) (α₂ := a₂) (b₁ := b₁) (b₂ := b₂)
      hr hs hf)

/-- Zero weights give the standard product metric, with no singularity. -/
@[simp] theorem productInitialMetric_zero_zero (p : ℂ × ℂ) :
    productInitialMetric 0 0 p = 1 := by
  simp [productInitialMetric, rankOneMetric]

@[simp] theorem productInitialNorm_zero_zero (p : ℂ × ℂ) :
    productInitialNorm 0 0 p = 1 := by
  simp [productInitialNorm]

/-- A positive-weight numerical example: at `(1,1)` every product weight has
unit squared norm. -/
@[simp] theorem productInitialMetric_one_one (a₁ a₂ : ℝ) :
    productInitialMetric a₁ a₂ ((1 : ℂ), (1 : ℂ)) = 1 := by
  simp [productInitialMetric, rankOneMetric]

/-! ## Regression tests and standard-dependency audit -/

/-- A rank-two weight array with one genuinely positive weight. -/
def positiveTestWeights : SplitWeights :=
  fun j i => if j = 0 ∧ i = 0 then (1 / 2 : ℝ) else 0

example : productInitialMetric (1 / 2 : ℝ) 0 ((2 : ℂ), (1 : ℂ)) = 1 / 2 := by
  rw [productInitialMetric, rankOneMetric_eq_norm_rpow]
  norm_num [rankOneMetric, Real.rpow_neg, Real.rpow_one]

example : splitInitialSquaredNorm positiveTestWeights ((2 : ℂ), (1 : ℂ)) 0 = 1 / 2 := by
  rw [splitInitialSquaredNorm]
  change productInitialMetric (1 / 2 : ℝ) 0 ((2 : ℂ), (1 : ℂ)) = 1 / 2
  rw [productInitialMetric, rankOneMetric_eq_norm_rpow]
  norm_num [rankOneMetric, Real.rpow_neg, Real.rpow_one]

example : 0 < splitInitialForm positiveTestWeights ((2 : ℂ), (1 : ℂ)) (fun _ => 1) := by
  apply splitInitialForm_pos
  · exact ⟨by norm_num, by norm_num⟩
  · intro h
    have := congrFun h 0
    norm_num at this

example (p : ℂ × ℂ) :
    productInitialNorm 0 0 p ^ 2 = productInitialMetric 0 0 p := by
  exact productInitialNorm_sq 0 0 p


end

end Mochizuki
