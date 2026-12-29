module

public import Mochizuki.Parabolic.Removable
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
The torus-kernel and joint-differentiability infrastructure below is copied
from swarm member m8's checked `TorusProbe.lean`. The one-estimate scalar
lemma and the subsequent bidisc identification are developed in this file by
m9. Keeping the checked prototype verbatim makes its provenance explicit.
-/

@[expose] public section

open Filter Topology Metric Set MeasureTheory
open scoped Topology Interval Real

set_option maxHeartbeats 800000

namespace Mochizuki

noncomputable section

def angleSquare : Set (ℝ × ℝ) := (Icc 0 (2 * π)) ×ˢ (Icc 0 (2 * π))

noncomputable def angleProductMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc 0 (2 * π))).prod (volume.restrict (Icc 0 (2 * π)))

noncomputable def kernel2 (ζ η : ℂ) (x : ℂ × ℂ) : ℂ :=
  (ζ - x.1)⁻¹ * (η - x.2)⁻¹

noncomputable def pairCLM (a b : ℂ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.coprodEquivL (𝕜 := ℂ) (S := ℂ) (E := ℂ) (F := ℂ) (G := ℂ)
    (ContinuousLinearMap.toSpanSingleton ℂ a, ContinuousLinearMap.toSpanSingleton ℂ b)

lemma continuousOn_pairCLM {Y : Type*} [TopologicalSpace Y] {s : Set Y} {a b : Y → ℂ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun y => pairCLM (a y) (b y)) s := by
  apply (ContinuousLinearMap.coprodEquivL (𝕜 := ℂ) (S := ℂ)
    (E := ℂ) (F := ℂ) (G := ℂ)).continuous.comp_continuousOn
  exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).continuous.comp_continuousOn ha).prodMk
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).continuous.comp_continuousOn hb)

noncomputable def kernel2Deriv (ζ η : ℂ) (x : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  pairCLM (((ζ - x.1) ^ 2)⁻¹ * (η - x.2)⁻¹)
    ((ζ - x.1)⁻¹ * ((η - x.2) ^ 2)⁻¹)

lemma hasFDerivAt_kernel2 {ζ η : ℂ} {x : ℂ × ℂ}
    (hζ : ζ - x.1 ≠ 0) (hη : η - x.2 ≠ 0) :
    HasFDerivAt (kernel2 ζ η) (kernel2Deriv ζ η x) x := by
  have hz : HasFDerivAt (fun y : ℂ × ℂ => (ζ - y.1)⁻¹)
      (((ζ - x.1) ^ 2)⁻¹ • ContinuousLinearMap.fst ℂ ℂ ℂ) x := by
    have hlin : HasFDerivAt (fun y : ℂ × ℂ => ζ - y.1)
        (-ContinuousLinearMap.fst ℂ ℂ ℂ) x := by
      simpa using (hasFDerivAt_fst (𝕜 := ℂ) (p := x)).const_sub ζ
    have hi := (hasFDerivAt_inv hζ).comp x hlin
    convert hi using 1 <;> ext v <;> simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hw : HasFDerivAt (fun y : ℂ × ℂ => (η - y.2)⁻¹)
      (((η - x.2) ^ 2)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ) x := by
    have hlin : HasFDerivAt (fun y : ℂ × ℂ => η - y.2)
        (-ContinuousLinearMap.snd ℂ ℂ ℂ) x := by
      simpa using (hasFDerivAt_snd (𝕜 := ℂ) (p := x)).const_sub η
    have hi := (hasFDerivAt_inv hη).comp x hlin
    convert hi using 1 <;> ext v <;> simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hm := hz.mul hw
  convert hm using 1 <;> ext v <;> simp [kernel2, kernel2Deriv, pairCLM] <;> ring

lemma circleMap_sub_ne_zero {R r : ℝ} (hR : 0 < R) (hr : r ≤ R)
    {x : ℂ} (hx : x ∈ ball 0 r) (θ : ℝ) :
    circleMap 0 R θ - x ≠ 0 := by
  apply sub_ne_zero.mpr
  exact Metric.sphere_disjoint_ball.ne_of_mem
    (circleMap_mem_sphere 0 hR.le θ) (ball_subset_ball hr hx)

/-- The data on the boundary torus; it is independent of the interior point. -/
noncomputable def torusData (R S : ℝ) (f : ℂ → ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (circleMap 0 R) p.1 * deriv (circleMap 0 S) p.2 *
    f (circleMap 0 R p.1) (circleMap 0 S p.2)

noncomputable def torusIntegrand (R S : ℝ) (f : ℂ → ℂ → ℂ)
    (x : ℂ × ℂ) (p : ℝ × ℝ) : ℂ :=
  torusData R S f p * kernel2 (circleMap 0 R p.1) (circleMap 0 S p.2) x

noncomputable def torusIntegrandDeriv (R S : ℝ) (f : ℂ → ℂ → ℂ)
    (x : ℂ × ℂ) (p : ℝ × ℝ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  pairCLM
    (torusData R S f p * (((circleMap 0 R p.1 - x.1) ^ 2)⁻¹ * (circleMap 0 S p.2 - x.2)⁻¹))
    (torusData R S f p * ((circleMap 0 R p.1 - x.1)⁻¹ * ((circleMap 0 S p.2 - x.2) ^ 2)⁻¹))

lemma hasFDerivAt_torusIntegrand {R S r t : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hr : r ≤ R) (ht : t ≤ S) {f : ℂ → ℂ → ℂ}
    {x : ℂ × ℂ} (hx : x ∈ (ball 0 r) ×ˢ (ball 0 t)) (p : ℝ × ℝ) :
    HasFDerivAt (fun y => torusIntegrand R S f y p) (torusIntegrandDeriv R S f x p) x := by
  have h := (hasFDerivAt_kernel2
    (circleMap_sub_ne_zero hR hr hx.1 p.1)
    (circleMap_sub_ne_zero hS ht hx.2 p.2)).mul_const (torusData R S f p)
  convert h using 1
  · funext y
    simp only [torusIntegrand]
    ring
  · apply ContinuousLinearMap.ext
    intro v
    simp [torusIntegrandDeriv, kernel2Deriv, pairCLM,
      ContinuousLinearMap.coprodEquivL, ContinuousLinearMap.coprodEquiv,
      ContinuousLinearMap.coprod, ContinuousLinearMap.toSpanSingleton]
    <;> ring

lemma continuousOn_torusData {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    {f : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2)
      ((sphere 0 R) ×ˢ (sphere 0 S))) :
    ContinuousOn (torusData R S f) angleSquare := by
  have hf' : ContinuousOn (fun p : ℝ × ℝ =>
      f (circleMap 0 R p.1) (circleMap 0 S p.2)) angleSquare := by
    change ContinuousOn ((fun p : ℂ × ℂ => f p.1 p.2) ∘
      (fun p : ℝ × ℝ => (circleMap 0 R p.1, circleMap 0 S p.2))) angleSquare
    apply hf.comp
    · exact (continuous_circleMap 0 R).comp_continuousOn continuousOn_fst |>.prodMk
        ((continuous_circleMap 0 S).comp_continuousOn continuousOn_snd)
    · intro p hp
      exact ⟨circleMap_mem_sphere 0 hR.le p.1, circleMap_mem_sphere 0 hS.le p.2⟩
  have heqR : (fun p : ℝ × ℝ => deriv (circleMap 0 R) p.1) =
      fun p => (R * Complex.I) * Complex.exp (p.1 * Complex.I) := by
    funext p
    simp [deriv_circleMap, circleMap, mul_assoc, mul_comm]
  have heqS : (fun p : ℝ × ℝ => deriv (circleMap 0 S) p.2) =
      fun p => (S * Complex.I) * Complex.exp (p.2 * Complex.I) := by
    funext p
    simp [deriv_circleMap, circleMap, mul_assoc, mul_comm]
  have hderivR : ContinuousOn (fun p : ℝ × ℝ => deriv (circleMap 0 R) p.1) angleSquare := by
    rw [heqR]
    fun_prop
  have hderivS : ContinuousOn (fun p : ℝ × ℝ => deriv (circleMap 0 S) p.2) angleSquare := by
    rw [heqS]
    fun_prop
  exact (hderivR.mul hderivS).mul hf'

lemma continuousOn_torusIntegrand {R S r t : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hr : r ≤ R) (ht : t ≤ S) {f : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2)
      ((sphere 0 R) ×ˢ (sphere 0 S))) :
    ContinuousOn (Function.uncurry (torusIntegrand R S f))
      (((ball 0 r) ×ˢ (ball 0 t)) ×ˢ angleSquare) := by
  have hD : ContinuousOn (fun y : (ℂ × ℂ) × (ℝ × ℝ) => torusData R S f y.2)
      (((ball 0 r) ×ˢ (ball 0 t)) ×ˢ angleSquare) :=
    (continuousOn_torusData hR hS hf).comp continuousOn_snd (fun _ hp => hp.2)
  have hK : ContinuousOn (fun y : (ℂ × ℂ) × (ℝ × ℝ) =>
      kernel2 (circleMap 0 R y.2.1) (circleMap 0 S y.2.2) y.1)
      (((ball 0 r) ×ˢ (ball 0 t)) ×ˢ angleSquare) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.inv₀
      · fun_prop
      · intro y hy
        exact circleMap_sub_ne_zero hR hr hy.1.1 y.2.1
    · apply ContinuousOn.inv₀
      · fun_prop
      · intro y hy
        exact circleMap_sub_ne_zero hS ht hy.1.2 y.2.2
  change ContinuousOn (fun y : (ℂ × ℂ) × (ℝ × ℝ) =>
    torusData R S f y.2 * kernel2 (circleMap 0 R y.2.1) (circleMap 0 S y.2.2) y.1)
    (((ball 0 r) ×ˢ (ball 0 t)) ×ˢ angleSquare)
  exact hD.mul hK

lemma continuousOn_torusIntegrandDeriv {R S r t : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hr : r ≤ R) (ht : t ≤ S) {f : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2)
      ((sphere 0 R) ×ˢ (sphere 0 S))) :
    ContinuousOn (fun y : (ℂ × ℂ) × (ℝ × ℝ) => torusIntegrandDeriv R S f y.1 y.2)
      (((ball 0 r) ×ˢ (ball 0 t)) ×ˢ angleSquare) := by
  simp only [torusIntegrandDeriv]
  have hD : ContinuousOn (fun y : (ℂ × ℂ) × (ℝ × ℝ) => torusData R S f y.2)
      (((ball 0 r) ×ˢ (ball 0 t)) ×ˢ angleSquare) :=
    (continuousOn_torusData hR hS hf).comp continuousOn_snd (fun _ hp => hp.2)
  have hRbase : ContinuousOn (fun y : (ℂ × ℂ) × (ℝ × ℝ) =>
      circleMap 0 R y.2.1 - y.1.1) (((ball 0 r) ×ˢ (ball 0 t)) ×ˢ angleSquare) := by
    fun_prop
  have hSbase : ContinuousOn (fun y : (ℂ × ℂ) × (ℝ × ℝ) =>
      circleMap 0 S y.2.2 - y.1.2) (((ball 0 r) ×ˢ (ball 0 t)) ×ˢ angleSquare) := by
    fun_prop
  have hRinv := hRbase.inv₀ (fun y hy => circleMap_sub_ne_zero hR hr hy.1.1 y.2.1)
  have hSinv := hSbase.inv₀ (fun y hy => circleMap_sub_ne_zero hS ht hy.1.2 y.2.2)
  apply continuousOn_pairCLM
  · exact hD.mul (((hRbase.pow 2).inv₀ (fun y hy =>
      pow_ne_zero 2 (circleMap_sub_ne_zero hR hr hy.1.1 y.2.1))).mul hSinv)
  · exact hD.mul (hRinv.mul ((hSbase.pow 2).inv₀ (fun y hy =>
      pow_ne_zero 2 (circleMap_sub_ne_zero hS ht hy.1.2 y.2.2))))

lemma differentiableOn_torusIntegral {R S r t : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hr : r ≤ R) (ht : t ≤ S) {f : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2)
      ((sphere 0 R) ×ˢ (sphere 0 S))) :
    DifferentiableOn ℂ
      (fun x : ℂ × ℂ => ∫ p in angleSquare, torusIntegrand R S f x p ∂angleProductMeasure)
      ((ball 0 r) ×ˢ (ball 0 t)) := by
  let ν : Measure ℝ := volume.restrict (Icc 0 (2 * π))
  letI : IsFiniteMeasure ν := ⟨by
    rw [show (Set.univ : Set ℝ) = Set.univ from rfl]
    simp only [ν, Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  letI : IsFiniteMeasure angleProductMeasure := by
    dsimp [angleProductMeasure]
    infer_instance
  intro x hx
  refine DifferentiableAt.differentiableWithinAt ?_
  have hmain := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := angleProductMeasure) (x₀ := x)
    (u := (ball 0 r) ×ˢ (ball 0 t)) (k := angleSquare) (s := angleSquare)
    ((isOpen_ball.prod isOpen_ball).mem_nhds hx)
    (isCompact_Icc.prod isCompact_Icc)
    (measurableSet_Icc.prod measurableSet_Icc)
    (measure_ne_top _ _) (Subset.rfl)
    (continuousOn_torusIntegrand hR hS hr ht hf)
    (fun p _ => fun y hy => (hasFDerivAt_torusIntegrand hR hS hr ht hy p).differentiableAt.differentiableWithinAt)
    ?_
  · exact hmain.differentiableAt
  · apply (continuousOn_torusIntegrandDeriv hR hS hr ht hf).congr
    intro y hy
    exact (hasFDerivAt_torusIntegrand hR hS hr ht hy.1 y.2).fderiv

end
end Mochizuki


/-!
# A one-estimate form of the scalar removable-singularity lemma

Only one of the all-epsilon estimates is needed to clear the ceiling power.
This is useful for slices of a bidisc growth hypothesis, where the allowed
radius may depend on epsilon and hence a fixed slice need not satisfy the
whole all-epsilon predicate.
-/

open Filter Topology Metric Set
open scoped Topology

namespace Mochizuki

noncomputable section

/-- If one admissible estimate `‖f z‖ ≤ C ‖z‖^(q-ε)` holds, then `f`
factors through `z^ceil q` on its full punctured ball of holomorphy.
The admissibility condition is exactly the little-o condition used by
Riemann's removable-singularity theorem. -/
theorem exists_holomorphic_factor_on_ball_of_one_bound
    {f : ℂ → ℂ} {r q ε C : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r \ {0}))
    (hε : -1 < q - (⌈q⌉ : ℝ) - ε)
    (hbound : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖f z‖ ≤ C * ‖z‖ ^ (q - ε)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 r) ∧
      ∀ z ∈ ball 0 r \ {0}, f z = z ^ (⌈q⌉ : ℤ) * g z := by
  let n : ℤ := ⌈q⌉
  let a : ℝ := q - ε - (n : ℝ) + 1
  have ha : 0 < a := by
    dsimp [a, n]
    linarith
  let F : ℂ → ℂ := fun z => if z = 0 then 0 else (z ^ n)⁻¹ * f z
  have hF0 : F 0 = 0 := by simp [F]
  have hFdiff : DifferentiableOn ℂ F (ball 0 r \ {0}) := by
    intro z hz
    have hzne : z ≠ 0 := hz.2
    have hopen : IsOpen (ball (0 : ℂ) r \ ({0} : Set ℂ)) :=
      isOpen_ball.sdiff isClosed_singleton
    have hfd : DifferentiableAt ℂ f z := hf.differentiableAt (hopen.mem_nhds hz)
    have hzd : DifferentiableAt ℂ (fun w : ℂ => w ^ n) z :=
      differentiableAt_zpow.mpr (Or.inl hzne)
    have hinv : DifferentiableAt ℂ (fun w : ℂ => (w ^ n)⁻¹) z :=
      hzd.inv (zpow_ne_zero n hzne)
    have hprod : DifferentiableAt ℂ (fun w : ℂ => (w ^ n)⁻¹ * f w) z :=
      hinv.mul hfd
    have heqf : F =ᶠ[𝓝 z] fun w : ℂ => (w ^ n)⁻¹ * f w := by
      filter_upwards [(isOpen_compl_singleton.mem_nhds hzne)] with w hw
      have hwne : w ≠ 0 := by simpa using hw
      simp [F, hwne]
    exact (hprod.congr_of_eventuallyEq heqf).differentiableWithinAt
  have hratio_tendsto : Tendsto (fun z : ℂ => F z / z⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero'
    · exact Eventually.of_forall fun z => norm_nonneg _
    · filter_upwards [hbound, self_mem_nhdsWithin] with z hfz hz
      have hzne : z ≠ 0 := by simpa using hz
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      have hFz : F z = (z ^ n)⁻¹ * f z := by simp [F, hzne]
      have hFbound : ‖F z‖ ≤ C * ‖z‖ ^ (q - ε - (n : ℝ)) := by
        rw [hFz]
        exact norm_zpow_inv_mul_le hzne hfz
      calc
        ‖F z / z⁻¹‖ = ‖F z‖ * ‖z‖ := by
          rw [norm_div, norm_inv, div_eq_mul_inv, inv_inv]
        _ ≤ (C * ‖z‖ ^ (q - ε - (n : ℝ))) * ‖z‖ := by
          exact mul_le_mul_of_nonneg_right hFbound (norm_nonneg z)
        _ = C * ‖z‖ ^ a := by
          rw [mul_assoc, ← Real.rpow_add_one (ne_of_gt hzpos)]
    · simpa using (tendsto_norm_rpow_nhdsNE_zero ha).const_mul C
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
  let g : ℂ → ℂ := Function.update F 0 ((𝓝[≠] 0).limUnder F)
  have hgdiff : DifferentiableOn ℂ g (ball 0 r) :=
    Complex.differentiableOn_update_limUnder_of_isLittleO
      (s := ball 0 r) (c := 0) (ball_mem_nhds 0 hr) hFdiff ho
  refine ⟨g, hgdiff, ?_⟩
  intro z hz
  have hzne : z ≠ 0 := hz.2
  have hgz : g z = F z := Function.update_of_ne hzne _ _
  have hFz : F z = (z ^ n)⁻¹ * f z := by simp [F, hzne]
  have hzn : z ^ n ≠ 0 := zpow_ne_zero n hzne
  calc
    f z = (z ^ n * (z ^ n)⁻¹) * f z := by rw [mul_inv_cancel₀ hzn, one_mul]
    _ = z ^ n * ((z ^ n)⁻¹ * f z) := by ring
    _ = z ^ n * g z := by rw [← hFz, ← hgz]


end
end Mochizuki


namespace Mochizuki

noncomputable section

/-- The scalar prefactor in the two-dimensional Cauchy integral. -/
noncomputable def cauchyConstant : ℂ := (2 * π * Complex.I)⁻¹

/-- The Cauchy transform of boundary data on a distinguished torus. -/
noncomputable def doubleCauchyTransform (R S : ℝ) (f : ℂ → ℂ → ℂ)
    (x : ℂ × ℂ) : ℂ :=
  cauchyConstant ^ 2 *
    ∫ p in angleSquare, torusIntegrand R S f x p ∂angleProductMeasure

/-- Joint holomorphy of the torus Cauchy transform on every strictly smaller
bidisc. No differentiability of the boundary data is needed. -/
theorem differentiableOn_doubleCauchyTransform {R S r t : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hr : r ≤ R) (ht : t ≤ S)
    {f : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2)
      ((sphere 0 R) ×ˢ (sphere 0 S))) :
    DifferentiableOn ℂ (doubleCauchyTransform R S f)
      ((ball 0 r) ×ˢ (ball 0 t)) := by
  exact (differentiableOn_torusIntegral hR hS hr ht hf).const_mul _

/-- The angle product measure is already supported on `angleSquare`. -/
lemma restrict_angleProductMeasure :
    angleProductMeasure.restrict angleSquare = angleProductMeasure := by
  simp only [angleProductMeasure, angleSquare, Measure.prod_restrict]
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

lemma integrable_torusIntegrand {R S r t : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hr : r ≤ R) (ht : t ≤ S)
    {f : ℂ → ℂ → ℂ} {x : ℂ × ℂ}
    (hx : x ∈ (ball 0 r) ×ˢ (ball 0 t))
    (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2)
      ((sphere 0 R) ×ˢ (sphere 0 S))) :
    Integrable (torusIntegrand R S f x) angleProductMeasure := by
  letI : IsFiniteMeasure (volume.restrict (Icc 0 (2 * π))) := ⟨by
    rw [show (Set.univ : Set ℝ) = Set.univ from rfl]
    simp only [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  letI : IsFiniteMeasure angleProductMeasure := by
    dsimp [angleProductMeasure]
    infer_instance
  have hc : ContinuousOn (torusIntegrand R S f x) angleSquare :=
    (continuousOn_torusIntegrand hR hS hr ht hf).uncurry_left x hx
  have hi : IntegrableOn (torusIntegrand R S f x) angleSquare angleProductMeasure :=
    hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rwa [← restrict_angleProductMeasure]

/-- Fubini's theorem for the torus transform, in the exact angle-integral
form used for the two scalar Cauchy formulas. -/
lemma integral_torusIntegrand_eq_nested {R S r t : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hr : r ≤ R) (ht : t ≤ S)
    {f : ℂ → ℂ → ℂ} {x : ℂ × ℂ}
    (hx : x ∈ (ball 0 r) ×ˢ (ball 0 t))
    (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2)
      ((sphere 0 R) ×ˢ (sphere 0 S))) :
    (∫ p in angleSquare, torusIntegrand R S f x p ∂angleProductMeasure) =
      ∫ θ in Icc 0 (2 * π), ∫ η in Icc 0 (2 * π),
        torusIntegrand R S f x (θ, η) := by
  have hint : Integrable (torusIntegrand R S f x) angleProductMeasure :=
    integrable_torusIntegrand hR hS hr ht hx hf
  have hset : (∫ p in angleSquare, torusIntegrand R S f x p ∂angleProductMeasure) =
      ∫ p, torusIntegrand R S f x p ∂angleProductMeasure :=
    congrArg (fun μ : Measure (ℝ × ℝ) =>
      ∫ p, torusIntegrand R S f x p ∂μ) restrict_angleProductMeasure
  rw [hset, angleProductMeasure]
  exact MeasureTheory.integral_prod _ (by simpa only [angleProductMeasure] using hint)

end
end Mochizuki


namespace Mochizuki

noncomputable section

/-- Evaluate a torus Cauchy transform using its two scalar Cauchy formulas. -/
theorem doubleCauchyTransform_eq_of_scalar_formulas {R S r t : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hr : r ≤ R) (ht : t ≤ S)
    {f : ℂ → ℂ → ℂ} {x : ℂ × ℂ}
    (hx : x ∈ (ball 0 r) ×ˢ (ball 0 t))
    (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2)
      ((sphere 0 R) ×ˢ (sphere 0 S)))
    (hinner : ∀ ζ ∈ sphere (0 : ℂ) R,
      cauchyConstant * (∮ η in C(0, S), (η - x.2)⁻¹ • f ζ η) = f ζ x.2)
    (houter : cauchyConstant *
      (∮ ζ in C(0, R), (ζ - x.1)⁻¹ • f ζ x.2) = f x.1 x.2) :
    doubleCauchyTransform R S f x = f x.1 x.2 := by
  let J : ℝ → ℂ := fun θ =>
    ∫ η in Icc 0 (2 * π), deriv (circleMap 0 S) η •
      ((circleMap 0 S η - x.2)⁻¹ • f (circleMap 0 R θ) (circleMap 0 S η))
  have hJ (θ : ℝ) : cauchyConstant * J θ = f (circleMap 0 R θ) x.2 := by
    have h := hinner (circleMap 0 R θ) (circleMap_mem_sphere 0 hR.le θ)
    rw [circleIntegral_def_Icc] at h
    exact h
  have hstep (θ : ℝ) :
      (∫ η in Icc 0 (2 * π), torusIntegrand R S f x (θ, η)) =
        (deriv (circleMap 0 R) θ * (circleMap 0 R θ - x.1)⁻¹) * J θ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with η
    simp only [torusIntegrand, torusData, kernel2, J, smul_eq_mul]
    ring
  rw [doubleCauchyTransform, integral_torusIntegrand_eq_nested hR hS hr ht hx hf]
  simp_rw [hstep]
  change cauchyConstant ^ 2 *
    (∫ θ in Icc 0 (2 * π),
      (deriv (circleMap 0 R) θ * (circleMap 0 R θ - x.1)⁻¹) * J θ) = f x.1 x.2
  calc
    cauchyConstant ^ 2 *
        (∫ θ in Icc 0 (2 * π),
          (deriv (circleMap 0 R) θ * (circleMap 0 R θ - x.1)⁻¹) * J θ) =
      cauchyConstant * (∫ θ in Icc 0 (2 * π),
        cauchyConstant * ((deriv (circleMap 0 R) θ *
          (circleMap 0 R θ - x.1)⁻¹) * J θ)) := by
            rw [integral_const_mul]
            ring
    _ = cauchyConstant * (∫ θ in Icc 0 (2 * π),
        (deriv (circleMap 0 R) θ * (circleMap 0 R θ - x.1)⁻¹) *
          (cauchyConstant * J θ)) := by
            congr 1
            apply integral_congr_ae
            filter_upwards with θ
            ring
    _ = cauchyConstant * (∫ θ in Icc 0 (2 * π),
        deriv (circleMap 0 R) θ •
          ((circleMap 0 R θ - x.1)⁻¹ • f (circleMap 0 R θ) x.2)) := by
            simp_rw [hJ]
            congr 1
            apply integral_congr_ae
            filter_upwards with θ
            simp only [smul_eq_mul]
            ring
    _ = cauchyConstant *
        (∮ ζ in C(0, R), (ζ - x.1)⁻¹ • f ζ x.2) := by
          rw [circleIntegral_def_Icc]
    _ = f x.1 x.2 := houter

end
end Mochizuki


namespace Mochizuki

noncomputable section

lemma two_pi_I_ne_zero' : (2 * π * Complex.I : ℂ) ≠ 0 := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero

/-- Normalized scalar Cauchy formula. -/
lemma cauchyConstant_mul_circleIntegral {R : ℝ} {w : ℂ} {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) (hw : w ∈ ball 0 R) :
    cauchyConstant * (∮ z in C(0, R), (z - w)⁻¹ • f z) = f w := by
  rw [hd.circleIntegral_sub_inv_smul hw]
  simp only [cauchyConstant, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero', one_mul]

/-- All-epsilon growth in the punctured coordinate, locally uniform in a full
parameter disc. Constants and the radius may depend on epsilon. -/
def UniformPuncturedGrowth (f : ℂ → ℂ → ℂ) (q : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0,
    ∀ z w, 0 < ‖z‖ → ‖z‖ < δ → ‖w‖ < δ →
      ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε)

/-- Parameterized removable singularity on `(B_r \ {0}) × B_s`.
The quotient is jointly holomorphic on a full bidisc, including the z-axis.
Only one epsilon from the growth family is used in the proof. -/
theorem exists_joint_factor_mixed {f : ℂ → ℂ → ℂ} {r s q : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2)
      ((ball 0 r \ {0}) ×ˢ (ball 0 s)))
    (hA : UniformPuncturedGrowth f q) :
    ∃ ρ > 0, ∃ g : ℂ × ℂ → ℂ,
      DifferentiableOn ℂ g ((ball 0 ρ) ×ˢ (ball 0 ρ)) ∧
      ∀ z ∈ ball 0 ρ \ {0}, ∀ w ∈ ball 0 ρ,
        f z w = z ^ (⌈q⌉ : ℤ) * g (z, w) := by
  let ε₀ : ℝ := (q - (⌈q⌉ : ℝ) + 1) / 2
  have hceil : (⌈q⌉ : ℝ) - 1 < q ∧ q ≤ (⌈q⌉ : ℝ) := Int.ceil_eq_iff.mp rfl
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    linarith [hceil.1]
  have hadmiss : -1 < q - (⌈q⌉ : ℝ) - ε₀ := by
    dsimp [ε₀]
    linarith
  obtain ⟨C, hC0, δ, hδ, hbound⟩ := hA ε₀ hε₀
  let ρ : ℝ := min r (min s δ) / 2
  have hρ : 0 < ρ := half_pos (lt_min hr (lt_min hs hδ))
  have hρr : ρ < r := by
    dsimp [ρ]
    have h := min_le_left r (min s δ)
    linarith
  have hρs : ρ < s := by
    dsimp [ρ]
    have h := (min_le_right r (min s δ)).trans (min_le_left s δ)
    linarith
  have hρδ : ρ < δ := by
    dsimp [ρ]
    have h := (min_le_right r (min s δ)).trans (min_le_right s δ)
    linarith
  let n : ℤ := ⌈q⌉
  let H : ℂ → ℂ → ℂ := fun ζ η => (ζ ^ n)⁻¹ * f ζ η
  have hsphere : (sphere (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) ρ) ⊆
      (ball (0 : ℂ) r \ {0}) ×ˢ (ball (0 : ℂ) s) := by
    rintro ⟨ζ, η⟩ ⟨hζ, hη⟩
    have hζnorm : ‖ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    exact ⟨⟨(sphere_subset_closedBall hζ) |> (closedBall_subset_ball hρr), hζ0⟩,
      (sphere_subset_closedBall hη) |> (closedBall_subset_ball hρs)⟩
  have hHcont : ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2)
      ((sphere (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) ρ)) := by
    have hfcont : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2)
        ((sphere (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) ρ)) := hf.continuousOn.mono hsphere
    have hzpow : ContinuousOn (fun p : ℂ × ℂ => (p.1 ^ n)⁻¹)
        ((sphere (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) ρ)) := by
      apply ContinuousOn.inv₀
      · refine continuousOn_fst.zpow₀ n ?_
        intro p hp
        left
        have hnorm : ‖p.1‖ = ρ := by
          simpa [mem_sphere, dist_eq_norm] using hp.1
        exact norm_pos_iff.mp (by linarith)
      · intro p hp
        apply zpow_ne_zero
        have hnorm : ‖p.1‖ = ρ := by
          simpa [mem_sphere, dist_eq_norm] using hp.1
        exact norm_pos_iff.mp (by linarith)
    change ContinuousOn ((fun p : ℂ × ℂ => (p.1 ^ n)⁻¹) *
      (fun p => f p.1 p.2)) ((sphere (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) ρ))
    exact hzpow.mul hfcont
  let G : ℂ × ℂ → ℂ := doubleCauchyTransform ρ ρ H
  have hG : DifferentiableOn ℂ G ((ball 0 ρ) ×ˢ (ball 0 ρ)) :=
    differentiableOn_doubleCauchyTransform hρ hρ le_rfl le_rfl hHcont
  refine ⟨ρ, hρ, G, hG, ?_⟩
  intro z hz w hw
  have hzρ : z ∈ ball 0 ρ := hz.1
  have hz0 : z ≠ 0 := hz.2
  have hzw : (z, w) ∈ (ball 0 ρ) ×ˢ (ball 0 ρ) := ⟨hzρ, hw⟩
  have hinner : ∀ ζ ∈ sphere (0 : ℂ) ρ,
      cauchyConstant * (∮ η in C(0, ρ), (η - w)⁻¹ • H ζ η) = H ζ w := by
    intro ζ hζ
    have hζnorm : ‖ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hζr : ζ ∈ ball 0 r \ {0} :=
      ⟨(sphere_subset_closedBall hζ) |> (closedBall_subset_ball hρr), hζ0⟩
    have hwS : w ∈ ball 0 s := ball_subset_ball hρs.le hw
    have hfd : DifferentiableOn ℂ (fun η => f ζ η) (ball 0 s) := by
      intro η hη
      have hopen : IsOpen ((ball (0 : ℂ) r \ {0}) ×ˢ (ball (0 : ℂ) s)) :=
        (isOpen_ball.sdiff isClosed_singleton).prod isOpen_ball
      have hmem : ((ball (0 : ℂ) r \ {0}) ×ˢ (ball (0 : ℂ) s)) ∈ 𝓝 (ζ, η) :=
        hopen.mem_nhds ⟨hζr, hη⟩
      have hfat : DifferentiableAt ℂ (fun p : ℂ × ℂ => f p.1 p.2) (ζ, η) :=
        hf.differentiableAt hmem
      have hpair : DifferentiableAt ℂ (fun η : ℂ => (ζ, η)) η :=
        (differentiableAt_const ζ).prodMk differentiableAt_id
      exact (hfat.comp η hpair).differentiableWithinAt
    have hd : DifferentiableOn ℂ (fun η => H ζ η) (closedBall 0 ρ) := by
      apply DifferentiableOn.mul (differentiableOn_const _)
      exact hfd.mono (closedBall_subset_ball hρs)
    exact cauchyConstant_mul_circleIntegral hd hw
  have hwS : w ∈ ball 0 s := ball_subset_ball hρs.le hw
  have hwδ : ‖w‖ < δ := by
    have h : ‖w‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
    linarith
  have hzdiff : DifferentiableOn ℂ (fun ζ => f ζ w) (ball 0 r \ {0}) := by
    intro ζ hζ
    have hopen : IsOpen ((ball (0 : ℂ) r \ {0}) ×ˢ (ball (0 : ℂ) s)) :=
      (isOpen_ball.sdiff isClosed_singleton).prod isOpen_ball
    have hmem : ((ball (0 : ℂ) r \ {0}) ×ˢ (ball (0 : ℂ) s)) ∈ 𝓝 (ζ, w) :=
      hopen.mem_nhds ⟨hζ, hwS⟩
    have hfat : DifferentiableAt ℂ (fun p : ℂ × ℂ => f p.1 p.2) (ζ, w) :=
      hf.differentiableAt hmem
    have hpair : DifferentiableAt ℂ (fun ζ : ℂ => (ζ, w)) ζ :=
      differentiableAt_id.prodMk (differentiableAt_const w)
    exact (hfat.comp ζ hpair).differentiableWithinAt
  have hAslice : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ),
      ‖f ζ w‖ ≤ C * ‖ζ‖ ^ (q - ε₀) := by
    have hsmall : ∀ᶠ ζ : ℂ in 𝓝[≠] 0, ‖ζ‖ < δ :=
      tendsto_norm_nhdsNE_zero_nhds.eventually (Iio_mem_nhds hδ)
    filter_upwards [hsmall, self_mem_nhdsWithin] with ζ hζδ hζ
    exact hbound ζ w (norm_pos_iff.mpr (by simpa using hζ)) hζδ hwδ
  obtain ⟨g, hg, hfac⟩ := exists_holomorphic_factor_on_ball_of_one_bound
    hr hzdiff hadmiss hAslice
  have houter : cauchyConstant *
      (∮ ζ in C(0, ρ), (ζ - z)⁻¹ • H ζ w) = H z w := by
    have hc := cauchyConstant_mul_circleIntegral
      (hg.mono (closedBall_subset_ball hρr)) hzρ
    have heqint : (∮ ζ in C(0, ρ), (ζ - z)⁻¹ • H ζ w) =
        ∮ ζ in C(0, ρ), (ζ - z)⁻¹ • g ζ := by
      apply circleIntegral.integral_congr hρ.le
      intro ζ hζ
      have hζnorm : ‖ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hζ
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hζr : ζ ∈ ball 0 r \ {0} :=
        ⟨(sphere_subset_closedBall hζ) |> (closedBall_subset_ball hρr), hζ0⟩
      have hH : H ζ w = g ζ := by
        dsimp [H]
        rw [hfac ζ hζr, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero n hζ0), one_mul]
      exact congrArg (fun a : ℂ => (ζ - z)⁻¹ • a) hH
    have hHz : H z w = g z := by
      have hzr : z ∈ ball 0 r \ {0} :=
        ⟨(ball_subset_ball hρr.le hzρ), hz0⟩
      dsimp [H]
      rw [hfac z hzr, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero n hz0), one_mul]
    rw [heqint, hc, hHz]
  have heval : G (z, w) = H z w :=
    doubleCauchyTransform_eq_of_scalar_formulas hρ hρ le_rfl le_rfl
      hzw hHcont hinner houter
  have hzn : z ^ n ≠ 0 := zpow_ne_zero n hz0
  calc
    f z w = (z ^ n * (z ^ n)⁻¹) * f z w := by rw [mul_inv_cancel₀ hzn, one_mul]
    _ = z ^ n * ((z ^ n)⁻¹ * f z w) := by ring
    _ = z ^ n * H z w := rfl
    _ = z ^ n * G (z, w) := by rw [heval]

end
end Mochizuki


namespace Mochizuki

noncomputable section

/-- Product growth on a twice-punctured bidisc, with the exact local
quantifiers used in the boundary lemma. -/
def PuncturedBidiscGrowth (f : ℂ → ℂ → ℂ) (q₁ q₂ : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0,
    ∀ z w, 0 < ‖z‖ → ‖z‖ < δ → 0 < ‖w‖ → ‖w‖ < δ →
      ‖f z w‖ ≤ C * ‖z‖ ^ (q₁ - ε) * ‖w‖ ^ (q₂ - ε)

/-- Removable factorization on a twice-punctured bidisc. The quotient is
jointly holomorphic on a full bidisc around `(0,0)`. -/
theorem exists_joint_factor_punctured_bidisc {f : ℂ → ℂ → ℂ}
    {r s q₁ q₂ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2)
      ((ball 0 r \ {0}) ×ˢ (ball 0 s \ {0})))
    (hA : PuncturedBidiscGrowth f q₁ q₂) :
    ∃ ρ > 0, ∃ g : ℂ × ℂ → ℂ,
      DifferentiableOn ℂ g ((ball 0 ρ) ×ˢ (ball 0 ρ)) ∧
      ∀ z ∈ ball 0 ρ \ {0}, ∀ w ∈ ball 0 ρ \ {0},
        f z w = z ^ (⌈q₁⌉ : ℤ) * w ^ (⌈q₂⌉ : ℤ) * g (z, w) := by
  let ε₁ : ℝ := (q₁ - (⌈q₁⌉ : ℝ) + 1) / 2
  let ε₂ : ℝ := (q₂ - (⌈q₂⌉ : ℝ) + 1) / 2
  have hceil₁ : (⌈q₁⌉ : ℝ) - 1 < q₁ ∧ q₁ ≤ (⌈q₁⌉ : ℝ) := Int.ceil_eq_iff.mp rfl
  have hceil₂ : (⌈q₂⌉ : ℝ) - 1 < q₂ ∧ q₂ ≤ (⌈q₂⌉ : ℝ) := Int.ceil_eq_iff.mp rfl
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; linarith [hceil₁.1]
  have hε₂ : 0 < ε₂ := by dsimp [ε₂]; linarith [hceil₂.1]
  have hadmiss₁ : -1 < q₁ - (⌈q₁⌉ : ℝ) - ε₁ := by dsimp [ε₁]; linarith
  have hadmiss₂ : -1 < q₂ - (⌈q₂⌉ : ℝ) - ε₂ := by dsimp [ε₂]; linarith
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hbound₁⟩ := hA ε₁ hε₁
  obtain ⟨C₂, hC₂, δ₂, hδ₂, hbound₂⟩ := hA ε₂ hε₂
  let ρ : ℝ := min (min r s) (min δ₁ δ₂) / 2
  have hρ : 0 < ρ := half_pos (lt_min (lt_min hr hs) (lt_min hδ₁ hδ₂))
  have hρr : ρ < r := by
    dsimp [ρ]
    have h := (min_le_left (min r s) (min δ₁ δ₂)).trans (min_le_left r s)
    linarith
  have hρs : ρ < s := by
    dsimp [ρ]
    have h := (min_le_left (min r s) (min δ₁ δ₂)).trans (min_le_right r s)
    linarith
  have hρδ₁ : ρ < δ₁ := by
    dsimp [ρ]
    have h := (min_le_right (min r s) (min δ₁ δ₂)).trans (min_le_left δ₁ δ₂)
    linarith
  have hρδ₂ : ρ < δ₂ := by
    dsimp [ρ]
    have h := (min_le_right (min r s) (min δ₁ δ₂)).trans (min_le_right δ₁ δ₂)
    linarith
  let n : ℤ := ⌈q₁⌉
  let m : ℤ := ⌈q₂⌉
  let H : ℂ → ℂ → ℂ := fun ζ η => (ζ ^ n)⁻¹ * (η ^ m)⁻¹ * f ζ η
  have hsphere : (sphere (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) ρ) ⊆
      (ball (0 : ℂ) r \ {0}) ×ˢ (ball (0 : ℂ) s \ {0}) := by
    rintro ⟨ζ, η⟩ ⟨hζ, hη⟩
    have hζnorm : ‖ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hζ
    have hηnorm : ‖η‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hη
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hη0 : η ≠ 0 := norm_pos_iff.mp (by linarith)
    exact ⟨⟨(sphere_subset_closedBall hζ) |> (closedBall_subset_ball hρr), hζ0⟩,
      ⟨(sphere_subset_closedBall hη) |> (closedBall_subset_ball hρs), hη0⟩⟩
  have hHcont : ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2)
      ((sphere (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) ρ)) := by
    have hfcont : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2)
        ((sphere (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) ρ)) := hf.continuousOn.mono hsphere
    have hzpow : ContinuousOn (fun p : ℂ × ℂ => (p.1 ^ n)⁻¹ * (p.2 ^ m)⁻¹)
        ((sphere (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) ρ)) := by
      apply ContinuousOn.mul
      · apply ContinuousOn.inv₀
        · refine continuousOn_fst.zpow₀ n ?_
          intro p hp
          left
          have hnorm : ‖p.1‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hp.1
          exact norm_pos_iff.mp (by linarith)
        · intro p hp
          apply zpow_ne_zero
          have hnorm : ‖p.1‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hp.1
          exact norm_pos_iff.mp (by linarith)
      · apply ContinuousOn.inv₀
        · refine continuousOn_snd.zpow₀ m ?_
          intro p hp
          left
          have hnorm : ‖p.2‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hp.2
          exact norm_pos_iff.mp (by linarith)
        · intro p hp
          apply zpow_ne_zero
          have hnorm : ‖p.2‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hp.2
          exact norm_pos_iff.mp (by linarith)
    change ContinuousOn ((fun p : ℂ × ℂ => (p.1 ^ n)⁻¹ * (p.2 ^ m)⁻¹) *
      (fun p => f p.1 p.2)) ((sphere (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) ρ))
    exact hzpow.mul hfcont
  let G : ℂ × ℂ → ℂ := doubleCauchyTransform ρ ρ H
  have hG : DifferentiableOn ℂ G ((ball 0 ρ) ×ˢ (ball 0 ρ)) :=
    differentiableOn_doubleCauchyTransform hρ hρ le_rfl le_rfl hHcont
  refine ⟨ρ, hρ, G, hG, ?_⟩
  intro z hz w hw
  have hzρ : z ∈ ball 0 ρ := hz.1
  have hwρ : w ∈ ball 0 ρ := hw.1
  have hz0 : z ≠ 0 := hz.2
  have hw0 : w ≠ 0 := hw.2
  have hzw : (z, w) ∈ (ball 0 ρ) ×ˢ (ball 0 ρ) := ⟨hzρ, hwρ⟩
  have hinner : ∀ ζ ∈ sphere (0 : ℂ) ρ,
      cauchyConstant * (∮ η in C(0, ρ), (η - w)⁻¹ • H ζ η) = H ζ w := by
    intro ζ hζ
    have hζnorm : ‖ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hζδ₂ : ‖ζ‖ < δ₂ := by linarith
    have hζr : ζ ∈ ball 0 r \ {0} :=
      ⟨(sphere_subset_closedBall hζ) |> (closedBall_subset_ball hρr), hζ0⟩
    have hfd : DifferentiableOn ℂ (fun η => f ζ η) (ball 0 s \ {0}) := by
      intro η hη
      have hopen : IsOpen ((ball (0 : ℂ) r \ {0}) ×ˢ (ball (0 : ℂ) s \ {0})) :=
        (isOpen_ball.sdiff isClosed_singleton).prod (isOpen_ball.sdiff isClosed_singleton)
      have hmem : ((ball (0 : ℂ) r \ {0}) ×ˢ (ball (0 : ℂ) s \ {0})) ∈ 𝓝 (ζ, η) :=
        hopen.mem_nhds ⟨hζr, hη⟩
      have hfat : DifferentiableAt ℂ (fun p : ℂ × ℂ => f p.1 p.2) (ζ, η) :=
        hf.differentiableAt hmem
      have hpair : DifferentiableAt ℂ (fun η : ℂ => (ζ, η)) η :=
        (differentiableAt_const ζ).prodMk differentiableAt_id
      exact (hfat.comp η hpair).differentiableWithinAt
    have hAslice : ∀ᶠ η in 𝓝[≠] (0 : ℂ),
        ‖f ζ η‖ ≤ (C₂ * ‖ζ‖ ^ (q₁ - ε₂)) * ‖η‖ ^ (q₂ - ε₂) := by
      have hsmall : ∀ᶠ η : ℂ in 𝓝[≠] 0, ‖η‖ < δ₂ :=
        tendsto_norm_nhdsNE_zero_nhds.eventually (Iio_mem_nhds hδ₂)
      filter_upwards [hsmall, self_mem_nhdsWithin] with η hηδ hη
      have hη0 : 0 < ‖η‖ := norm_pos_iff.mpr (by simpa using hη)
      have hζpos : 0 < ‖ζ‖ := by linarith
      have hb := hbound₂ ζ η hζpos hζδ₂ hη0 hηδ
      simpa only [mul_assoc] using hb
    obtain ⟨g, hg, hfac⟩ := exists_holomorphic_factor_on_ball_of_one_bound
      hs hfd hadmiss₂ hAslice
    let g' : ℂ → ℂ := fun η => (ζ ^ n)⁻¹ * g η
    have hg' : DifferentiableOn ℂ g' (closedBall 0 ρ) :=
      (differentiableOn_const _).mul (hg.mono (closedBall_subset_ball hρs))
    have hc := cauchyConstant_mul_circleIntegral hg' hwρ
    have heqint : (∮ η in C(0, ρ), (η - w)⁻¹ • H ζ η) =
        ∮ η in C(0, ρ), (η - w)⁻¹ • g' η := by
      apply circleIntegral.integral_congr hρ.le
      intro η hη
      have hηnorm : ‖η‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hη
      have hη0 : η ≠ 0 := norm_pos_iff.mp (by linarith)
      have hηs : η ∈ ball 0 s \ {0} :=
        ⟨(sphere_subset_closedBall hη) |> (closedBall_subset_ball hρs), hη0⟩
      have hH : H ζ η = g' η := by
        dsimp [H, g']
        rw [hfac η hηs]
        calc
          (ζ ^ n)⁻¹ * (η ^ m)⁻¹ * (η ^ m * g η) =
              (ζ ^ n)⁻¹ * (((η ^ m)⁻¹ * η ^ m) * g η) := by ring
          _ = (ζ ^ n)⁻¹ * g η := by rw [inv_mul_cancel₀ (zpow_ne_zero m hη0), one_mul]
      exact congrArg (fun a : ℂ => (η - w)⁻¹ • a) hH
    have hHw : H ζ w = g' w := by
      have hws : w ∈ ball 0 s \ {0} := ⟨ball_subset_ball hρs.le hwρ, hw0⟩
      dsimp [H, g']
      rw [hfac w hws]
      calc
        (ζ ^ n)⁻¹ * (w ^ m)⁻¹ * (w ^ m * g w) =
            (ζ ^ n)⁻¹ * (((w ^ m)⁻¹ * w ^ m) * g w) := by ring
        _ = (ζ ^ n)⁻¹ * g w := by rw [inv_mul_cancel₀ (zpow_ne_zero m hw0), one_mul]
    rw [heqint, hc, hHw]
  have hwS : w ∈ ball 0 s \ {0} := ⟨ball_subset_ball hρs.le hwρ, hw0⟩
  have hwδ₁ : ‖w‖ < δ₁ := by
    have h : ‖w‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hwρ
    linarith
  have hzdiff : DifferentiableOn ℂ (fun ζ => f ζ w) (ball 0 r \ {0}) := by
    intro ζ hζ
    have hopen : IsOpen ((ball (0 : ℂ) r \ {0}) ×ˢ (ball (0 : ℂ) s \ {0})) :=
      (isOpen_ball.sdiff isClosed_singleton).prod (isOpen_ball.sdiff isClosed_singleton)
    have hmem : ((ball (0 : ℂ) r \ {0}) ×ˢ (ball (0 : ℂ) s \ {0})) ∈ 𝓝 (ζ, w) :=
      hopen.mem_nhds ⟨hζ, hwS⟩
    have hfat : DifferentiableAt ℂ (fun p : ℂ × ℂ => f p.1 p.2) (ζ, w) :=
      hf.differentiableAt hmem
    have hpair : DifferentiableAt ℂ (fun ζ : ℂ => (ζ, w)) ζ :=
      differentiableAt_id.prodMk (differentiableAt_const w)
    exact (hfat.comp ζ hpair).differentiableWithinAt
  have hAslice : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ),
      ‖f ζ w‖ ≤ (C₁ * ‖w‖ ^ (q₂ - ε₁)) * ‖ζ‖ ^ (q₁ - ε₁) := by
    have hsmall : ∀ᶠ ζ : ℂ in 𝓝[≠] 0, ‖ζ‖ < δ₁ :=
      tendsto_norm_nhdsNE_zero_nhds.eventually (Iio_mem_nhds hδ₁)
    filter_upwards [hsmall, self_mem_nhdsWithin] with ζ hζδ hζ
    have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.mpr (by simpa using hζ)
    have hb := hbound₁ ζ w hζ0 hζδ (norm_pos_iff.mpr hw0) hwδ₁
    calc
      ‖f ζ w‖ ≤ C₁ * ‖ζ‖ ^ (q₁ - ε₁) * ‖w‖ ^ (q₂ - ε₁) := hb
      _ = (C₁ * ‖w‖ ^ (q₂ - ε₁)) * ‖ζ‖ ^ (q₁ - ε₁) := by ring
  obtain ⟨g, hg, hfac⟩ := exists_holomorphic_factor_on_ball_of_one_bound
    hr hzdiff hadmiss₁ hAslice
  let g' : ℂ → ℂ := fun ζ => (w ^ m)⁻¹ * g ζ
  have houter : cauchyConstant *
      (∮ ζ in C(0, ρ), (ζ - z)⁻¹ • H ζ w) = H z w := by
    have hg' : DifferentiableOn ℂ g' (closedBall 0 ρ) :=
      (differentiableOn_const _).mul (hg.mono (closedBall_subset_ball hρr))
    have hc := cauchyConstant_mul_circleIntegral hg' hzρ
    have heqint : (∮ ζ in C(0, ρ), (ζ - z)⁻¹ • H ζ w) =
        ∮ ζ in C(0, ρ), (ζ - z)⁻¹ • g' ζ := by
      apply circleIntegral.integral_congr hρ.le
      intro ζ hζ
      have hζnorm : ‖ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hζ
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hζr : ζ ∈ ball 0 r \ {0} :=
        ⟨(sphere_subset_closedBall hζ) |> (closedBall_subset_ball hρr), hζ0⟩
      have hH : H ζ w = g' ζ := by
        dsimp [H, g']
        rw [hfac ζ hζr]
        calc
          (ζ ^ n)⁻¹ * (w ^ m)⁻¹ * (ζ ^ n * g ζ) =
              (w ^ m)⁻¹ * (((ζ ^ n)⁻¹ * ζ ^ n) * g ζ) := by ring
          _ = (w ^ m)⁻¹ * g ζ := by rw [inv_mul_cancel₀ (zpow_ne_zero n hζ0), one_mul]
      exact congrArg (fun a : ℂ => (ζ - z)⁻¹ • a) hH
    have hHz : H z w = g' z := by
      have hzr : z ∈ ball 0 r \ {0} := ⟨ball_subset_ball hρr.le hzρ, hz0⟩
      dsimp [H, g']
      rw [hfac z hzr]
      calc
        (z ^ n)⁻¹ * (w ^ m)⁻¹ * (z ^ n * g z) =
            (w ^ m)⁻¹ * (((z ^ n)⁻¹ * z ^ n) * g z) := by ring
        _ = (w ^ m)⁻¹ * g z := by rw [inv_mul_cancel₀ (zpow_ne_zero n hz0), one_mul]
    rw [heqint, hc, hHz]
  have heval : G (z, w) = H z w :=
    doubleCauchyTransform_eq_of_scalar_formulas hρ hρ le_rfl le_rfl
      hzw hHcont hinner houter
  have hzn : z ^ n ≠ 0 := zpow_ne_zero n hz0
  have hwm : w ^ m ≠ 0 := zpow_ne_zero m hw0
  calc
    f z w = (z ^ n * (z ^ n)⁻¹) * ((w ^ m * (w ^ m)⁻¹) * f z w) := by
      rw [mul_inv_cancel₀ hzn, mul_inv_cancel₀ hwm]
      simp
    _ = z ^ n * w ^ m * ((z ^ n)⁻¹ * (w ^ m)⁻¹ * f z w) := by ring
    _ = z ^ n * w ^ m * H z w := rfl
    _ = z ^ n * w ^ m * G (z, w) := by rw [heval]

end
end Mochizuki
