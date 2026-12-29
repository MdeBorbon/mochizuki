module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

/-!
Zero-energy rigidity for a continuous nonnegative function on an open set:
if its integral against a positive-on-open-sets measure vanishes and the
function is integrable there, then it vanishes at every point of the open set.
This is the measure-theoretic step of Plan F.
-/

@[expose] public section

namespace Mochizuki

open MeasureTheory Filter Topology

/-- If `f ≥ 0` is continuous on an open set `U`, integrable on `U`, and its
integral over `U` against a measure positive on nonempty open sets is zero,
then `f` is pointwise zero on `U`. -/
theorem continuousOn_eq_zero_of_setIntegral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsOpenPosMeasure (volume : Measure E)]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hcont : ContinuousOn f U) (hnonneg : ∀ x ∈ U, 0 ≤ f x)
    (hint : IntegrableOn f U volume) (hzero : ∫ x in U, f x ∂volume = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hUmeas : MeasurableSet U := hU.measurableSet
  have hnonneg_ae : ∀ᵐ x ∂(volume.restrict U), 0 ≤ f x := by
    rw [ae_restrict_iff' hUmeas]
    exact Eventually.of_forall (fun x hx => hnonneg x hx)
  have hae : f =ᵐ[volume.restrict U] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg_ae hint).mp hzero
  have hnull : volume (U ∩ {x | f x ≠ 0}) = 0 := by
    have h := (ae_iff.mp hae)
    rw [Measure.restrict_apply' hUmeas] at h
    simpa only [Set.inter_comm, Pi.zero_apply, ne_eq] using h
  intro x hx
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hnonneg x hx) (Ne.symm hne)
  have hcont_at : ContinuousWithinAt f U x := hcont x hx
  have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hx
  have hc : ContinuousAt f x := hcont_at.continuousAt hU_nhds
  have hev : ∀ᶠ y in 𝓝 x, f x / 2 < f y :=
    hc.eventually (Ioi_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  obtain ⟨δ, hδ, hballU⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let ρ : ℝ := min ε δ
  have hρpos : 0 < ρ := lt_min hε hδ
  have hsub : Metric.ball x ρ ⊆ U ∩ {y | f y ≠ 0} := by
    intro y hy
    have hdist : dist y x < ρ := by simpa [Metric.mem_ball] using hy
    refine ⟨hballU (lt_of_lt_of_le hdist (min_le_right _ _)), ?_⟩
    have hyval := hball (lt_of_lt_of_le hdist (min_le_left _ _))
    exact ne_of_gt (lt_trans (half_pos hpos) hyval)
  have hposvol : 0 < volume (Metric.ball x ρ) :=
    IsOpen.measure_pos volume Metric.isOpen_ball ⟨x, Metric.mem_ball_self hρpos⟩
  have hle : volume (Metric.ball x ρ) ≤ volume (U ∩ {y | f y ≠ 0}) :=
    measure_mono hsub
  rw [hnull] at hle
  exact (lt_irrefl (0 : ENNReal)) (lt_of_lt_of_le hposvol hle)

end Mochizuki
