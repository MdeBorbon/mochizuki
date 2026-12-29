module

public import Mochizuki.Parabolic.SurfaceEnergy
public import Mochizuki.Parabolic.MeasureEnergy

/-!
Assembly of the pointwise primitive-curvature energy identity with the
measure-theoretic zero-energy lemma: a continuous finite-dimensional family of
primitive unitary curvature forms whose squared pointwise norm has zero
integral on an open set vanishes there.
-/

@[expose] public section

namespace Mochizuki

open MeasureTheory

/-- The pointwise energy density `|F|²` of a family of primitive unitary
forms. -/
def energyDensity {r : ℕ} {X : Type*} (κ : X → PrimitiveUnitaryForm r) (x : X) : ℝ :=
  pointwiseNormSq (κ x).F

/-- If a continuous family of primitive unitary forms on an open set has
integrable nonnegative energy density with zero integral against a measure
positive on nonempty open sets, then every curvature form vanishes pointwise. -/
theorem primitiveForm_eq_zero_of_integral_energy_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsOpenPosMeasure (volume : Measure E)]
    {r : ℕ} {U : Set E} (hU : IsOpen U)
    (κ : E → PrimitiveUnitaryForm r)
    (hcont : ContinuousOn (energyDensity κ) U)
    (hint : IntegrableOn (energyDensity κ) U volume)
    (hzero : ∫ x in U, energyDensity κ x ∂volume = 0) :
    ∀ x ∈ U, ∀ i j : Fin 4, (κ x).F i j = 0 := by
  have hvan : ∀ x ∈ U, energyDensity κ x = 0 :=
    continuousOn_eq_zero_of_setIntegral_eq_zero hU hcont
      (fun x _ => (κ x).pointwiseNormSq_nonneg) hint hzero
  intro x hx
  exact (κ x).pointwiseNormSq_eq_zero_iff.mp (hvan x hx)

/-- On a zero-energy locus, the top-form trace density also vanishes. -/
theorem primitiveForm_traceTopCoeff_eq_zero_of_integral_energy_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsOpenPosMeasure (volume : Measure E)]
    {r : ℕ} {U : Set E} (hU : IsOpen U)
    (κ : E → PrimitiveUnitaryForm r)
    (hcont : ContinuousOn (energyDensity κ) U)
    (hint : IntegrableOn (energyDensity κ) U volume)
    (hzero : ∫ x in U, energyDensity κ x ∂volume = 0) :
    ∀ x ∈ U, traceTopCoeff (κ x).F = 0 := by
  intro x hx
  exact (κ x).traceTopCoeff_eq_zero_iff.mpr
    (primitiveForm_eq_zero_of_integral_energy_eq_zero hU κ hcont hint hzero x hx)

end Mochizuki
