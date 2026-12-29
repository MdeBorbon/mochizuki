module

public import Mochizuki.Parabolic.SurfaceEnergyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Conditional Plan F assembly: assuming the Chern–Weil/energy identity
`-8π² ∫_X B = ∫_U |F|² dV` as an explicit parameter, the nonnegativity of the
energy integral gives the parabolic Bogomolov–Gieseker inequality `∫ B ≤ 0`,
and equality forces the curvature to vanish pointwise. The Chern–Weil identity
itself is *not* proved here; the theorems are named `..._of_chernWeil` and are
clearly conditional on it.
-/

@[expose] public section

namespace Mochizuki

open MeasureTheory

/-- Assuming the surface Chern–Weil energy identity, the energy integral's
nonnegativity implies the parabolic Bogomolov–Gieseker inequality `B ≤ 0`. -/
theorem parabolicBG_nonpos_of_chernWeil
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsOpenPosMeasure (volume : Measure E)]
    {r : ℕ} {U : Set E}
    (κ : E → PrimitiveUnitaryForm r)
    (Bvalue : ℝ)
    (hWeil : -8 * Real.pi ^ 2 * Bvalue =
      ∫ x in U, energyDensity κ x ∂volume) :
    Bvalue ≤ 0 := by
  have hnonneg : 0 ≤ ∫ x in U, energyDensity κ x ∂volume :=
    integral_nonneg (fun x => (κ x).pointwiseNormSq_nonneg)
  have hpi : 0 < 8 * Real.pi ^ 2 := by positivity
  rw [← hWeil] at hnonneg
  nlinarith

/-- Assuming the Chern–Weil energy identity, vanishing of `∫ B` forces the
primitive curvature form to vanish pointwise wherever the energy density is
continuous and integrable. -/
theorem surfaceCurvature_zero_of_chernWeil_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsOpenPosMeasure (volume : Measure E)]
    {r : ℕ} {U : Set E} (hU : IsOpen U)
    (κ : E → PrimitiveUnitaryForm r)
    (Bvalue : ℝ)
    (hcont : ContinuousOn (energyDensity κ) U)
    (hint : IntegrableOn (energyDensity κ) U volume)
    (hWeil : -8 * Real.pi ^ 2 * Bvalue =
      ∫ x in U, energyDensity κ x ∂volume)
    (hB : Bvalue = 0) :
    ∀ x ∈ U, ∀ i j : Fin 4, (κ x).F i j = 0 := by
  have hzero : ∫ x in U, energyDensity κ x ∂volume = 0 := by
    rw [← hWeil, hB]
    simp
  exact primitiveForm_eq_zero_of_integral_energy_eq_zero hU κ hcont hint hzero

end Mochizuki
