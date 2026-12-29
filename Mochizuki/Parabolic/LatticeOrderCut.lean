module

public import Mochizuki.Parabolic.LatticeOrder
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.NormNum

/-!
Finite weight spectra normalized by the lattice order.  The normalization is
the real representative in the half-open cut `(c - 1, c]`; boundedness alone
is not used as a finiteness argument.
-/

@[expose] public section

namespace Mochizuki

noncomputable section

/-- The representative of a real weight in the cut `(c - 1, c]`. -/
def cutWeight (c a : ℝ) : ℝ := a - (latticeOrder a c : ℝ)

theorem cutWeight_mem_Ioc (c a : ℝ) :
    cutWeight c a ∈ Set.Ioc (c - 1) c := by
  exact shiftedResidue_mem a c

theorem cutWeight_eq_self_of_mem_Ioc {c a : ℝ}
    (ha : a ∈ Set.Ioc (c - 1) c) : cutWeight c a = a := by
  rw [cutWeight, (latticeOrder_zero_iff a c).mpr ha]
  simp

theorem cutWeight_idempotent (c a : ℝ) :
    cutWeight c (cutWeight c a) = cutWeight c a := by
  exact cutWeight_eq_self_of_mem_Ioc (cutWeight_mem_Ioc c a)

/-- Moving the cut by one moves the normalized representative by one. -/
theorem cutWeight_add_one (c a : ℝ) :
    cutWeight (c + 1) a = cutWeight c a + 1 := by
  unfold cutWeight
  rw [latticeOrder_period]
  push_cast
  ring

/-- The finite normalized weight spectrum. -/
def cutSpectrum (W : Finset ℝ) (c : ℝ) : Finset ℝ :=
  W.image (cutWeight c)

theorem mem_cutSpectrum {W : Finset ℝ} {c a : ℝ} :
    a ∈ cutSpectrum W c ↔ ∃ w ∈ W, cutWeight c w = a := by
  simp [cutSpectrum]

theorem mem_Ioc_of_mem_cutSpectrum {W : Finset ℝ} {c a : ℝ}
    (ha : a ∈ cutSpectrum W c) : a ∈ Set.Ioc (c - 1) c := by
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
  exact cutWeight_mem_Ioc c w

theorem cutSpectrum_card_le (W : Finset ℝ) (c : ℝ) :
    (cutSpectrum W c).card ≤ W.card := by
  exact Finset.card_image_le

/-- Normalizing an already normalized finite spectrum changes nothing. -/
theorem cutSpectrum_idempotent (W : Finset ℝ) (c : ℝ) :
    cutSpectrum (cutSpectrum W c) c = cutSpectrum W c := by
  unfold cutSpectrum
  rw [Finset.image_image]
  have hfun : cutWeight c ∘ cutWeight c = cutWeight c := by
    funext a
    exact cutWeight_idempotent c a
  rw [hfun]

/-- Normalization preserves the two distinct representatives `0` and `1/4`;
the input weight `5/4` is identified with `1/4`. -/
theorem cutSpectrum_normalizes_real_weights :
    cutSpectrum ({0, 1 / 4, 5 / 4} : Finset ℝ) (1 / 2) = {0, 1 / 4} := by
  norm_num [cutSpectrum, cutWeight, latticeOrder, Int.ceil_eq_iff]

/-- The excluded lower endpoint and included upper endpoint have the same
representative; they are not counted as two different normalized weights. -/
theorem cutSpectrum_identifies_cut_endpoints :
    cutSpectrum ({-1 / 2, 1 / 2} : Finset ℝ) (1 / 2) = {1 / 2} := by
  norm_num [cutSpectrum, cutWeight, latticeOrder, Int.ceil_eq_iff]

end
end Mochizuki
