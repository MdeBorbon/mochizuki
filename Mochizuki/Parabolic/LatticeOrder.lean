module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith

/-!
One-coordinate order arithmetic in a unitary eigenframe. The analytic
claim that growth sheaves have these orders is a separate theorem.
-/

@[expose] public section

namespace Mochizuki

noncomputable section

/-- Least integral exponent k with |z|^(k − α) of growth at most |z|^(−b). -/
def latticeOrder (α b : ℝ) : ℤ := ⌈α - b⌉

theorem latticeOrder_le_iff (α b : ℝ) (k : ℤ) :
    latticeOrder α b ≤ k ↔ α - b ≤ (k : ℝ) := Int.ceil_le

theorem latticeOrder_period (α b : ℝ) :
    latticeOrder α (b + 1) = latticeOrder α b - 1 := by
  unfold latticeOrder
  rw [← sub_sub, Int.ceil_sub_one]

theorem shiftedResidue_mem (α b : ℝ) :
    α - (latticeOrder α b : ℝ) ∈ Set.Ioc (b - 1) b := by
  have he : ⌈α - b⌉ = latticeOrder α b := rfl
  obtain ⟨h₁, h₂⟩ := Int.ceil_eq_iff.mp he
  exact ⟨by linarith, by linarith⟩

theorem latticeOrder_zero_iff (α c : ℝ) :
    latticeOrder α c = 0 ↔ α ∈ Set.Ioc (c - 1) c := by
  rw [latticeOrder, Int.ceil_eq_iff, Int.cast_zero, Set.mem_Ioc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Intersect the growth lattice with the fixed holomorphic bundle.
At α = 0 and t = 1 this intersection is essential. -/
theorem fixedOrder {α t : ℝ} (ha : α < 1) (ht : 0 ≤ t) :
    max 0 (latticeOrder α t) = if α ≤ t then 0 else 1 := by
  split
  next h =>
      apply max_eq_left
      rw [latticeOrder_le_iff, Int.cast_zero]
      exact sub_nonpos.mpr h
  next h =>
      have he : latticeOrder α t = 1 := by
        rw [latticeOrder, Int.ceil_eq_iff, Int.cast_one]
        constructor <;> linarith
      rw [he, max_eq_right zero_le_one]

end
end Mochizuki
