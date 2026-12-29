module

import Mochizuki

open Mochizuki

example : latticeOrder 0 1 = -1 := by
  rw [show (1 : ℝ) = 0 + 1 from (zero_add _).symm, latticeOrder_period 0 0, (latticeOrder_zero_iff 0 0).mpr (by constructor <;> norm_num)]
  norm_num

example : max 0 (latticeOrder 0 1) = 0 := by
  rw [fixedOrder zero_lt_one zero_le_one, ite_eq_left zero_le_one]

#print axioms Mochizuki.TwoStepResidue.hyperplane
#print axioms Mochizuki.TwoStepResidue.quadratic
#print axioms Mochizuki.shiftedResidue_mem
#print axioms Mochizuki.fixedOrder
#print axioms Mochizuki.Flag.hyperplane_residue
