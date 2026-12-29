module

public import Mochizuki.Parabolic.CartierDivisor
public import Mochizuki.Parabolic.ProjectiveLineBundle
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
Cartier divisor line bundles on the two-chart projective line.

A two-chart Cartier divisor on the projective line is recorded by holomorphic
local equations `eq0` and `eq1` on the two affine charts and a nowhere-zero
holomorphic unit `unit` on the overlap `w ≠ 0` with
`eq0 (w⁻¹) = unit w * eq1 w`.  Its local section representatives `(s0, s1)` are
entire functions satisfying `s1 w = (unit w)⁻¹ * s0 (w⁻¹)` on the overlap.

For the effective divisor `m · {0}` (`m : ℕ`), one takes `eq0 z = z^m`,
`eq1 = 1` and `unit w = (w⁻¹)^m`; the section submodule is then exactly
`projLineSections (m : ℤ)` from `ProjectiveLineBundle`.  This is the concrete
Cartier-divisor identification for the projective-line section model.
-/

@[expose] public section

namespace Mochizuki

noncomputable section

/-- Two-chart Cartier divisor data on the projective line with overlap
`w ≠ 0` and coordinate change `z = w⁻¹`. -/
structure ProjectiveLineCartierData where
  eq0 : ℂ → ℂ
  eq1 : ℂ → ℂ
  holo_eq0 : Differentiable ℂ eq0
  holo_eq1 : Differentiable ℂ eq1
  unit : ℂ → ℂ
  holo_unit : DifferentiableOn ℂ unit {w : ℂ | w ≠ 0}
  unit_ne : ∀ w : ℂ, w ≠ 0 → unit w ≠ 0
  relation : ∀ w : ℂ, w ≠ 0 → eq0 w⁻¹ = unit w * eq1 w

namespace ProjectiveLineCartierData

variable (D : ProjectiveLineCartierData)

/-- Reciprocal of the Cartier unit on the projective-line overlap. -/
def unitInv : ℂ → ℂ := fun w => (D.unit w)⁻¹

theorem holo_unitInv : DifferentiableOn ℂ D.unitInv {w : ℂ | w ≠ 0} := by
  change DifferentiableOn ℂ (fun w : ℂ => (D.unit w)⁻¹) {w : ℂ | w ≠ 0}
  exact D.holo_unit.inv D.unit_ne

theorem unitInv_ne {w : ℂ} (hw : w ≠ 0) : D.unitInv w ≠ 0 :=
  inv_ne_zero (D.unit_ne w hw)

/-- Global section module of the projective-line Cartier line bundle `O(D)`. -/
def projCartierSections : Submodule ℂ ((ℂ → ℂ) × (ℂ → ℂ)) where
  carrier := {p | Differentiable ℂ p.1 ∧ Differentiable ℂ p.2 ∧
    ∀ w : ℂ, w ≠ 0 → p.2 w = (D.unit w)⁻¹ * p.1 w⁻¹}
  add_mem' := by
    rintro p q ⟨hp0, hp1, hpq⟩ ⟨hq0, hq1, hqq⟩
    refine ⟨hp0.add hq0, hp1.add hq1, ?_⟩
    intro w hw
    have hp := hpq w hw
    have hq := hqq w hw
    change (p.2 + q.2) w = (D.unit w)⁻¹ * (p.1 + q.1) w⁻¹
    rw [Pi.add_apply, Pi.add_apply, hp, hq, mul_add]
  zero_mem' := by
    refine ⟨differentiable_const 0, differentiable_const 0, ?_⟩
    intro w hw
    change (0 : ℂ) = (D.unit w)⁻¹ * 0
    simp
  smul_mem' := by
    rintro c p ⟨hp0, hp1, hpq⟩
    refine ⟨?_, ?_, ?_⟩
    · change Differentiable ℂ (fun y => c * p.1 y)
      exact hp0.const_mul c
    · change Differentiable ℂ (fun y => c * p.2 y)
      exact hp1.const_mul c
    · intro w hw
      have hp := hpq w hw
      change (c • p.2) w = (D.unit w)⁻¹ * (c • p.1) w⁻¹
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hp]
      ring

/-- The defining overlap relation for a projective-line Cartier section. -/
theorem projCartierSections_apply (p : D.projCartierSections) {w : ℂ} (hw : w ≠ 0) :
    p.1.2 w = (D.unit w)⁻¹ * p.1.1 w⁻¹ := by
  exact p.2.2.2 w hw

end ProjectiveLineCartierData

/-- Cartier data for the effective divisor `m · {0}` on the projective line:
local equation `z^m` on chart 0 and `1` on chart 1, with transition unit
`(w⁻¹)^m` on the overlap. -/
noncomputable def originProjectiveLineCartierData (m : ℕ) :
    ProjectiveLineCartierData where
  eq0 := fun z : ℂ => z ^ m
  eq1 := fun _ : ℂ => (1 : ℂ)
  holo_eq0 := differentiable_pow m
  holo_eq1 := differentiable_const 1
  unit := fun w : ℂ => (w⁻¹) ^ m
  holo_unit := by
    have h : DifferentiableOn ℂ (fun w : ℂ => w⁻¹) {w : ℂ | w ≠ 0} :=
      differentiableOn_inv
    have hp : DifferentiableOn ℂ (fun w : ℂ => (w⁻¹) ^ m) {w : ℂ | w ≠ 0} :=
      h.pow m
    simpa using hp
  unit_ne := by
    intro w hw
    exact pow_ne_zero m (inv_ne_zero hw)
  relation := by
    intro w hw
    simp

/-- The Cartier line bundle of the divisor `m · {0}` on the projective line
agrees with the existing `O(m)` section model `projLineSections`. -/
theorem projLineSections_natCast_eq_cartier (m : ℕ) :
    projLineSections (m : ℤ) =
      (originProjectiveLineCartierData m).projCartierSections := by
  ext p
  constructor
  · intro hp
    change Differentiable ℂ p.1 ∧ Differentiable ℂ p.2 ∧
      projLineOverlapRelation (m : ℤ) p.1 p.2 at hp
    rcases hp with ⟨hp0, hp1, hpq⟩
    refine ⟨hp0, hp1, ?_⟩
    intro w hw
    change p.2 w = (((w⁻¹) ^ m)⁻¹) * p.1 w⁻¹
    have hrel := hpq w hw
    rw [hrel, zpow_natCast]
    have hinv : ((w⁻¹) ^ m)⁻¹ = w ^ m := by
      rw [inv_pow, inv_inv]
    rw [hinv]
  · intro hp
    change Differentiable ℂ p.1 ∧ Differentiable ℂ p.2 ∧
      (∀ w : ℂ, w ≠ 0 → p.2 w = (((w⁻¹) ^ m)⁻¹) * p.1 w⁻¹) at hp
    rcases hp with ⟨hp0, hp1, hpq⟩
    refine ⟨hp0, hp1, ?_⟩
    intro w hw
    have hrel := hpq w hw
    rw [hrel, zpow_natCast]
    have hinv : ((w⁻¹) ^ m)⁻¹ = w ^ m := by
      rw [inv_pow, inv_inv]
    rw [hinv]

/-- The degree-one specialization: the Cartier divisor `{0}` gives the
projective-line `O(1)` section model. -/
theorem projLineSections_one_eq_originCartier :
    projLineSections 1 = (originProjectiveLineCartierData 1).projCartierSections :=
  projLineSections_natCast_eq_cartier 1

/-- Every monomial global section of `O(m)` is a Cartier section for the
effective divisor `m · {0}`. -/
theorem projLineMonomialSection_mem_cartier (m : ℕ) (j : Fin (m + 1)) :
    (projLineMonomialSection m j).1 ∈
      (originProjectiveLineCartierData m).projCartierSections := by
  rw [← projLineSections_natCast_eq_cartier]
  exact (projLineMonomialSection m j).2

/-- The nonzero constant section of `O(1)` is a nonzero section of the Cartier
line bundle of `{0}`. -/
theorem projLineLinearSection_mem_originCartier (a b : ℂ) :
    (projLineLinearSectionMap (a, b)).1 ∈
      (originProjectiveLineCartierData 1).projCartierSections := by
  rw [← projLineSections_one_eq_originCartier]
  exact (projLineLinearSectionMap (a, b)).2

end

end Mochizuki
