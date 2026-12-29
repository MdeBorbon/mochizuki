module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
A two-chart section model for the line bundles `O(m)` on the projective line.

The two affine charts are `ℂ` with coordinates `z` and `w = z⁻¹`.  A holomorphic
section of `O(m)` is a pair `(s₀, s₁)` of entire functions related over the
actual overlap `w ≠ 0` by

`s₁(w) = w^m * s₀(w⁻¹)`.

The module records the complex vector-space structure, the compatibility
identity on the overlap, and explicit monomial sections for `m ≥ 0`, including
the two-dimensional space of linear sections for `m = 1`.  The model is a
concrete chart-level test of transition compatibility and nonvanishing; it does
not claim the full classification of global sections.
-/

@[expose] public section

namespace Mochizuki

noncomputable section

/-- Chart compatibility relation for the line bundle `O(m)` on the projective
line with overlap `w ≠ 0`. -/
def projLineOverlapRelation (m : ℤ) (s0 s1 : ℂ → ℂ) : Prop :=
  ∀ w : ℂ, w ≠ 0 → s1 w = w ^ m * s0 w⁻¹

/-- Global holomorphic sections of the two-chart projective line bundle `O(m)`,
modelled as compatible pairs of entire functions. -/
def projLineSections (m : ℤ) : Submodule ℂ ((ℂ → ℂ) × (ℂ → ℂ)) where
  carrier := {p | Differentiable ℂ p.1 ∧ Differentiable ℂ p.2 ∧
    projLineOverlapRelation m p.1 p.2}
  add_mem' := by
    rintro p q ⟨hp0, hp1, hpq⟩ ⟨hq0, hq1, hqq⟩
    refine ⟨hp0.add hq0, hp1.add hq1, ?_⟩
    intro w hw
    have hp := hpq w hw
    have hq := hqq w hw
    change (p.2 + q.2) w = w ^ m * (p.1 + q.1) w⁻¹
    rw [Pi.add_apply, Pi.add_apply, hp, hq, mul_add]
  zero_mem' := by
    refine ⟨differentiable_const 0, differentiable_const 0, ?_⟩
    intro w hw
    change (0 : ℂ) = w ^ m * 0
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
      change (c • p.2) w = w ^ m * (c • p.1) w⁻¹
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hp]
      ring

/-- The compatibility condition is built into the section predicate. -/
theorem projLineSections_compat (m : ℤ) (s : projLineSections m) :
    projLineOverlapRelation m (s.1.1) (s.1.2) := by
  have h : Differentiable ℂ s.1.1 ∧ Differentiable ℂ s.1.2 ∧
      projLineOverlapRelation m s.1.1 s.1.2 := s.2
  exact h.2.2

/-- The zero section of `O(m)` evaluated in the first chart. -/
@[simp] theorem projLineSections_zero_apply0 (m : ℤ) (z : ℂ) :
    ((0 : projLineSections m).1.1) z = 0 := rfl

/-- The constant section in degree zero. -/
noncomputable def projLineConstantSection : projLineSections 0 :=
  ⟨(fun _ => (1 : ℂ), fun _ => (1 : ℂ)), by
    change Differentiable ℂ (fun _ : ℂ => (1 : ℂ)) ∧
      Differentiable ℂ (fun _ : ℂ => (1 : ℂ)) ∧
      projLineOverlapRelation 0 (fun _ : ℂ => (1 : ℂ)) (fun _ : ℂ => (1 : ℂ))
    refine ⟨differentiable_const 1, differentiable_const 1, ?_⟩
    intro w hw
    simp⟩

/-- Monomial section `z^j` in chart 0 and `w^{m-j}` in chart 1 for `0 ≤ j ≤ m`. -/
noncomputable def projLineMonomialSection (m : ℕ) (j : Fin (m + 1)) :
    projLineSections (m : ℤ) :=
  ⟨(fun z : ℂ => z ^ (j : ℕ), fun w : ℂ => w ^ (m - j.val)), by
    change Differentiable ℂ (fun z : ℂ => z ^ (j : ℕ)) ∧
      Differentiable ℂ (fun w : ℂ => w ^ (m - j.val)) ∧
      projLineOverlapRelation (m : ℤ)
        (fun z : ℂ => z ^ (j : ℕ)) (fun w : ℂ => w ^ (m - j.val))
    refine ⟨differentiable_pow (j : ℕ), differentiable_pow (m - j.val), ?_⟩
    intro w hw
    change w ^ (m - j.val) = w ^ (m : ℤ) * (w⁻¹) ^ (j : ℕ)
    rw [zpow_natCast, inv_pow]
    have hle : j.val ≤ m := Nat.le_of_lt_succ j.isLt
    have hmj : m = j.val + (m - j.val) := by omega
    calc
      w ^ (m - j.val) = w ^ (m - j.val) * 1 := by rw [mul_one]
      _ = w ^ (m - j.val) * (w ^ j.val * (w ^ j.val)⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero (j : ℕ) hw), mul_one]
      _ = (w ^ j.val * w ^ (m - j.val)) * (w ^ j.val)⁻¹ := by ring
      _ = w ^ (j.val + (m - j.val)) * (w ^ j.val)⁻¹ := by rw [pow_add]
      _ = w ^ m * (w ^ j.val)⁻¹ := by rw [← hmj]⟩

theorem projLineMonomialSection_first (m : ℕ) (j : Fin (m + 1)) (z : ℂ) :
    (projLineMonomialSection m j).1.1 z = z ^ (j : ℕ) := rfl

theorem projLineMonomialSection_second (m : ℕ) (j : Fin (m + 1)) (w : ℂ) :
    (projLineMonomialSection m j).1.2 w = w ^ (m - j.val) := rfl

theorem projLineMonomialSection_zero_ne (m : ℕ) :
    projLineMonomialSection m ⟨0, Nat.zero_lt_succ m⟩ ≠ 0 := by
  intro h
  have hfun := congrArg (fun s : projLineSections (m : ℤ) => s.1.1 0) h
  simp [projLineMonomialSection] at hfun

/-- The two independent linear sections of `O(1)` in the projective line
chart model: `(a,b) ↦ (a + b z, a w + b)`. -/
noncomputable def projLineLinearSectionMap :
    (ℂ × ℂ) →ₗ[ℂ] projLineSections 1 where
  toFun := fun ab =>
    ⟨(fun z => ab.1 + ab.2 * z, fun w => ab.1 * w + ab.2), by
      change Differentiable ℂ (fun z => ab.1 + ab.2 * z) ∧
        Differentiable ℂ (fun w => ab.1 * w + ab.2) ∧
        projLineOverlapRelation 1
          (fun z => ab.1 + ab.2 * z) (fun w => ab.1 * w + ab.2)
      refine ⟨?_, ?_, ?_⟩
      · exact (differentiable_const ab.1).add ((differentiable_const ab.2).mul differentiable_id)
      · exact ((differentiable_const ab.1).mul differentiable_id).add (differentiable_const ab.2)
      · intro w hw
        change ab.1 * w + ab.2 = w ^ (1 : ℤ) * (ab.1 + ab.2 * w⁻¹)
        rw [zpow_one]
        field_simp [hw]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    apply Prod.ext
    · funext z
      change (x.1 + y.1) + (x.2 + y.2) * z =
        (x.1 + x.2 * z) + (y.1 + y.2 * z)
      ring
    · funext w
      change (x.1 + y.1) * w + (x.2 + y.2) =
        (x.1 * w + x.2) + (y.1 * w + y.2)
      ring
  map_smul' := by
    intro c x
    apply Subtype.ext
    apply Prod.ext
    · funext z
      change c * x.1 + c * x.2 * z = c * (x.1 + x.2 * z)
      ring
    · funext w
      change c * x.1 * w + c * x.2 = c * (x.1 * w + x.2)
      ring

theorem projLineLinearSectionMap_injective :
    Function.Injective projLineLinearSectionMap := by
  intro x y h
  have h0 := congrArg (fun s : projLineSections 1 => s.1.1 0) h
  have h1 := congrArg (fun s : projLineSections 1 => s.1.1 1) h
  simp [projLineLinearSectionMap] at h0 h1
  ext
  · exact h0
  · linear_combination h1 - h0

/-- Concrete overlap check: every linear section satisfies the transition
relation `s₁(w) = w * s₀(w⁻¹)` for `w ≠ 0`. -/
example (a b : ℂ) {w : ℂ} (hw : w ≠ 0) :
    (projLineLinearSectionMap (a, b)).1.2 w =
      w ^ (1 : ℤ) * (projLineLinearSectionMap (a, b)).1.1 w⁻¹ := by
  have h := projLineSections_compat (1 : ℤ) (projLineLinearSectionMap (a, b))
  exact h w hw

end

end Mochizuki
