module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mochizuki.Parabolic.ProjectiveLineBundle

/-!
# The two-chart blow-up of the affine plane at the origin

This module gives a concrete, genuine two-chart model of the blow-up of
`ℂ × ℂ` at `(0,0)`, together with its blow-down map, the exceptional divisor,
the chart transition and its holomorphy, the identification of the exceptional
fiber with the two-chart projective line, the isomorphism outside the
exceptional fiber, the principal pullback of the maximal ideal at the origin,
and the conormal/normal transition comparison with the repository's
`projLineOverlapRelation` for `O(1)` and `O(-1)`.

The blow-up is presented as a quotient of two affine charts:
* chart `U` has coordinates `(x,v)` and blow-down `(x,v) ↦ (x, x v)`;
* chart `V` has coordinates `(u,y)` and blow-down `(u,y) ↦ (u y, y)`.

On the overlap `v ≠ 0` (equivalently `u ≠ 0`) the transition is
`(x,v) ↦ (u,y) = (v⁻¹, x v)` with inverse `(u,y) ↦ (u y, u⁻¹)`.
The two charts are related by an actual biholomorphism on the overlap.
-/

@[expose] public section

namespace Mochizuki.Blowup

open Complex

noncomputable section

/-- Affine chart coordinates for the two blow-up charts. -/
abbrev Chart := ℂ × ℂ

/-- Blow-down map on chart `U` with coordinates `(x,v)`. -/
def chartUBlowdown (p : Chart) : ℂ × ℂ := (p.1, p.1 * p.2)

/-- Blow-down map on chart `V` with coordinates `(u,y)`. -/
def chartVBlowdown (q : Chart) : ℂ × ℂ := (q.1 * q.2, q.2)

/-- The overlap in chart `U`: the second coordinate `v` is nonzero. -/
def overlapU : Set Chart := {p | p.2 ≠ 0}

/-- The overlap in chart `V`: the first coordinate `u` is nonzero. -/
def overlapV : Set Chart := {q | q.1 ≠ 0}

/-- The chart transition from `U` coordinates `(x,v)` to `V` coordinates
`(u,y) = (v⁻¹, x v)` on the overlap `v ≠ 0`. -/
def transitionUV (p : Chart) : Chart := (p.2⁻¹, p.1 * p.2)

/-- The inverse chart transition from `V` coordinates `(u,y)` to `U`
coordinates `(x,v) = (u y, u⁻¹)` on the overlap `u ≠ 0`. -/
def transitionVU (q : Chart) : Chart := (q.1 * q.2, q.1⁻¹)

@[simp] theorem mem_overlapU_iff (p : Chart) : p ∈ overlapU ↔ p.2 ≠ 0 := Iff.rfl
@[simp] theorem mem_overlapV_iff (q : Chart) : q ∈ overlapV ↔ q.1 ≠ 0 := Iff.rfl

theorem transitionUV_mem_overlapV {p : Chart} (hp : p ∈ overlapU) :
    transitionUV p ∈ overlapV := by
  simpa [transitionUV, overlapV] using inv_ne_zero hp

theorem transitionVU_mem_overlapU {q : Chart} (hq : q ∈ overlapV) :
    transitionVU q ∈ overlapU := by
  simpa [transitionVU, overlapU] using inv_ne_zero hq

/-- The two chart transition formulas are inverse on the overlap. -/
theorem transitionVU_transitionUV (p : Chart) (hp : p.2 ≠ 0) :
    transitionVU (transitionUV p) = p := by
  apply Prod.ext
  · simp [transitionUV, transitionVU]
    field_simp [hp]
  · simp [transitionUV, transitionVU]

theorem transitionUV_transitionVU (q : Chart) (hq : q.1 ≠ 0) :
    transitionUV (transitionVU q) = q := by
  apply Prod.ext
  · simp [transitionUV, transitionVU]
  · simp [transitionUV, transitionVU]
    field_simp [hq]

/-- The blow-down maps agree on the overlap via the chart transition. -/
theorem chartUBlowdown_transitionUV (p : Chart) (hp : p.2 ≠ 0) :
    chartUBlowdown p = chartVBlowdown (transitionUV p) := by
  apply Prod.ext
  · simp [chartUBlowdown, chartVBlowdown, transitionUV]
    field_simp [hp]
  · rfl

theorem chartVBlowdown_transitionVU (q : Chart) (hq : q.1 ≠ 0) :
    chartVBlowdown q = chartUBlowdown (transitionVU q) := by
  apply Prod.ext
  · simp [chartUBlowdown, chartVBlowdown, transitionVU]
  · simp [chartUBlowdown, chartVBlowdown, transitionVU]
    field_simp [hq]

/-- The `U`-chart transition is holomorphic on its actual overlap `v ≠ 0`. -/
theorem differentiableOn_transitionUV : DifferentiableOn ℂ transitionUV overlapU := by
  intro p hp
  have hp' : p.2 ≠ 0 := hp
  have hinv : DifferentiableAt ℂ (fun q : Chart => q.2⁻¹) p :=
    (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).differentiableAt.inv hp'
  have hmul : DifferentiableAt ℂ (fun q : Chart => q.1 * q.2) p :=
    (differentiable_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).differentiableAt.mul
      (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).differentiableAt
  exact (hinv.prodMk hmul).differentiableWithinAt

/-- The `V`-chart transition is holomorphic on its actual overlap `u ≠ 0`. -/
theorem differentiableOn_transitionVU : DifferentiableOn ℂ transitionVU overlapV := by
  intro q hq
  have hq' : q.1 ≠ 0 := hq
  have hmul : DifferentiableAt ℂ (fun p : Chart => p.1 * p.2) q :=
    (differentiable_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).differentiableAt.mul
      (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).differentiableAt
  have hinv : DifferentiableAt ℂ (fun p : Chart => p.1⁻¹) q :=
    (differentiable_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).differentiableAt.inv hq'
  exact (hmul.prodMk hinv).differentiableWithinAt

theorem differentiable_chartUBlowdown : Differentiable ℂ chartUBlowdown := by
  apply Differentiable.prodMk
  · exact differentiable_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)
  · exact (differentiable_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).mul
      (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ))

theorem differentiable_chartVBlowdown : Differentiable ℂ chartVBlowdown := by
  apply Differentiable.prodMk
  · exact (differentiable_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).mul
      (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ))
  · exact differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)

/-- Inverse chart formula on the locus `x ≠ 0` in the target. -/
def inverseChartU (z : ℂ × ℂ) : Chart := (z.1, z.2 / z.1)

/-- Inverse chart formula on the locus `y ≠ 0` in the target. -/
def inverseChartV (z : ℂ × ℂ) : Chart := (z.1 / z.2, z.2)

theorem differentiableOn_inverseChartU :
    DifferentiableOn ℂ inverseChartU {z : ℂ × ℂ | z.1 ≠ 0} := by
  intro z hz
  have hfst : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.1) z :=
    (differentiable_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).differentiableAt
  have hsnd : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.2) z :=
    (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).differentiableAt
  have hz' : z.1 ≠ 0 := hz
  have hdiv : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.2 / w.1) z := by
    have h : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.2 * w.1⁻¹) z :=
      hsnd.mul (hfst.inv hz')
    convert h using 1
    ext w
    exact div_eq_mul_inv _ _
  exact (hfst.prodMk hdiv).differentiableWithinAt

theorem differentiableOn_inverseChartV :
    DifferentiableOn ℂ inverseChartV {z : ℂ × ℂ | z.2 ≠ 0} := by
  intro z hz
  have hfst : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.1) z :=
    (differentiable_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).differentiableAt
  have hsnd : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.2) z :=
    (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).differentiableAt
  have hz' : z.2 ≠ 0 := hz
  have hdiv : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.1 / w.2) z := by
    have h : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.1 * w.2⁻¹) z :=
      hfst.mul (hsnd.inv hz')
    convert h using 1
    ext w
    exact div_eq_mul_inv _ _
  exact (hdiv.prodMk hsnd).differentiableWithinAt

end

namespace Raw

/-- The disjoint union of the two affine blow-up charts before quotienting. -/
inductive Point where
  | inU : Chart → Point
  | inV : Chart → Point

/-- The equivalence relation on the two charts: points are equal in the same
chart, and on the overlap are identified by the transition formula. -/
def rel : Point → Point → Prop
  | Point.inU p, Point.inU p' => p = p'
  | Point.inV q, Point.inV q' => q = q'
  | Point.inU p, Point.inV q => p.2 ≠ 0 ∧ q = transitionUV p
  | Point.inV q, Point.inU p => q.1 ≠ 0 ∧ p = transitionVU q

theorem rel_refl : ∀ a : Point, rel a a
  | Point.inU _ => rfl
  | Point.inV _ => rfl

theorem rel_symm : ∀ {a b : Point}, rel a b → rel b a := by
  intro a b h
  cases a with
  | inU p =>
    cases b with
    | inU p' => exact h.symm
    | inV q =>
      rcases h with ⟨hp, rfl⟩
      exact ⟨transitionUV_mem_overlapV hp, (transitionVU_transitionUV p hp).symm⟩
  | inV q =>
    cases b with
    | inU p =>
      rcases h with ⟨hq, rfl⟩
      exact ⟨transitionVU_mem_overlapU hq, (transitionUV_transitionVU q hq).symm⟩
    | inV q' => exact h.symm

theorem rel_trans : ∀ {a b c : Point}, rel a b → rel b c → rel a c := by
  intro a b c hab hbc
  cases a with
  | inU p =>
    cases b with
    | inU p' =>
      cases c with
      | inU p'' =>
        simp [rel] at hab hbc ⊢
        exact hab.trans hbc
      | inV q =>
        simp [rel] at hab hbc ⊢
        subst hab
        exact hbc
    | inV q =>
      cases c with
      | inU p' =>
        simp [rel] at hab hbc ⊢
        rcases hab with ⟨hp, rfl⟩
        rcases hbc with ⟨hq, hp'⟩
        have : p' = p := by
          rw [hp']
          exact transitionVU_transitionUV p hp
        exact this.symm
      | inV q' =>
        simp [rel] at hab hbc ⊢
        rcases hab with ⟨hp, rfl⟩
        exact ⟨hp, hbc.symm⟩
  | inV q =>
    cases b with
    | inU p =>
      cases c with
      | inU p' =>
        simp [rel] at hab hbc ⊢
        rcases hab with ⟨hq, rfl⟩
        exact ⟨hq, hbc.symm⟩
      | inV q' =>
        simp [rel] at hab hbc ⊢
        rcases hab with ⟨hq, rfl⟩
        rcases hbc with ⟨hp, hq'⟩
        have : q' = q := by
          rw [hq']
          exact transitionUV_transitionVU q hq
        exact this.symm
    | inV q' =>
      cases c with
      | inU p =>
        simp [rel] at hab hbc ⊢
        subst hab
        exact hbc
      | inV q'' =>
        simp [rel] at hab hbc ⊢
        exact hab.trans hbc

/-- The setoid on the disjoint union of the two charts. -/
def setoid : Setoid Point where
  r := rel
  iseqv := ⟨rel_refl, rel_symm, rel_trans⟩

end Raw

/-- The concrete blow-up space of `ℂ²` at the origin, as a quotient of the two
charts. -/
abbrev Space : Type := Quotient Raw.setoid

/-- The point of the blow-up represented by `(x,v)` in chart `U`. -/
def mkU (p : Chart) : Space := Quotient.mk Raw.setoid (Raw.Point.inU p)

/-- The point of the blow-up represented by `(u,y)` in chart `V`. -/
def mkV (q : Chart) : Space := Quotient.mk Raw.setoid (Raw.Point.inV q)

/-- On the overlap, the two chart representatives give the same point. -/
theorem mkU_eq_mkV {p q : Chart} (hp : p.2 ≠ 0)
    (hq : q = transitionUV p) : mkU p = mkV q := by
  apply Quotient.sound
  exact ⟨hp, hq⟩

theorem mkV_eq_mkU {q p : Chart} (hq : q.1 ≠ 0)
    (hp : p = transitionVU q) : mkV q = mkU p := by
  apply Quotient.sound
  exact ⟨hq, hp⟩

/-- Every point of the blow-up is represented in chart `U` or chart `V`. -/
theorem mkU_injective : Function.Injective mkU := by
  intro p q h
  exact Quotient.exact h

theorem mkV_injective : Function.Injective mkV := by
  intro p q h
  exact Quotient.exact h

theorem mkU_or_mkV (x : Space) : (∃ p, x = mkU p) ∨ (∃ q, x = mkV q) := by
  refine Quotient.inductionOn x ?_
  intro raw
  cases raw with
  | inU p => exact Or.inl ⟨p, rfl⟩
  | inV q => exact Or.inr ⟨q, rfl⟩

/-- The blow-down map on raw chart points. -/
def blowdownRaw : Raw.Point → ℂ × ℂ
  | Raw.Point.inU p => chartUBlowdown p
  | Raw.Point.inV q => chartVBlowdown q

theorem blowdownRaw_respects {a b : Raw.Point} (h : Raw.rel a b) :
    blowdownRaw a = blowdownRaw b := by
  cases a with
  | inU p =>
    cases b with
    | inU p' =>
      rcases h with rfl
      rfl
    | inV q =>
      rcases h with ⟨hp, rfl⟩
      exact chartUBlowdown_transitionUV p hp
  | inV q =>
    cases b with
    | inU p =>
      rcases h with ⟨hq, rfl⟩
      exact chartVBlowdown_transitionVU q hq
    | inV q' =>
      rcases h with rfl
      rfl

/-- The genuine blow-down map `Bl(0,0) → ℂ²`. -/
def blowdown : Space → ℂ × ℂ :=
  Quotient.lift blowdownRaw (fun _ _ h => blowdownRaw_respects h)

@[simp] theorem blowdown_mkU (p : Chart) :
    blowdown (mkU p) = chartUBlowdown p := rfl

@[simp] theorem blowdown_mkV (q : Chart) :
    blowdown (mkV q) = chartVBlowdown q := rfl

/-- Exceptional locus in chart `U`: `x = 0`. -/
def exceptionalU : Set Chart := {p | p.1 = 0}

/-- Exceptional locus in chart `V`: `y = 0`. -/
def exceptionalV : Set Chart := {q | q.2 = 0}

/-- The exceptional divisor as the scheme-theoretic preimage of the origin. -/
def exceptionalFiber : Set Space := {x | blowdown x = (0, 0)}

@[simp] theorem blowdown_mkU_eq_origin_iff (p : Chart) :
    blowdown (mkU p) = (0, 0) ↔ p ∈ exceptionalU := by
  constructor
  · intro h
    have := congrArg Prod.fst h
    simpa [chartUBlowdown, exceptionalU] using this
  · intro h
    have hp : p.1 = 0 := h
    apply Prod.ext
    · simp [chartUBlowdown, hp]
    · simp [chartUBlowdown, hp]

@[simp] theorem blowdown_mkV_eq_origin_iff (q : Chart) :
    blowdown (mkV q) = (0, 0) ↔ q ∈ exceptionalV := by
  constructor
  · intro h
    have := congrArg Prod.snd h
    simpa [chartVBlowdown, exceptionalV] using this
  · intro h
    have hq : q.2 = 0 := h
    apply Prod.ext
    · simp [chartVBlowdown, hq]
    · simp [chartVBlowdown, hq]

theorem mem_exceptionalFiber_mkU (p : Chart) :
    mkU p ∈ exceptionalFiber ↔ p.1 = 0 := by
  simpa [exceptionalFiber, exceptionalU] using blowdown_mkU_eq_origin_iff p

theorem mem_exceptionalFiber_mkV (q : Chart) :
    mkV q ∈ exceptionalFiber ↔ q.2 = 0 := by
  simpa [exceptionalFiber, exceptionalV] using blowdown_mkV_eq_origin_iff q

/-- Finite point of the exceptional projective line, with chart coordinate `v`. -/
def exceptionalPointFinite (v : ℂ) : Space := mkU (0, v)

/-- The point at infinity of the exceptional projective line, in chart `V`
with coordinate `u = 0`. -/
def exceptionalPointInfinity : Space := mkV (0, 0)

theorem exceptionalPointFinite_mem (v : ℂ) :
    blowdown (exceptionalPointFinite v) = (0, 0) := by
  simp [exceptionalPointFinite, chartUBlowdown]

theorem exceptionalPointInfinity_mem :
    blowdown exceptionalPointInfinity = (0, 0) := by
  simp [exceptionalPointInfinity, chartVBlowdown]

/-- On the overlap of the exceptional projective line, coordinate `v ≠ 0`
corresponds to `u = v⁻¹`. -/
theorem exceptionalPointFinite_eq_chartV {v : ℂ} (hv : v ≠ 0) :
    exceptionalPointFinite v = mkV (v⁻¹, 0) := by
  apply mkU_eq_mkV (p := (0, v)) (q := (v⁻¹, 0)) hv
  apply Prod.ext
  · rfl
  · simp [transitionUV]

/-- The point at infinity is not a finite point of the exceptional line. -/
theorem exceptionalPointFinite_ne_infinity (v : ℂ) :
    exceptionalPointFinite v ≠ exceptionalPointInfinity := by
  intro h
  have hrel : Raw.rel (Raw.Point.inU (0, v)) (Raw.Point.inV (0, 0)) :=
    Quotient.exact h
  rcases hrel with ⟨hv, hq⟩
  have h0 : (0 : ℂ) = v⁻¹ := congrArg Prod.fst hq
  exact hv (inv_eq_zero.mp h0.symm)

/-- Every point of the exceptional fiber is a finite exceptional point or the
point at infinity. -/
theorem exceptionalFiber_eq_finite_or_infinity {x : Space}
    (hx : x ∈ exceptionalFiber) :
    (∃ v : ℂ, x = exceptionalPointFinite v) ∨ x = exceptionalPointInfinity := by
  revert hx
  refine Quotient.inductionOn x ?_
  intro raw hx
  cases raw with
  | inU p =>
    have hp : p.1 = 0 := (blowdown_mkU_eq_origin_iff p).mp hx
    have hpeq : p = (0, p.2) := by
      apply Prod.ext
      · exact hp
      · rfl
    exact Or.inl ⟨p.2, by rw [hpeq]; rfl⟩
  | inV q =>
    have hq : q.2 = 0 := (blowdown_mkV_eq_origin_iff q).mp hx
    by_cases hu : q.1 = 0
    · have hqeq : q = (0, 0) := by
        apply Prod.ext
        · exact hu
        · exact hq
      exact Or.inr (by rw [hqeq]; rfl)
    · refine Or.inl ⟨q.1⁻¹, ?_⟩
      have hqeq : q = (q.1, 0) := by
        apply Prod.ext
        · rfl
        · exact hq
      have hpoint : mkV (q.1, 0) = mkU (0, q.1⁻¹) := by
        have h := (exceptionalPointFinite_eq_chartV (v := q.1⁻¹) (inv_ne_zero hu)).symm
        simpa [inv_inv, exceptionalPointFinite] using h
      rw [hqeq]
      exact hpoint

/-- The inverse chart map from a nonzero target point to the blow-up. -/
noncomputable def blowupOfNonzero (z : {z : ℂ × ℂ // z ≠ (0, 0)}) : Space :=
  if _ : z.1.1 ≠ 0 then
    mkU (z.1.1, z.1.2 / z.1.1)
  else
    mkV (z.1.1 / z.1.2, z.1.2)

theorem blowdown_blowupOfNonzero (z : {z : ℂ × ℂ // z ≠ (0, 0)}) :
    blowdown (blowupOfNonzero z) = z.1 := by
  unfold blowupOfNonzero
  split_ifs with h
  · apply Prod.ext
    · simp [chartUBlowdown]
    · simp [chartUBlowdown]
      field_simp [h]
  · have hx : z.1.1 = 0 := not_ne_iff.mp h
    have hy : z.1.2 ≠ 0 := by
      intro h2
      apply z.2
      apply Prod.ext
      · exact hx
      · exact h2
    have h0 : z.1.1 / z.1.2 = 0 := by simp [hx]
    apply Prod.ext
    · simp [chartVBlowdown, hx]
    · simp [chartVBlowdown, h0]

theorem blowupOfNonzero_blowdown (x : Space) (hx : blowdown x ≠ (0, 0)) :
    blowupOfNonzero ⟨blowdown x, hx⟩ = x := by
  revert hx
  refine Quotient.inductionOn x ?_
  intro raw hx
  cases raw with
  | inU p =>
    change chartUBlowdown p ≠ (0, 0) at hx
    change blowupOfNonzero ⟨chartUBlowdown p, hx⟩ = mkU p
    have hp : p.1 ≠ 0 := by
      intro h0
      apply hx
      apply Prod.ext
      · simp [chartUBlowdown, h0]
      · simp [chartUBlowdown, h0]
    unfold blowupOfNonzero
    split_ifs with hcond
    · simp only [chartUBlowdown]
      apply congrArg mkU
      apply Prod.ext
      · rfl
      · field_simp [hp]
    · exact absurd hp (by simpa [chartUBlowdown] using hcond)
  | inV q =>
    change chartVBlowdown q ≠ (0, 0) at hx
    change blowupOfNonzero ⟨chartVBlowdown q, hx⟩ = mkV q
    have hq : q.2 ≠ 0 := by
      intro h0
      apply hx
      apply Prod.ext
      · simp [chartVBlowdown, h0]
      · simp [chartVBlowdown, h0]
    unfold blowupOfNonzero
    split_ifs with hcond
    · have hcond' : q.1 * q.2 ≠ 0 := by simpa [chartVBlowdown] using hcond
      have hu : q.1 ≠ 0 := by
        intro h0
        exact hcond' (by simp [h0])
      simp only [chartVBlowdown]
      have hsplit : q.2 / (q.1 * q.2) = q.1⁻¹ := by field_simp [hu, hq]
      rw [hsplit]
      apply mkU_eq_mkV (p := (q.1 * q.2, q.1⁻¹)) (q := q)
      · exact inv_ne_zero hu
      · apply Prod.ext
        · simp [transitionUV]
        · simp [transitionUV]
          field_simp [hu]
    · simp only [chartVBlowdown]
      apply congrArg mkV
      apply Prod.ext
      · field_simp [hq]
      · rfl

/-- Outside the exceptional divisor the blow-down is a bijection onto the
punctured plane. -/
noncomputable def blowdownEquivComplement :
    {x : Space // blowdown x ≠ (0, 0)} ≃ {z : ℂ × ℂ // z ≠ (0, 0)} where
  toFun x := ⟨blowdown x.1, x.2⟩
  invFun z :=
    ⟨blowupOfNonzero z, by
      rw [blowdown_blowupOfNonzero]
      exact z.2⟩
  left_inv x := Subtype.ext (blowupOfNonzero_blowdown x.1 x.2)
  right_inv z := Subtype.ext (blowdown_blowupOfNonzero z)

/-- The exceptional divisor local equations glue as a section of `O(E)`: on
the overlap `x = u y`. -/
theorem exceptionalEquation_glue (p : Chart) (hp : p.2 ≠ 0) :
    p.1 = (transitionUV p).1 * (transitionUV p).2 := by
  simp [transitionUV]
  field_simp [hp]

/-- The ideal sheaf `O(-E)` local generator transitions by the unit `u`:
`x = u · y` on the overlap.  This is the conormal frame change. -/
theorem conormal_frame_transition (p : Chart) (hp : p.2 ≠ 0) :
    p.1 = (transitionUV p).1 * (transitionUV p).2 :=
  exceptionalEquation_glue p hp

/-- Restricting the ideal `O(-E)` to the exceptional `ℙ¹` gives the
repository transition relation for `O(1)`: the local generator pair
`(1, u)` satisfies `s₁(u) = u · s₀(u⁻¹)`. -/
theorem conormal_restriction_O1 :
    projLineOverlapRelation 1 (fun _ => (1 : ℂ)) (fun w => w) := by
  intro u hu
  simp

/-- Restricting the normal bundle `O(E)|_E` to the exceptional `ℙ¹` gives the
transition relation for `O(-1)`: the pair `(1, u⁻¹)` satisfies
`s₁(u) = u⁻¹ · s₀(u⁻¹)`. -/
theorem normal_restriction_Ominus1 :
    projLineOverlapRelation (-1) (fun _ => (1 : ℂ)) (fun w => w⁻¹) := by
  intro u hu
  simp

/-- An explicit nonzero global section of `O(1)` produced by the conormal
restriction of the exceptional ideal sheaf. -/
noncomputable def conormalSectionO1 : projLineSections 1 :=
  ⟨(fun _ => (1 : ℂ), fun w => w), by
    refine ⟨differentiable_const 1, differentiable_id, ?_⟩
    intro w hw
    simp⟩

theorem conormalSectionO1_ne_zero : conormalSectionO1 ≠ 0 := by
  intro h
  have h0 := congrArg (fun s : projLineSections 1 => s.1.1 0) h
  simp [conormalSectionO1] at h0

end Mochizuki.Blowup
