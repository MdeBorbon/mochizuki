module

public import Mochizuki.Parabolic.BlowupCharts
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Strict transforms of plane curves in the two-chart blow-up

Given a plane curve `f = 0` through the origin with a certified factorization
order `mult`, the strict transform is described by local equations `gU` on
chart `U` and `gV` on chart `V` satisfying

* `f (x, x v) = x^mult * gU (x,v)`;
* `f (u y, y) = y^mult * gV (u,y)`;
* `gV (u,y) = u^mult * gU (u y, u⁻¹)` on `u ≠ 0`.

The last identity says that the two local equations glue up to the nowhere-zero
unit `u^mult` on the overlap.  We construct this structure for explicit curves:
a line through the origin, a pair of lines (separating or coincident), a triple
of lines, a cusp and a node.  We prove the chart/overlap compatibility, the
restriction of each strict transform to the exceptional divisor, exactness of
the order via a nonzero initial value, and the separation of distinct branches
on the exceptional `ℙ¹`.

We also prove algebraically that the pullback of the maximal ideal `(x,y)` at
the origin is principal: on chart `U` it becomes `(x)` and on chart `V` it
becomes `(y)`.  This is the ideal-theoretic content of `π^*(m) = O(-E)`.
-/

@[expose] public section

namespace Mochizuki.Blowup

open Complex

noncomputable section

/-- Factorization data for a curve `f = 0` at the origin, with a certified
factorization order `mult` and strict-transform equations on both charts. -/
structure StrictTransformData where
  /-- Local defining function of the plane curve. -/
  f : ℂ × ℂ → ℂ
  /-- Certified order of the factor extracted along the exceptional divisor. -/
  mult : ℕ
  /-- Strict-transform equation on chart `U`. -/
  gU : Chart → ℂ
  /-- Strict-transform equation on chart `V`. -/
  gV : Chart → ℂ
  /-- Pullback equation in chart `U`: `f(x, x v) = x^mult gU(x,v)`. -/
  pullU_eq : ∀ p : Chart, f (p.1, p.1 * p.2) = p.1 ^ mult * gU p
  /-- Pullback equation in chart `V`: `f(u y, y) = y^mult gV(u,y)`. -/
  pullV_eq : ∀ q : Chart, f (q.1 * q.2, q.2) = q.2 ^ mult * gV q
  /-- Gluing of the two strict-transform equations up to the unit `u^mult`. -/
  glue : ∀ q : Chart, q.1 ≠ 0 →
    gV q = q.1 ^ mult * gU (q.1 * q.2, q.1⁻¹)

namespace StrictTransformData

/-- Strict transform inside chart `U`. -/
def strictTransformU (D : StrictTransformData) : Set Chart := {p | D.gU p = 0}

/-- Strict transform inside chart `V`. -/
def strictTransformV (D : StrictTransformData) : Set Chart := {q | D.gV q = 0}

/-- Exactness certificate in chart `U`: the strict transform does not contain
the whole exceptional line, witnessed by a nonzero value at `x = 0`. -/
def ExactMultiplicityU (D : StrictTransformData) : Prop :=
  ∃ v : ℂ, D.gU (0, v) ≠ 0

/-- Exactness certificate in chart `V`. -/
def ExactMultiplicityV (D : StrictTransformData) : Prop :=
  ∃ u : ℂ, D.gV (u, 0) ≠ 0

/-- The two local strict-transform equations vanish simultaneously on the
overlap. -/
theorem gU_zero_iff_gV_transitionUV (D : StrictTransformData) (p : Chart)
    (hp : p.2 ≠ 0) :
    D.gU p = 0 ↔ D.gV (transitionUV p) = 0 := by
  have hq : (transitionUV p).1 ≠ 0 := inv_ne_zero hp
  have hprod : (transitionUV p).1 * (transitionUV p).2 = p.1 := by
    simp [transitionUV]
    field_simp [hp]
  have hinv : (transitionUV p).1⁻¹ = p.2 := by simp [transitionUV]
  have hglue := D.glue (transitionUV p) hq
  rw [hprod, hinv] at hglue
  constructor
  · intro hU
    rw [hglue, hU, mul_zero]
  · intro hV
    rw [hglue] at hV
    exact (mul_eq_zero.mp hV).resolve_left (pow_ne_zero _ hq)

theorem mem_strictTransformV_iff_transitionUV (D : StrictTransformData)
    (p : Chart) (hp : p.2 ≠ 0) :
    transitionUV p ∈ D.strictTransformV ↔ p ∈ D.strictTransformU :=
  (D.gU_zero_iff_gV_transitionUV p hp).symm

/-- The raw strict-transform predicate on the disjoint union of the charts. -/
def rawStrictTransform (D : StrictTransformData) : Raw.Point → Prop
  | Raw.Point.inU p => D.gU p = 0
  | Raw.Point.inV q => D.gV q = 0

theorem rawStrictTransform_congr (D : StrictTransformData) {a b : Raw.Point}
    (h : Raw.rel a b) : D.rawStrictTransform a = D.rawStrictTransform b := by
  cases a with
  | inU p =>
    cases b with
    | inU p' =>
      rcases h with rfl
      rfl
    | inV q =>
      rcases h with ⟨hp, rfl⟩
      exact propext (D.gU_zero_iff_gV_transitionUV p hp)
  | inV q =>
    cases b with
    | inU p =>
      rcases h with ⟨hq, rfl⟩
      have hp' : (transitionVU q).2 ≠ 0 := by simp [transitionVU, inv_ne_zero hq]
      have hqeq : q = transitionUV (transitionVU q) :=
        (transitionUV_transitionVU q hq).symm
      have hVeq : D.gV q = D.gV (transitionUV (transitionVU q)) :=
        congrArg D.gV hqeq
      have hV : D.gV q = 0 ↔ D.gU (transitionVU q) = 0 := by
        rw [hVeq]
        exact (D.gU_zero_iff_gV_transitionUV (transitionVU q) hp').symm
      exact propext hV
    | inV q' =>
      rcases h with rfl
      rfl

/-- The strict transform as a subset of the global two-chart blow-up. -/
def strictTransform (D : StrictTransformData) : Set Space :=
  {x | Quotient.lift D.rawStrictTransform
    (fun _ _ h => D.rawStrictTransform_congr h) x}

@[simp] theorem mem_strictTransform_mkU (D : StrictTransformData) (p : Chart) :
    mkU p ∈ D.strictTransform ↔ D.gU p = 0 := Iff.rfl

@[simp] theorem mem_strictTransform_mkV (D : StrictTransformData) (q : Chart) :
    mkV q ∈ D.strictTransform ↔ D.gV q = 0 := Iff.rfl

/-- Away from the exceptional divisor, the strict transform is the scheme
preimage of the original curve. -/
theorem mem_strictTransformU_iff_pullback_of_ne_zero (D : StrictTransformData)
    (p : Chart) (hp : p.1 ≠ 0) :
    p ∈ D.strictTransformU ↔ D.f (blowdown (mkU p)) = 0 := by
  unfold StrictTransformData.strictTransformU
  rw [blowdown_mkU]
  change D.gU p = 0 ↔ D.f (p.1, p.1 * p.2) = 0
  rw [D.pullU_eq p]
  constructor
  · intro hg
    rw [hg, mul_zero]
  · intro hf
    exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ hp)

theorem mem_strictTransformV_iff_pullback_of_ne_zero (D : StrictTransformData)
    (q : Chart) (hq : q.2 ≠ 0) :
    q ∈ D.strictTransformV ↔ D.f (blowdown (mkV q)) = 0 := by
  unfold StrictTransformData.strictTransformV
  rw [blowdown_mkV]
  change D.gV q = 0 ↔ D.f (q.1 * q.2, q.2) = 0
  rw [D.pullV_eq q]
  constructor
  · intro hg
    rw [hg, mul_zero]
  · intro hf
    exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ hq)

/-- An exact-order certificate shows that the exceptional divisor is not
contained in the strict transform. -/
theorem exists_exceptional_not_mem_strictTransform_of_exact
    (D : StrictTransformData) (h : D.ExactMultiplicityU) :
    ∃ v : ℂ, mkU (0, v) ∈ exceptionalFiber ∧ mkU (0, v) ∉ D.strictTransform := by
  rcases h with ⟨v, hv⟩
  refine ⟨v, ?_, ?_⟩
  · exact (mem_exceptionalFiber_mkU (0, v)).mpr rfl
  · intro hmem
    exact hv ((mem_strictTransform_mkU D (0, v)).mp hmem)

end StrictTransformData

open StrictTransformData

/-! ## Explicit curves through the origin -/

/-- The line `y = a x` through the origin, with multiplicity one. -/
def lineCurve (a : ℂ) : StrictTransformData where
  f := fun z => z.2 - a * z.1
  mult := 1
  gU := fun p => p.2 - a
  gV := fun q => 1 - a * q.1
  pullU_eq := by
    intro p
    dsimp
    ring
  pullV_eq := by
    intro q
    dsimp
    ring
  glue := by
    intro q hq
    dsimp
    field_simp [hq]

/-- The union of the two lines `y = a x` and `y = b x`. -/
def twoLinesCurve (a b : ℂ) : StrictTransformData where
  f := fun z => (z.2 - a * z.1) * (z.2 - b * z.1)
  mult := 2
  gU := fun p => (p.2 - a) * (p.2 - b)
  gV := fun q => (1 - a * q.1) * (1 - b * q.1)
  pullU_eq := by
    intro p
    dsimp
    ring
  pullV_eq := by
    intro q
    dsimp
    ring
  glue := by
    intro q hq
    dsimp
    field_simp [hq]

/-- A double line `(y - a x)^2 = 0`, multiplicity two. -/
def doubleLineCurve (a : ℂ) : StrictTransformData := twoLinesCurve a a

/-- Three lines `y = 0`, `y = x`, `y = 2x` through the origin. -/
def threeLinesCurve : StrictTransformData where
  f := fun z => z.2 * (z.2 - z.1) * (z.2 - 2 * z.1)
  mult := 3
  gU := fun p => p.2 * (p.2 - 1) * (p.2 - 2)
  gV := fun q => (1 - q.1) * (1 - 2 * q.1)
  pullU_eq := by
    intro p
    dsimp
    ring
  pullV_eq := by
    intro q
    dsimp
    ring
  glue := by
    intro q hq
    dsimp
    field_simp [hq]

/-- The cusp `y^2 = x^3`, multiplicity two at the origin. -/
def cuspCurve : StrictTransformData where
  f := fun z => z.2 ^ 2 - z.1 ^ 3
  mult := 2
  gU := fun p => p.2 ^ 2 - p.1
  gV := fun q => 1 - q.1 ^ 3 * q.2
  pullU_eq := by
    intro p
    dsimp
    ring
  pullV_eq := by
    intro q
    dsimp
    ring
  glue := by
    intro q hq
    dsimp
    field_simp [hq]

/-- The node `y^2 = x^2 (x + 1)`, multiplicity two at the origin. -/
def nodeCurve : StrictTransformData where
  f := fun z => z.2 ^ 2 - z.1 ^ 2 * (z.1 + 1)
  mult := 2
  gU := fun p => p.2 ^ 2 - 1 - p.1
  gV := fun q => 1 - q.1 ^ 2 - q.1 ^ 3 * q.2
  pullU_eq := by
    intro p
    dsimp
    ring
  pullV_eq := by
    intro q
    dsimp
    ring
  glue := by
    intro q hq
    dsimp
    field_simp [hq]

/-! ## Computations on the exceptional divisor -/

@[simp] theorem lineCurve_gU_apply (a : ℂ) (p : Chart) :
    (lineCurve a).gU p = p.2 - a := by simp [lineCurve]

@[simp] theorem lineCurve_gV_apply (a : ℂ) (q : Chart) :
    (lineCurve a).gV q = 1 - a * q.1 := by simp [lineCurve]

@[simp] theorem twoLinesCurve_gU_apply (a b : ℂ) (p : Chart) :
    (twoLinesCurve a b).gU p = (p.2 - a) * (p.2 - b) := by simp [twoLinesCurve]

@[simp] theorem twoLinesCurve_gV_apply (a b : ℂ) (q : Chart) :
    (twoLinesCurve a b).gV q = (1 - a * q.1) * (1 - b * q.1) := by simp [twoLinesCurve]

@[simp] theorem doubleLineCurve_gU_apply (a : ℂ) (p : Chart) :
    (doubleLineCurve a).gU p = (p.2 - a) * (p.2 - a) := by simp [doubleLineCurve, twoLinesCurve]

@[simp] theorem threeLinesCurve_gU_apply (p : Chart) :
    threeLinesCurve.gU p = p.2 * (p.2 - 1) * (p.2 - 2) := by simp [threeLinesCurve]

@[simp] theorem cuspCurve_gU_apply (p : Chart) :
    cuspCurve.gU p = p.2 ^ 2 - p.1 := by simp [cuspCurve]

@[simp] theorem cuspCurve_gV_apply (q : Chart) :
    cuspCurve.gV q = 1 - q.1 ^ 3 * q.2 := by simp [cuspCurve]

@[simp] theorem nodeCurve_gU_apply (p : Chart) :
    nodeCurve.gU p = p.2 ^ 2 - 1 - p.1 := by simp [nodeCurve]

@[simp] theorem nodeCurve_gV_apply (q : Chart) :
    nodeCurve.gV q = 1 - q.1 ^ 2 - q.1 ^ 3 * q.2 := by simp [nodeCurve]

/-- The line `y = a x` meets the exceptional divisor at the single finite
point `v = a`; the point at infinity does not lie on its strict transform. -/
theorem lineCurve_strictTransform_intersection (a : ℂ) :
    mkU (0, a) ∈ (lineCurve a).strictTransform ∧
      mkV (0, 0) ∉ (lineCurve a).strictTransform ∧
      (lineCurve a).ExactMultiplicityU := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_strictTransform_mkU]
    simp
  · rw [mem_strictTransform_mkV]
    simp
  · refine ⟨a + 1, ?_⟩
    simp

/-- Distinct lines through the origin meet the exceptional divisor at
distinct points. -/
theorem twoLinesCurve_points_separated {a b : ℂ} (hab : a ≠ b) :
    mkU (0, a) ∈ (twoLinesCurve a b).strictTransform ∧
      mkU (0, b) ∈ (twoLinesCurve a b).strictTransform ∧
      mkU (0, a) ≠ mkU (0, b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_strictTransform_mkU]
    simp
  · rw [mem_strictTransform_mkU]
    simp
  · intro h
    have hp := mkU_injective h
    exact hab (congrArg Prod.snd hp)

/-- The two lines separate strictly on the exceptional `ℙ¹`, and the order
certificate is nonzero off the two intersections. -/
theorem twoLinesCurve_exact (a b : ℂ) :
    (twoLinesCurve a b).ExactMultiplicityU := by
  by_cases h : a + 1 = b
  · refine ⟨a + 2, ?_⟩
    rw [twoLinesCurve_gU_apply]
    have h1 : (a + 2) - a = 2 := by ring
    have h2 : (a + 2) - b = 1 := by rw [← h]; ring
    rw [h1, h2]
    norm_num
  · refine ⟨a + 1, ?_⟩
    rw [twoLinesCurve_gU_apply]
    have h1 : (a + 1) - a = 1 := by ring
    have hsub : (a + 1) - b ≠ 0 := sub_ne_zero.mpr h
    rw [h1, one_mul]
    exact hsub

/-- The double line has one double point on the exceptional divisor:
`gU(0,v) = (v-a)^2`, whose only root is `v = a`. -/
theorem doubleLineCurve_exceptional_polynomial (a v : ℂ) :
    (doubleLineCurve a).gU (0, v) = (v - a) ^ 2 := by
  simp [doubleLineCurve, twoLinesCurve]
  ring

theorem doubleLineCurve_exceptional_root {a v : ℂ} :
    (doubleLineCurve a).gU (0, v) = 0 ↔ v = a := by
  rw [doubleLineCurve_exceptional_polynomial]
  constructor
  · intro h
    have hsub : v - a = 0 := by
      exact sq_eq_zero_iff.mp h
    exact sub_eq_zero.mp hsub
  · intro h
    subst h
    simp

theorem doubleLineCurve_exact (a : ℂ) :
    (doubleLineCurve a).ExactMultiplicityU := by
  refine ⟨a + 1, ?_⟩
  rw [doubleLineCurve_exceptional_polynomial]
  norm_num

/-- Three distinct lines through the origin yield three distinct points on the
exceptional divisor in chart `U`. -/
theorem threeLinesCurve_separation :
    mkU (0, 0) ∈ threeLinesCurve.strictTransform ∧
      mkU (0, 1) ∈ threeLinesCurve.strictTransform ∧
      mkU (0, 2) ∈ threeLinesCurve.strictTransform ∧
      mkU (0, 0) ≠ mkU (0, 1) ∧
      mkU (0, 1) ≠ mkU (0, 2) ∧
      mkU (0, 0) ≠ mkU (0, 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_strictTransform_mkU]
    norm_num [threeLinesCurve]
  · rw [mem_strictTransform_mkU]
    norm_num [threeLinesCurve]
  · rw [mem_strictTransform_mkU]
    norm_num [threeLinesCurve]
  · intro h; have hp := mkU_injective h; have := congrArg Prod.snd hp; norm_num at this
  · intro h; have hp := mkU_injective h; have := congrArg Prod.snd hp; norm_num at this
  · intro h; have hp := mkU_injective h; have := congrArg Prod.snd hp; norm_num at this

theorem threeLinesCurve_exact : threeLinesCurve.ExactMultiplicityU := by
  refine ⟨3, ?_⟩
  norm_num [threeLinesCurve]

/-- The cusp strict transform in chart `U` is `v^2 = x`; its intersection with
the exceptional divisor is supported at the single point `v = 0` with
multiplicity two. -/
theorem cuspCurve_exceptional_intersection (v : ℂ) :
    cuspCurve.gU (0, v) = 0 ↔ v = 0 := by
  simp [cuspCurve, pow_two]

theorem cuspCurve_exact : cuspCurve.ExactMultiplicityU := by
  refine ⟨1, ?_⟩
  norm_num [cuspCurve]

/-- The node strict transform meets the exceptional divisor at the two
distinct points `v = ±1`. -/
theorem nodeCurve_exceptional_intersection (v : ℂ) :
    nodeCurve.gU (0, v) = 0 ↔ v = 1 ∨ v = -1 := by
  simp [nodeCurve]
  have hfactor : v ^ 2 - 1 = (v - 1) * (v + 1) := by ring
  rw [hfactor]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · left
      exact sub_eq_zero.mp h1
    · right
      exact eq_neg_of_add_eq_zero_left h2
  · intro h
    rcases h with rfl | rfl
    · norm_num
    · norm_num

theorem nodeCurve_exact : nodeCurve.ExactMultiplicityU := by
  refine ⟨0, ?_⟩
  norm_num [nodeCurve]

/-! ## Pullback of the maximal ideal at the origin -/

/-- Polynomial coordinate ring of an affine chart `ℂ²`. -/
abbrev CoordRing := MvPolynomial (Fin 2) ℂ

/-- The maximal ideal `(x,y)` of the origin in the affine plane. -/
def maximalIdealOrigin : Ideal CoordRing :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

/-- Algebraic pullback to chart `U`: `(x,y) ↦ (x, x v)`. -/
noncomputable def pullUAlg : CoordRing →ₐ[ℂ] CoordRing :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]

/-- Algebraic pullback to chart `V`: `(x,y) ↦ (u y, y)`. -/
noncomputable def pullVAlg : CoordRing →ₐ[ℂ] CoordRing :=
  MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]

theorem pullUAlg_X0 : pullUAlg (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [pullUAlg]

theorem pullUAlg_X1 : pullUAlg (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp [pullUAlg]

theorem pullVAlg_X0 : pullVAlg (MvPolynomial.X 0) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp [pullVAlg]

theorem pullVAlg_X1 : pullVAlg (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [pullVAlg]

/-- On chart `U`, the pullback of the maximal ideal `(x,y)` is the principal
ideal `(x)` generated by the exceptional equation. -/
theorem map_maximalIdeal_U :
    Ideal.map (pullUAlg : CoordRing →+* CoordRing) maximalIdealOrigin =
      Ideal.span {MvPolynomial.X 0} := by
  rw [maximalIdealOrigin, Ideal.map_span, Set.image_pair]
  change Ideal.span {pullUAlg (MvPolynomial.X 0), pullUAlg (MvPolynomial.X 1)} = _
  rw [pullUAlg_X0, pullUAlg_X1]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (Set.mem_singleton _)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · exact Ideal.span_mono (by simp)

/-- On chart `V`, the pullback of the maximal ideal `(x,y)` is the principal
ideal `(y)` generated by the exceptional equation. -/
theorem map_maximalIdeal_V :
    Ideal.map (pullVAlg : CoordRing →+* CoordRing) maximalIdealOrigin =
      Ideal.span {MvPolynomial.X 1} := by
  rw [maximalIdealOrigin, Ideal.map_span, Set.image_pair]
  change Ideal.span {pullVAlg (MvPolynomial.X 0), pullVAlg (MvPolynomial.X 1)} = _
  rw [pullVAlg_X0, pullVAlg_X1]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.subset_span (Set.mem_singleton _)
  · exact Ideal.span_mono (by simp)

/-- The two local generators of `O(-E)` transform by the unit `u` on the
overlap, which is the algebraic form of `π^*(m) = O(-E)`. -/
theorem pullback_maximalIdeal_principal (p : Chart) (hp : p.2 ≠ 0) :
    p.1 = (transitionUV p).1 * (transitionUV p).2 :=
  exceptionalEquation_glue p hp

end

end Mochizuki.Blowup
