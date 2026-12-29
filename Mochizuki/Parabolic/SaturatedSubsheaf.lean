module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Complex.Basic
public import Mochizuki.Parabolic.SurfaceStability
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Saturation of submodules and torsion-free quotients

This module supplies the algebraic layer of Plan C, Step 2 for saturated
subsheaves.  Over an integral domain `R`, a submodule `S` of an `R`-module `M`
is saturated when `r • x ∈ S` with `r ≠ 0` forces `x ∈ S`.  Equivalently (and
this is the geometric condition `E/S` torsion-free), the quotient `M ⧸ S` has no
torsion.

The main declarations are:

* `saturation S`: the least saturated submodule containing `S`, consisting of
  elements `x` for which some `r ≠ 0` satisfies `r • x ∈ S`;
* `saturation_idem`, `isSaturated_saturation`, `saturation_mono`;
* `saturation_eq_self_iff_torsionFree_quotient`: `S` is saturated iff
  `M ⧸ S` is torsion-free;
* `quotient_saturation_isTorsionFree`: `M ⧸ saturation S` is torsion-free;
* `saturation_le_of_le_of_isSaturated`: the universal property of saturation;
* the saturated filtration induced by intersection on a submodule;
* the kernel criterion `isSaturated_ker` for a map into a torsion-free module;
* concrete saturated and non-saturated line/plane submodules of `ℂ[X]²` and
  `ℂ[X]³`, including the explicit saturation
  `saturation (ℂ[X]·(X, X²)) = ℂ[X]·(1, X)` and the rank jump at `X = 0`.

All results here are algebraic.  No existence of analytic subsheaves or
analytic stability is asserted.
-/

@[expose] public section

namespace Mochizuki.Parabolic.Saturated

open Polynomial

section GeneralAlgebra

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

/-- A submodule `S` is saturated if scalar multiplication by any nonzero
element cannot land in `S` from outside `S`. -/
def IsSaturated (S : Submodule R M) : Prop :=
  ∀ ⦃r : R⦄, r ≠ 0 → ∀ ⦃x : M⦄, r • x ∈ S → x ∈ S

/-- The saturation of `S`: all `x` for which `r • x ∈ S` for some nonzero
`r`.  This is the preimage of `S` under the localization map to the fraction
field, expressed without localization. -/
def saturation (S : Submodule R M) : Submodule R M where
  carrier := { x | ∃ r : R, r ≠ 0 ∧ r • x ∈ S }
  zero_mem' := ⟨1, one_ne_zero, by simpa using S.zero_mem⟩
  add_mem' := by
    rintro x y ⟨r, hr, hrx⟩ ⟨s, hs, hsy⟩
    refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
    have h : (r * s) • (x + y) = s • (r • x) + r • (s • y) := by
      rw [smul_add, mul_smul r s x, mul_smul r s y, smul_comm r s x]
    rw [h]
    exact S.add_mem (S.smul_mem s hrx) (S.smul_mem r hsy)
  smul_mem' := by
    rintro c x ⟨r, hr, hrx⟩
    refine ⟨r, hr, ?_⟩
    rw [smul_comm r c x]
    exact S.smul_mem c hrx

theorem subset_saturation (S : Submodule R M) : S ≤ saturation S := by
  intro x hx
  exact ⟨1, one_ne_zero, by simpa using hx⟩

theorem saturation_mono {S T : Submodule R M} (hST : S ≤ T) :
    saturation S ≤ saturation T := by
  rintro x ⟨r, hr, hrx⟩
  exact ⟨r, hr, hST hrx⟩

theorem saturation_idem (S : Submodule R M) :
    saturation (saturation S) = saturation S := by
  apply le_antisymm
  · rintro x ⟨r, hr, hrx⟩
    rcases hrx with ⟨s, hs, hsrx⟩
    refine ⟨s * r, mul_ne_zero hs hr, ?_⟩
    rwa [mul_smul]
  · exact subset_saturation (saturation S)

theorem isSaturated_iff_saturation_eq (S : Submodule R M) :
    IsSaturated S ↔ saturation S = S := by
  constructor
  · intro h
    apply le_antisymm
    · rintro x ⟨r, hr, hrx⟩
      exact h hr hrx
    · exact subset_saturation S
  · intro h r hr x hx
    have hx' : x ∈ saturation S := ⟨r, hr, hx⟩
    rwa [h] at hx'

theorem isSaturated_saturation (S : Submodule R M) : IsSaturated (saturation S) := by
  intro r hr x hx
  have hx' : x ∈ saturation (saturation S) := ⟨r, hr, hx⟩
  rwa [saturation_idem S] at hx'

theorem saturation_eq_self_of_isSaturated {S : Submodule R M} (hS : IsSaturated S) :
    saturation S = S := (isSaturated_iff_saturation_eq S).mp hS

theorem saturation_le_of_le_of_isSaturated {S T : Submodule R M} (hST : S ≤ T)
    (hT : IsSaturated T) : saturation S ≤ T := by
  rintro x ⟨r, hr, hrx⟩
  exact hT hr (hST hrx)

/-- The quotient by the saturation is torsion-free. -/
instance quotient_saturation_isTorsionFree (S : Submodule R M) :
    Module.IsTorsionFree R (M ⧸ saturation S) where
  isSMulRegular := by
    intro r hr x y hxy
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (p := saturation S) x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (p := saturation S) y
    change r • Submodule.Quotient.mk (p := saturation S) a =
      r • Submodule.Quotient.mk (p := saturation S) b at hxy
    rw [← Submodule.Quotient.mk_smul (p := saturation S),
      ← Submodule.Quotient.mk_smul (p := saturation S)] at hxy
    have hmem : r • (a - b) ∈ saturation S := by
      have h := (Submodule.Quotient.eq (p := saturation S)).mp hxy
      simpa only [smul_sub] using h
    have hab : a - b ∈ saturation S := isSaturated_saturation S hr.ne_zero hmem
    exact (Submodule.Quotient.eq (p := saturation S)).mpr hab

/-- `S` is saturated precisely when `M ⧸ S` is torsion-free. -/
theorem saturation_eq_self_iff_torsionFree_quotient (S : Submodule R M) :
    saturation S = S ↔ Module.IsTorsionFree R (M ⧸ S) := by
  constructor
  · intro h
    haveI : Module.IsTorsionFree R (M ⧸ saturation S) :=
      quotient_saturation_isTorsionFree S
    rwa [h] at this
  · intro hTF
    letI : Module.IsTorsionFree R (M ⧸ S) := hTF
    apply le_antisymm
    · rintro x ⟨r, hr, hrx⟩
      have hzero : Submodule.Quotient.mk (p := S) (r • x) = 0 :=
        (Submodule.Quotient.mk_eq_zero S).mpr hrx
      rw [Submodule.Quotient.mk_smul] at hzero
      have hx0 : Submodule.Quotient.mk (p := S) x = 0 :=
        (IsRegular.of_ne_zero hr).smul_eq_zero_iff_right.mp hzero
      exact (Submodule.Quotient.mk_eq_zero S).mp hx0
    · exact subset_saturation S

theorem isSaturated_iff_torsionFree_quotient (S : Submodule R M) :
    IsSaturated S ↔ Module.IsTorsionFree R (M ⧸ S) := by
  rw [isSaturated_iff_saturation_eq, saturation_eq_self_iff_torsionFree_quotient]

/-- Intersections of saturated submodules are saturated. -/
theorem isSaturated_inf {S T : Submodule R M} (hS : IsSaturated S)
    (hT : IsSaturated T) : IsSaturated (S ⊓ T) := by
  intro r hr x hx
  exact ⟨hS hr hx.1, hT hr hx.2⟩

theorem isSaturated_iInf {ι : Type*} {F : ι → Submodule R M}
    (hF : ∀ i, IsSaturated (F i)) : IsSaturated (⨅ i, F i) := by
  intro r hr x hx
  rw [Submodule.mem_iInf] at hx ⊢
  intro i
  exact hF i hr (hx i)

/-- Kernels of maps into torsion-free modules are saturated. -/
theorem isSaturated_ker {N : Type*} [AddCommGroup N] [Module R N]
    [Module.IsTorsionFree R N] (f : M →ₗ[R] N) : IsSaturated f.ker := by
  intro r hr x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have h : r • f x = 0 := by
    rw [← map_smul, hx]
  exact (IsRegular.of_ne_zero hr).smul_eq_zero_iff_right.mp h

/-- A saturated filtration on an `R`-module. -/
structure SaturatedFiltration (R : Type*) (M : Type*) [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] where
  step : ℝ → Submodule R M
  mono : Monotone step
  saturated : ∀ t, IsSaturated (step t)

/-- The induced filtration on a submodule is given by intersection with the
steps, i.e. by `comap` along the subtype inclusion.  Each induced step is again
saturated in the submodule. -/
def SaturatedFiltration.induced (F : SaturatedFiltration R M) (S : Submodule R M) :
    SaturatedFiltration R S where
  step t := (F.step t).comap S.subtype
  mono t u h := Submodule.comap_mono (F.mono h)
  saturated t := by
    intro r hr x hx
    exact F.saturated t hr hx

theorem SaturatedFiltration.induced_step (F : SaturatedFiltration R M)
    (S : Submodule R M) (t : ℝ) :
    (F.induced S).step t = (F.step t).comap S.subtype := rfl

end GeneralAlgebra



noncomputable section PolynomialModels

/-- The coordinate ring of the affine line, used as a concrete lattice model
for saturated subsheaves on a chart. -/
abbrev Poly : Type := Polynomial ℂ

/-- Rank-two free module over `ℂ[X]`. -/
abbrev Vec2 : Type := Fin 2 → Poly

/-- Rank-three free module over `ℂ[X]`. -/
abbrev Vec3 : Type := Fin 3 → Poly

/-- Coordinate vector `(a, b)` in `ℂ[X]²`. -/
def v2 (a b : Poly) : Vec2 := ![a, b]

/-- Coordinate vector `(a, b, c)` in `ℂ[X]³`. -/
def v3 (a b c : Poly) : Vec3 := ![a, b, c]

@[simp] theorem v2_zero (a b : Poly) : v2 a b 0 = a := rfl
@[simp] theorem v2_one (a b : Poly) : v2 a b 1 = b := rfl
@[simp] theorem v3_zero (a b c : Poly) : v3 a b c 0 = a := rfl
@[simp] theorem v3_one (a b c : Poly) : v3 a b c 1 = b := rfl
@[simp] theorem v3_two (a b c : Poly) : v3 a b c 2 = c := rfl

/-- `X` is not zero in the coordinate ring `ℂ[X]`. -/
theorem polyX_ne_zero : (X : Poly) ≠ 0 := Polynomial.X_ne_zero (R := ℂ)

/-- The rank-one `ℂ[X]`-submodule generated by `(a, b)`. -/
def line (a b : Poly) : Submodule Poly Vec2 := Submodule.span Poly {v2 a b}

theorem mem_line_iff {a b : Poly} {v : Vec2} :
    v ∈ line a b ↔ ∃ c : Poly, c • v2 a b = v := by
  rw [line]
  exact Submodule.mem_span_singleton

theorem v2_mul_smul (c : Poly) (a b : Poly) :
    c • v2 a b = v2 (c * a) (c * b) := by
  funext i
  fin_cases i <;> simp

/-- The linear functional `(x, y) ↦ b x - a y`, whose kernel is the line
generated by `(a, b)` when `(a, b)` is unimodular. -/
def bezoutMap (a b : Poly) : Vec2 →ₗ[Poly] Poly where
  toFun w := b * w 0 - a * w 1
  map_add' x y := by
    change b * (x 0 + y 0) - a * (x 1 + y 1) =
      (b * x 0 - a * x 1) + (b * y 0 - a * y 1)
    ring
  map_smul' c x := by
    change b * (c * x 0) - a * (c * x 1) = c * (b * x 0 - a * x 1)
    ring

theorem ker_bezoutMap_eq_line {a b : Poly} {u v : Poly} (huv : u * a + v * b = 1) :
    (bezoutMap a b).ker = line a b := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker] at hw
    have hbw : b * w 0 = a * w 1 := sub_eq_zero.mp hw
    let c : Poly := u * w 0 + v * w 1
    have h0 : w 0 = c * a := by
      have hterm : v * b * w 0 = v * a * w 1 := by
        calc
          v * b * w 0 = v * (b * w 0) := by ring
          _ = v * (a * w 1) := by rw [hbw]
          _ = v * a * w 1 := by ring
      calc
        w 0 = (u * a + v * b) * w 0 := by rw [huv, one_mul]
        _ = u * a * w 0 + v * b * w 0 := by ring
        _ = u * a * w 0 + v * a * w 1 := by rw [hterm]
        _ = c * a := by ring
    have h1 : w 1 = c * b := by
      have hterm : u * a * w 1 = u * b * w 0 := by
        calc
          u * a * w 1 = u * (a * w 1) := by ring
          _ = u * (b * w 0) := by rw [← hbw]
          _ = u * b * w 0 := by ring
      calc
        w 1 = (u * a + v * b) * w 1 := by rw [huv, one_mul]
        _ = u * a * w 1 + v * b * w 1 := by ring
        _ = u * b * w 0 + v * b * w 1 := by rw [hterm]
        _ = c * b := by ring
    refine (mem_line_iff).mpr ⟨c, ?_⟩
    rw [v2_mul_smul]
    funext i
    fin_cases i
    · simp [h0]
    · simp [h1]
  · intro w hw
    rw [LinearMap.mem_ker]
    rcases (mem_line_iff).mp hw with ⟨c, rfl⟩
    rw [v2_mul_smul]
    simp only [bezoutMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [v2_zero, v2_one]
    ring

/-- A line with a Bezout certificate is saturated. -/
theorem isSaturated_line_of_bezout {a b : Poly} (h : ∃ u v : Poly, u * a + v * b = 1) :
    IsSaturated (line a b) := by
  rcases h with ⟨u, v, huv⟩
  rw [← ker_bezoutMap_eq_line (a := a) (b := b) (u := u) (v := v) huv]
  exact isSaturated_ker (bezoutMap a b)

theorem saturation_line_of_bezout {a b : Poly} (h : ∃ u v : Poly, u * a + v * b = 1) :
    saturation (line a b) = line a b :=
  saturation_eq_self_of_isSaturated (isSaturated_line_of_bezout h)

/-- Explicit saturation of `ℂ[X]·(X, 0)` inside `ℂ[X]²`. -/
theorem saturation_line_X_zero : saturation (line X 0) = line 1 0 := by
  apply le_antisymm
  · rintro v ⟨r, hr, hrv⟩
    rcases (mem_line_iff).mp hrv with ⟨q, hq⟩
    have hcoord : q * (0 : Poly) = r * v 1 := by
      have h := congr_fun hq 1
      simpa only [Pi.smul_apply, smul_eq_mul, v2_one] using h
    have hr1 : r * v 1 = 0 := by
      rw [mul_zero] at hcoord
      exact hcoord.symm
    have hv1 : v 1 = 0 :=
      (IsRegular.of_ne_zero hr).smul_eq_zero_iff_right.mp hr1
    refine (mem_line_iff).mpr ⟨v 0, ?_⟩
    rw [v2_mul_smul]
    funext i
    fin_cases i
    · simp
    · simp [hv1]
  · intro v hv
    rcases (mem_line_iff).mp hv with ⟨c, hc⟩
    refine ⟨X, polyX_ne_zero, ?_⟩
    rw [mem_line_iff]
    refine ⟨c, ?_⟩
    rw [← hc]
    funext i
    fin_cases i <;> simp [v2] <;> ring

/-- Explicit saturation of `ℂ[X]·(X, X²)` inside `ℂ[X]²`: division by `X`. -/
theorem saturation_line_X_X2 : saturation (line X (X ^ 2)) = line 1 X := by
  apply le_antisymm
  · rintro v ⟨r, hr, hrv⟩
    rcases (mem_line_iff).mp hrv with ⟨q, hq⟩
    have hcoord0 := congr_fun hq 0
    have hcoord1 := congr_fun hq 1
    have h0 : q * X = r * v 0 := by
      simpa only [Pi.smul_apply, smul_eq_mul, v2_zero] using hcoord0
    have h1 : q * X ^ 2 = r * v 1 := by
      simpa only [Pi.smul_apply, smul_eq_mul, v2_one] using hcoord1
    have hv1 : v 1 = v 0 * X := by
      apply mul_left_cancel₀ hr
      calc
        r * v 1 = q * X ^ 2 := h1.symm
        _ = (q * X) * X := by ring
        _ = (r * v 0) * X := by rw [h0]
        _ = r * (v 0 * X) := by ring
    refine (mem_line_iff).mpr ⟨v 0, ?_⟩
    rw [v2_mul_smul]
    funext i
    fin_cases i
    · simp
    · simp [hv1]
  · intro v hv
    rcases (mem_line_iff).mp hv with ⟨c, hc⟩
    refine ⟨X, polyX_ne_zero, ?_⟩
    rw [mem_line_iff]
    refine ⟨c, ?_⟩
    rw [← hc]
    funext i
    fin_cases i <;> simp [v2] <;> ring

/-- The coordinate axis submodule `ℂ[X]·(X,0) + ℂ[X]·(0,X)` is not saturated:
its saturation is all of `ℂ[X]²`. -/
def axisSpan : Submodule Poly Vec2 :=
  Submodule.span Poly {v2 X 0, v2 0 X}

theorem saturation_axisSpan : saturation axisSpan = ⊤ := by
  have h10 : v2 (1 : Poly) 0 ∈ saturation axisSpan := by
    refine ⟨X, polyX_ne_zero, ?_⟩
    have hmem : v2 X 0 ∈ axisSpan := Submodule.subset_span (by simp)
    have hX : (X : Poly) • v2 (1 : Poly) 0 = v2 (X : Poly) 0 := by
      funext i; fin_cases i <;> simp
    rwa [hX]
  have h01 : v2 (0 : Poly) 1 ∈ saturation axisSpan := by
    refine ⟨X, polyX_ne_zero, ?_⟩
    have hmem : v2 0 X ∈ axisSpan := Submodule.subset_span (by simp)
    have hX : (X : Poly) • v2 (0 : Poly) 1 = v2 0 (X : Poly) := by
      funext i; fin_cases i <;> simp
    rwa [hX]
  apply top_unique
  intro x _
  have hx : x = x 0 • v2 (1 : Poly) 0 + x 1 • v2 (0 : Poly) 1 := by
    funext i; fin_cases i <;> simp
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ h10) (Submodule.smul_mem _ _ h01)

/-- `(1, 0)` is not in the proper submodule `ℂ[X]·(X, 0)`. -/
theorem not_mem_line_X_zero : v2 (1 : Poly) 0 ∉ line X 0 := by
  intro h
  rcases (mem_line_iff).mp h with ⟨c, hc⟩
  have hcoord := congr_fun hc 0
  have h0 : c * X = 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, v2_zero, v2_one] using hcoord
  have heval := congr_arg (Polynomial.eval (0 : ℂ)) h0
  simp at heval

theorem not_isSaturated_line_X_zero : ¬ IsSaturated (line X 0) := by
  intro hsat
  have hX : (X : Poly) • v2 (1 : Poly) 0 ∈ line (X : Poly) 0 := by
    have hXeq : (X : Poly) • v2 (1 : Poly) 0 = v2 (X : Poly) 0 := by
      funext i; fin_cases i <;> simp
    rw [hXeq]
    exact (mem_line_iff).mpr ⟨1, by simp⟩
  exact not_mem_line_X_zero (hsat polyX_ne_zero hX)

/-- A concrete quotient which is not torsion-free, because the line is not
saturated. -/
theorem not_torsionFree_quotient_line_X_zero :
    ¬ Module.IsTorsionFree Poly (Vec2 ⧸ line X 0) := by
  intro hTF
  exact not_isSaturated_line_X_zero
    ((isSaturated_iff_torsionFree_quotient (line X 0)).mpr hTF)

/-- The quotient by a saturated line is torsion-free. -/
instance torsionFree_quotient_line_one_X2 : Module.IsTorsionFree Poly (Vec2 ⧸ line 1 (X ^ 2)) := by
  have h : saturation (line 1 (X ^ 2)) = line 1 (X ^ 2) :=
    saturation_line_of_bezout ⟨1, 0, by simp⟩
  rw [← h]
  infer_instance

/-- A saturated rank-two submodule of `ℂ[X]³`, represented as the kernel of
`c - X b`. -/
def planeSubmodule : Submodule Poly Vec3 :=
  Submodule.span Poly {v3 1 0 0, v3 0 1 X}

def planeMap : Vec3 →ₗ[Poly] Poly where
  toFun w := w 2 - X * w 1
  map_add' x y := by
    change (x 2 + y 2) - X * (x 1 + y 1) = (x 2 - X * x 1) + (y 2 - X * y 1)
    ring
  map_smul' c x := by
    change c * x 2 - X * (c * x 1) = c * (x 2 - X * x 1)
    ring

theorem ker_planeMap_eq_planeSubmodule : planeMap.ker = planeSubmodule := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker] at hw
    have h2 : w 2 = X * w 1 := sub_eq_zero.mp hw
    have hw_eq : w = w 0 • v3 1 0 0 + w 1 • v3 0 1 X := by
      funext i
      fin_cases i <;> simp [h2]
      ring
    rw [hw_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · unfold planeSubmodule
    rw [Submodule.span_le]
    rintro w (rfl | rfl)
    · simp [planeMap, v3]
    · simp [planeMap, v3]

theorem isSaturated_planeSubmodule : IsSaturated planeSubmodule := by
  rw [← ker_planeMap_eq_planeSubmodule]
  exact isSaturated_ker planeMap

/-- A saturated rank-two subsheaf test object in rank three. -/
instance torsionFree_quotient_planeSubmodule :
    Module.IsTorsionFree Poly (Vec3 ⧸ planeSubmodule) :=
  (isSaturated_iff_torsionFree_quotient planeSubmodule).mp isSaturated_planeSubmodule


/-- Evaluation of a rank-two polynomial vector at a point `c : ℂ`, as a
`ℂ`-linear map (the ring `ℂ[X]` acts on the source, and ℂ-linearity is the
restriction of scalars). -/
def evalVec (c : ℂ) : Vec2 →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v i := Polynomial.eval c (v i)
  map_add' v w := by
    funext i
    simp
  map_smul' a v := by
    funext i
    simp [Algebra.smul_def, Polynomial.eval_mul]

@[simp] theorem evalVec_apply (c : ℂ) (v : Vec2) (i : Fin 2) :
    evalVec c v i = Polynomial.eval c (v i) := rfl

theorem evalVec_poly_smul (c : ℂ) (q : Poly) (v : Vec2) :
    evalVec c (q • v) = Polynomial.eval c q • evalVec c v := by
  funext i
  simp [Algebra.smul_def, Polynomial.eval_mul, mul_comm]

theorem evalVec_v2 (c : ℂ) (a b : Poly) :
    evalVec c (v2 a b) = ![Polynomial.eval c a, Polynomial.eval c b] := by
  funext i; fin_cases i <;> simp [evalVec, v2]

/-- The fibre at `c : ℂ` of a `ℂ[X]`-submodule of `ℂ[X]²`.  Restriction of
scalars turns the lattice into a `ℂ`-vector space, and `evalVec` maps it to
the fibre `ℂ²`. -/
def fibreAt (c : ℂ) (S : Submodule Poly Vec2) : Submodule ℂ (Fin 2 → ℂ) :=
  Submodule.map (evalVec c) (Submodule.restrictScalars ℂ S)

theorem mem_fibreAt {c : ℂ} {S : Submodule Poly Vec2} {w : Fin 2 → ℂ} :
    w ∈ fibreAt c S ↔ ∃ v ∈ S, evalVec c v = w := by
  unfold fibreAt
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, (Submodule.restrictScalars_mem ℂ S v).mp hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, (Submodule.restrictScalars_mem ℂ S v).mpr hv, rfl⟩

theorem fibreAt_line (c : ℂ) (a b : Poly) :
    fibreAt c (line a b) = Submodule.span ℂ {evalVec c (v2 a b)} := by
  apply le_antisymm
  · intro w hw
    rw [mem_fibreAt] at hw
    rcases hw with ⟨v, hv, rfl⟩
    rcases (mem_line_iff).mp hv with ⟨q, rfl⟩
    have h : evalVec c (q • v2 a b) = Polynomial.eval c q • evalVec c (v2 a b) :=
      evalVec_poly_smul c q (v2 a b)
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have hmem : evalVec c (v2 a b) ∈ fibreAt c (line a b) := by
      rw [mem_fibreAt]
      refine ⟨v2 a b, ?_, rfl⟩
      exact (mem_line_iff).mpr ⟨1, by simp⟩
    exact hmem

/-- A vector in the fibre of a Bezout line is nonzero. -/
theorem evalVec_v2_ne_zero_of_bezout {c : ℂ} {a b u v : Poly}
    (huv : u * a + v * b = 1) :
    evalVec c (v2 a b) ≠ 0 := by
  intro hw
  have h0 : Polynomial.eval c a = 0 := by
    have := congr_fun hw 0
    simpa [evalVec, v2] using this
  have h1 : Polynomial.eval c b = 0 := by
    have := congr_fun hw 1
    simpa [evalVec, v2] using this
  have heval := congr_arg (Polynomial.eval c) huv
  have h01 : (0 : ℂ) = 1 := by
    simpa [h0, h1] using heval
  exact zero_ne_one h01

/-- The fibre of a Bezout line is one-dimensional. -/
theorem fibreAt_line_finrank {a b : Poly} (h : ∃ u v : Poly, u * a + v * b = 1)
    (c : ℂ) : Module.finrank ℂ (fibreAt c (line a b)) = 1 := by
  rcases h with ⟨u, v, huv⟩
  rw [fibreAt_line]
  exact finrank_span_singleton (evalVec_v2_ne_zero_of_bezout (c := c) huv)

/-- A non-saturated line has fibre dimension zero at `X = 0`: the generator
`(X, X²)` evaluates to zero there. -/
theorem fibreAt_zero_line_X_X2 : fibreAt (0 : ℂ) (line X (X ^ 2)) = ⊥ := by
  rw [fibreAt_line]
  have h0 : evalVec (0 : ℂ) (v2 (X : Poly) (X ^ 2)) = 0 := by
    funext i
    fin_cases i <;> simp [evalVec, v2]
  rw [h0]
  simp

/-- The saturated line `ℂ[X]·(1, X)` has fibre dimension one at `X = 0`, so
saturation repairs the rank drop. -/
theorem fibreAt_zero_line_one_X_ne_bot : fibreAt (0 : ℂ) (line 1 X) ≠ ⊥ := by
  intro hbot
  have hmem : evalVec (0 : ℂ) (v2 (1 : Poly) X) ∈ fibreAt (0 : ℂ) (line 1 X) := by
    rw [mem_fibreAt]
    refine ⟨v2 1 X, ?_, rfl⟩
    exact (mem_line_iff).mpr ⟨1, by simp⟩
  rw [hbot] at hmem
  have hz : evalVec (0 : ℂ) (v2 (1 : Poly) X) = 0 := by simpa using hmem
  have hcoord := congr_fun hz 0
  simp [evalVec, v2] at hcoord

/-- The fibre of the non-saturated line has dimension zero, while its
saturation has dimension one at the same point. -/
theorem fibre_rank_jump_line_X_X2 :
    Module.finrank ℂ (fibreAt (0 : ℂ) (line X (X ^ 2))) = 0 ∧
      Module.finrank ℂ (fibreAt (0 : ℂ) (saturation (line X (X ^ 2)))) = 1 := by
  constructor
  · rw [fibreAt_zero_line_X_X2]; simp
  · rw [saturation_line_X_X2]
    exact fibreAt_line_finrank ⟨1, 0, by simp⟩ 0


/-- The intersection of the two saturated coordinate lines `ℂ[X]·(1,0)` and
`ℂ[X]·(1,X)` is zero as a module, although their fibres at `X = 0` coincide.
This is the chart-level reason Plan C uses intersection after restriction to
the divisor, not the restriction of the module intersection. -/
theorem line_one_zero_inf_line_one_X : line (1 : Poly) 0 ⊓ line (1 : Poly) X = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  rcases Submodule.mem_inf.mp hv with ⟨hv0, hvX⟩
  rcases (mem_line_iff).mp hv0 with ⟨c, hc⟩
  rcases (mem_line_iff).mp hvX with ⟨d, hd⟩
  have hEq : c • v2 (1 : Poly) 0 = d • v2 (1 : Poly) X := by
    rw [hc, hd]
  have h0 := congr_fun hEq 0
  have h1 := congr_fun hEq 1
  have hc_eq : c = d := by
    simpa [v2, smul_eq_mul] using h0
  have hdX : d * X = 0 := by
    have : (0 : Poly) = d * X := by
      simpa [v2, smul_eq_mul] using h1
    exact this.symm
  have hd0 : d = 0 := by
    rcases mul_eq_zero.mp hdX with h | h
    · exact h
    · exact (polyX_ne_zero h).elim
  have hc0 : c = 0 := by rw [hc_eq, hd0]
  rw [← hc, hc0]
  simp

/-- The fibres at `X = 0` of `ℂ[X]·(1,0)` and `ℂ[X]·(1,X)` are equal. -/
theorem fibreAt_zero_line_one_zero_eq_line_one_X :
    fibreAt (0 : ℂ) (line (1 : Poly) 0) =
      fibreAt (0 : ℂ) (line (1 : Poly) X) := by
  rw [fibreAt_line, fibreAt_line]
  have h : evalVec (0 : ℂ) (v2 (1 : Poly) 0) =
      evalVec (0 : ℂ) (v2 (1 : Poly) X) := by
    funext i
    fin_cases i <;> simp [evalVec, v2]
  rw [h]

/-- Both fibre lines above are one-dimensional. -/
theorem fibreAt_zero_line_one_zero_finrank :
    Module.finrank ℂ (fibreAt (0 : ℂ) (line (1 : Poly) 0)) = 1 :=
  fibreAt_line_finrank ⟨1, 0, by simp⟩ 0

/-- `⊥` is saturated in `ℂ[X]²`, since the free module is torsion-free. -/
theorem isSaturated_bot_vec2 : IsSaturated (⊥ : Submodule Poly Vec2) := by
  intro r hr x hx
  rw [Submodule.mem_bot] at hx ⊢
  funext i
  fin_cases i
  · have h : r * x 0 = 0 := congr_fun hx 0
    exact (IsRegular.of_ne_zero hr).smul_eq_zero_iff_right.mp (by simpa [smul_eq_mul] using h)
  · have h : r * x 1 = 0 := congr_fun hx 1
    exact (IsRegular.of_ne_zero hr).smul_eq_zero_iff_right.mp (by simpa [smul_eq_mul] using h)

theorem isSaturated_top_vec2 : IsSaturated (⊤ : Submodule Poly Vec2) := by
  intro r hr x hx
  exact Submodule.mem_top

/-- A concrete saturated two-step filtration on `ℂ[X]²` with initial
saturated submodule `T` and jump at `t > 0`. -/
def concreteTwoStepFiltration (T : Submodule Poly Vec2) (hT : IsSaturated T)
    (t : ℝ) (ht : 0 < t) : SaturatedFiltration Poly Vec2 where
  step s := if s < 0 then ⊥ else if s < t then T else ⊤
  mono := by
    intro s u h
    dsimp only
    by_cases hs : s < 0
    · rw [if_pos hs]
      exact bot_le
    have hu0 : ¬ u < 0 := not_lt.mpr ((not_lt.mp hs).trans h)
    rw [if_neg hs, if_neg hu0]
    by_cases hut : u < t
    · rw [if_pos hut]
      have hst : s < t := lt_of_le_of_lt h hut
      rw [if_pos hst]
    · rw [if_neg hut]
      exact le_top
  saturated := by
    intro s
    by_cases hs : s < 0
    · rw [if_pos hs]
      exact isSaturated_bot_vec2
    rw [if_neg hs]
    by_cases hst : s < t
    · rw [if_pos hst]
      exact hT
    · rw [if_neg hst]
      exact isSaturated_top_vec2

theorem concreteTwoStepFiltration_step_zero (T : Submodule Poly Vec2)
    (hT : IsSaturated T) (t : ℝ) (ht : 0 < t) :
    (concreteTwoStepFiltration T hT t ht).step 0 = T := by
  simp [concreteTwoStepFiltration, ht]

/-- The induced saturated filtration on `S = ℂ[X]·(1,0)` from the concrete
filtration with initial step `T = ℂ[X]·(1,X)` has step zero equal to the
intersection `T ∩ S = ⊥`. -/
theorem concreteTwoStepFiltration_induced_step_zero :
    ((concreteTwoStepFiltration (line (1 : Poly) X)
        (isSaturated_line_of_bezout ⟨1, 0, by simp⟩) (1 / 2) (by norm_num)).induced
          (line (1 : Poly) 0)).step 0 = ⊥ := by
  rw [SaturatedFiltration.induced_step]
  rw [concreteTwoStepFiltration_step_zero]
  -- comap along subtype of the intersection
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hxM : (x : Vec2) ∈ line (1 : Poly) X := hx
  have hxS : (x : Vec2) ∈ line (1 : Poly) 0 := x.2
  have hxInf : (x : Vec2) ∈ line (1 : Poly) 0 ⊓ line (1 : Poly) X := ⟨hxS, hxM⟩
  rw [line_one_zero_inf_line_one_X] at hxInf
  have hx0 : (x : Vec2) = 0 := by simpa using hxInf
  exact Subtype.ext hx0

/-- The plane subsheaf map is surjective. -/
theorem planeMap_surjective : Function.Surjective planeMap := by
  intro c
  refine ⟨v3 0 0 c, ?_⟩
  simp [planeMap, v3]

theorem planeSubmodule_ne_bot : planeSubmodule ≠ ⊥ := by
  intro h
  have hmem : v3 (1 : Poly) 0 0 ∈ planeSubmodule :=
    Submodule.subset_span (by simp)
  rw [h] at hmem
  have hzero : v3 (1 : Poly) 0 0 = 0 := by simpa using hmem
  have hcoord := congr_fun hzero 0
  simp [v3] at hcoord

theorem planeSubmodule_ne_top : planeSubmodule ≠ ⊤ := by
  intro h
  have hmem : v3 (0 : Poly) 0 1 ∈ planeMap.ker := by
    rw [ker_planeMap_eq_planeSubmodule, h]
    exact Submodule.mem_top
  rw [LinearMap.mem_ker] at hmem
  simp [planeMap, v3] at hmem

end PolynomialModels

end Mochizuki.Parabolic.Saturated
