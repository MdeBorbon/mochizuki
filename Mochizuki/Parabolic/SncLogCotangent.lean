module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic

/-!
# The logarithmic cotangent module on a two-coordinate SNC chart

Let `R` be a commutative ring with two coordinate functions `z, w : R`.
The free module of logarithmic one-forms on the two-coordinate chart is

  `Ω¹(log D) = R · dz/z ⊕ R · dw/w ≃ R × R`,

where `D = {z w = 0}`.  An element `(B₁, B₂)` represents
`B₁ dz/z + B₂ dw/w`.

The ordinary holomorphic one-forms `C₁ dz + C₂ dw` map into this module by
`(C₁, C₂) ↦ (z C₁, w C₂)`, since `dz = z · dz/z` and `dw = w · dw/w`.
The two residues along the components `D₁ = {z = 0}` and `D₂ = {w = 0}` are
reduction of the coefficients modulo `(z)` and `(w)`.

The main result `range_toRegular_eq_ker_residuePair` is the exactness of

  `0 → R² --toRegular--> R² --residuePair--> R/(z) × R/(w) → 0`

at the middle term over an arbitrary commutative ring, with injectivity under
non-zero-divisor hypotheses and surjectivity of the residue map.  This is the
local algebraic residue sequence for `Ω¹_X(log D)` (Plan B item 4).
-/

@[expose] public section

namespace Mochizuki

noncomputable section

/-- The free `R`-module of logarithmic one-forms `B₁ dz/z + B₂ dw/w` on a
two-coordinate SNC chart over `R`.  It is definitionally `R × R`. -/
abbrev LogForm2 (R : Type*) [CommRing R] := R × R

/-- The logarithmic basis vector `dz/z`. -/
def logBasisZ (R : Type*) [CommRing R] : LogForm2 R := (1, 0)

/-- The logarithmic basis vector `dw/w`. -/
def logBasisW (R : Type*) [CommRing R] : LogForm2 R := (0, 1)

@[simp] theorem logBasisZ_fst (R : Type*) [CommRing R] : (logBasisZ R).1 = 1 := rfl
@[simp] theorem logBasisZ_snd (R : Type*) [CommRing R] : (logBasisZ R).2 = 0 := rfl
@[simp] theorem logBasisW_fst (R : Type*) [CommRing R] : (logBasisW R).1 = 0 := rfl
@[simp] theorem logBasisW_snd (R : Type*) [CommRing R] : (logBasisW R).2 = 1 := rfl

/-- Every logarithmic one-form has the unique expression
`B₁ · dz/z + B₂ · dw/w`. -/
theorem logForm2_decompose {R : Type*} [CommRing R] (ω : LogForm2 R) :
    ω = ω.1 • logBasisZ R + ω.2 • logBasisW R := by
  ext <;> simp

/-- The inclusion of ordinary (regular) one-forms `C₁ dz + C₂ dw` into
logarithmic one-forms, written in the logarithmic frame as
`(C₁, C₂) ↦ (z C₁, w C₂)`. -/
def toRegular {R : Type*} [CommRing R] (z w : R) :
    LogForm2 R →ₗ[R] LogForm2 R where
  toFun C := (z * C.1, w * C.2)
  map_add' := by
    intro C D
    ext <;> simp [mul_add]
  map_smul' := by
    intro r C
    ext <;> simp [mul_left_comm]

@[simp] theorem toRegular_apply {R : Type*} [CommRing R] (z w : R) (C : LogForm2 R) :
    toRegular z w C = (z * C.1, w * C.2) := rfl

/-- First residue map: coefficient of `dz/z` modulo `(z)`. -/
def residueZ {R : Type*} [CommRing R] (z : R) :
    LogForm2 R →ₗ[R] (R ⧸ Ideal.span {z}) :=
  (Submodule.mkQ (Ideal.span {z})).comp (LinearMap.fst R R R)

/-- Second residue map: coefficient of `dw/w` modulo `(w)`. -/
def residueW {R : Type*} [CommRing R] (w : R) :
    LogForm2 R →ₗ[R] (R ⧸ Ideal.span {w}) :=
  (Submodule.mkQ (Ideal.span {w})).comp (LinearMap.snd R R R)

/-- The pair of residues along the two components of the normal-crossing
divisor. -/
def residuePair {R : Type*} [CommRing R] (z w : R) :
    LogForm2 R →ₗ[R] (R ⧸ Ideal.span {z}) × (R ⧸ Ideal.span {w}) :=
  (residueZ z).prod (residueW w)

@[simp] theorem residueZ_apply {R : Type*} [CommRing R] (z : R) (B : LogForm2 R) :
    residueZ z B = Ideal.Quotient.mk (Ideal.span {z}) B.1 := rfl

@[simp] theorem residueW_apply {R : Type*} [CommRing R] (w : R) (B : LogForm2 R) :
    residueW w B = Ideal.Quotient.mk (Ideal.span {w}) B.2 := rfl

@[simp] theorem residuePair_apply {R : Type*} [CommRing R] (z w : R) (B : LogForm2 R) :
    residuePair z w B =
      (Ideal.Quotient.mk (Ideal.span {z}) B.1,
        Ideal.Quotient.mk (Ideal.span {w}) B.2) := rfl

/-- Residues of a regular form vanish: `dz = z · dz/z` and `dw = w · dw/w`. -/
theorem residuePair_toRegular {R : Type*} [CommRing R] (z w : R) (C : LogForm2 R) :
    residuePair z w (toRegular z w C) = 0 := by
  apply Prod.ext
  · change Ideal.Quotient.mk (Ideal.span {z}) (z * C.1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right z C.1)
  · change Ideal.Quotient.mk (Ideal.span {w}) (w * C.2) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right w C.2)

/-- **Exactness at the middle term.**  A pair of logarithmic coefficients has
both residues zero iff it is the image of a regular one-form.  This is the
algebraic residue sequence for `Ω¹(log D)` on a two-coordinate SNC chart. -/
theorem range_toRegular_eq_ker_residuePair {R : Type*} [CommRing R] (z w : R) :
    LinearMap.range (toRegular z w) = LinearMap.ker (residuePair z w) := by
  apply le_antisymm
  · rintro _ ⟨C, rfl⟩
    rw [LinearMap.mem_ker]
    exact residuePair_toRegular z w C
  · intro B hB
    rw [LinearMap.mem_ker] at hB
    have hz : B.1 ∈ Ideal.span {z} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hB)
    have hw : B.2 ∈ Ideal.span {w} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hB)
    rw [Ideal.mem_span_singleton] at hz hw
    rcases hz with ⟨C₁, hC₁⟩
    rcases hw with ⟨C₂, hC₂⟩
    refine ⟨(C₁, C₂), ?_⟩
    apply Prod.ext
    · change z * C₁ = B.1
      exact hC₁.symm
    · change w * C₂ = B.2
      exact hC₂.symm

/-- The residue pair map is surjective onto the product of the two component
rings. -/
theorem residuePair_surjective {R : Type*} [CommRing R] (z w : R) :
    Function.Surjective (residuePair z w) := by
  intro q
  obtain ⟨B₁, hB₁⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {z}) q.1
  obtain ⟨B₂, hB₂⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {w}) q.2
  refine ⟨(B₁, B₂), ?_⟩
  apply Prod.ext
  · change Ideal.Quotient.mk (Ideal.span {z}) B₁ = q.1
    exact hB₁
  · change Ideal.Quotient.mk (Ideal.span {w}) B₂ = q.2
    exact hB₂

/-- The regular-one-form inclusion is injective when `z` and `w` are
non-zero-divisors. -/
theorem toRegular_injective_of_nonzero {R : Type*} [CommRing R] (z w : R)
    (hz : ∀ c : R, z * c = 0 → c = 0)
    (hw : ∀ c : R, w * c = 0 → c = 0) :
    Function.Injective (toRegular z w) := by
  intro C D hCD
  have h1 : z * C.1 = z * D.1 := congrArg Prod.fst hCD
  have h2 : w * C.2 = w * D.2 := congrArg Prod.snd hCD
  have hc1 : C.1 = D.1 := by
    apply sub_eq_zero.mp
    apply hz
    rw [mul_sub, h1, sub_self]
  have hc2 : C.2 = D.2 := by
    apply sub_eq_zero.mp
    apply hw
    rw [mul_sub, h2, sub_self]
  exact Prod.ext hc1 hc2

/-- The kernel of the residue pair is exactly the image of regular forms, and
the residue pair is surjective: the local residue sequence is exact. -/
theorem residueSequence_exact {R : Type*} [CommRing R] (z w : R) :
    LinearMap.range (toRegular z w) = LinearMap.ker (residuePair z w) ∧
      Function.Surjective (residuePair z w) :=
  ⟨range_toRegular_eq_ker_residuePair z w, residuePair_surjective z w⟩

/-!
## Concrete two-variable polynomial instance

We instantiate the model at `R = ℂ[X][Y]` with `z = X` and `w = C X`.  This is
a genuine two-coordinate polynomial ring; both coordinates are nonzero
non-zero-divisors, and both residue maps are nontrivial.
-/

/-- Two-variable polynomial ring `(ℂ[X])[Y]`. -/
abbrev Poly2 := Polynomial (Polynomial ℂ)

/-- First coordinate `z = X` in the outer variable. -/
def polyZ : Poly2 := Polynomial.X

/-- Second coordinate `w = X` in the inner variable, i.e. `Y`. -/
def polyW : Poly2 := Polynomial.C (Polynomial.X : Polynomial ℂ)

theorem polyZ_ne_zero : polyZ ≠ 0 := by
  unfold polyZ
  exact Polynomial.X_ne_zero

theorem polyW_ne_zero : polyW ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun p : Poly2 => p.coeff 0) h
  have h0 : (polyW : Poly2).coeff 0 = (Polynomial.X : Polynomial ℂ) := by
    simp [polyW]
  rw [h0] at hcoeff
  simp at hcoeff

theorem polyZ_mul_eq_zero (c : Poly2) (h : polyZ * c = 0) : c = 0 := by
  have h' : polyZ = (Polynomial.X : Poly2) := rfl
  rw [h'] at h
  exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero

theorem polyW_mul_eq_zero (c : Poly2) (h : polyW * c = 0) : c = 0 := by
  have hw : polyW ≠ 0 := polyW_ne_zero
  exact (mul_eq_zero.mp h).resolve_left hw

/-- The class of `1` in `ℂ[X][Y]/(X)` is nonzero. -/
theorem polyZ_residue_one_ne_zero :
    Ideal.Quotient.mk (Ideal.span {polyZ}) (1 : Poly2) ≠ 0 := by
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem] at h
  rw [Ideal.mem_span_singleton] at h
  rcases h with ⟨q, hq⟩
  have hcoeff := congrArg (fun p : Poly2 => p.coeff 0) hq
  have hdeg : Polynomial.X ∣ (1 : Polynomial ℂ) := by
    have h0 : ∃ r : Polynomial ℂ, (1 : Polynomial ℂ) = Polynomial.X * r := by
      refine ⟨q.coeff 0, ?_⟩
      simp [polyZ, Polynomial.coeff_X] at hcoeff
    exact h0
  have hz := (Polynomial.X_dvd_iff (R := ℂ)).mp hdeg
  simp at hz

/-- The class of `1` in `ℂ[X][Y]/(Y)` is nonzero. -/
theorem polyW_residue_one_ne_zero :
    Ideal.Quotient.mk (Ideal.span {polyW}) (1 : Poly2) ≠ 0 := by
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem] at h
  rw [Ideal.mem_span_singleton] at h
  rcases h with ⟨q, hq⟩
  have hcoeff := congrArg (fun p : Poly2 => p.coeff 0) hq
  have h0 : (1 : Polynomial ℂ) = Polynomial.X * q.coeff 0 := by
    simpa [polyW, Polynomial.coeff_C] using hcoeff
  have hdeg : Polynomial.X ∣ (1 : Polynomial ℂ) := ⟨q.coeff 0, h0⟩
  have hz := (Polynomial.X_dvd_iff (R := ℂ)).mp hdeg
  simp at hz

/-- The first residue map is genuinely nonzero. -/
theorem polyZ_residue_nontrivial :
    residuePair polyZ polyW (logBasisZ Poly2) ≠ 0 := by
  intro h
  have h1 : Ideal.Quotient.mk (Ideal.span {polyZ}) (1 : Poly2) = 0 := by
    simpa [residuePair, residueZ, logBasisZ] using congrArg Prod.fst h
  exact polyZ_residue_one_ne_zero h1

/-- The second residue map is genuinely nonzero. -/
theorem polyW_residue_nontrivial :
    residuePair polyZ polyW (logBasisW Poly2) ≠ 0 := by
  intro h
  have h2 : Ideal.Quotient.mk (Ideal.span {polyW}) (1 : Poly2) = 0 := by
    simpa [residuePair, residueW, logBasisW] using congrArg Prod.snd h
  exact polyW_residue_one_ne_zero h2

/-- Exactness at the middle term in the concrete two-variable polynomial
ring. -/
theorem poly_residueSequence_exact :
    LinearMap.range (toRegular polyZ polyW) = LinearMap.ker (residuePair polyZ polyW) ∧
      Function.Surjective (residuePair polyZ polyW) :=
  residueSequence_exact polyZ polyW

/-- The regular-form inclusion is injective in the concrete model. -/
theorem poly_toRegular_injective :
    Function.Injective (toRegular polyZ polyW) :=
  toRegular_injective_of_nonzero polyZ polyW polyZ_mul_eq_zero polyW_mul_eq_zero

/-- A nonzero regular form, namely `dz + dw`, lies in the kernel of the
residue map and in the range of `toRegular`. -/
theorem poly_regular_form_in_kernel :
    toRegular polyZ polyW ((1 : Poly2), (1 : Poly2)) ≠ 0 ∧
      residuePair polyZ polyW (toRegular polyZ polyW ((1 : Poly2), (1 : Poly2))) = 0 := by
  constructor
  · intro h
    have hz : polyZ * (1 : Poly2) = 0 := congrArg Prod.fst h
    have : polyZ = 0 := by simpa using hz
    exact polyZ_ne_zero this
  · exact residuePair_toRegular polyZ polyW ((1 : Poly2), (1 : Poly2))

/-- A non-regular logarithmic form (with a nonzero coefficient on `dz/z`) is
not in the range of `toRegular`. -/
theorem poly_logBasisZ_not_regular :
    logBasisZ Poly2 ∉ LinearMap.range (toRegular polyZ polyW) := by
  intro h
  have hker := (range_toRegular_eq_ker_residuePair polyZ polyW).symm ▸ h
  have hz : (residuePair polyZ polyW (logBasisZ Poly2)) = 0 :=
    LinearMap.mem_ker.mp hker
  exact polyZ_residue_nontrivial hz

end

end Mochizuki
