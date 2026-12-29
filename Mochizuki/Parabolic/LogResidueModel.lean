module

public import Mochizuki.Parabolic.TwoCoordinateLogForms
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# A concrete algebraic logarithmic-form model at an SNC crossing

This module is a **local algebraic** model for Plan B item 4.  On the chart
`A² = Spec ℂ[z,w]`, take the reduced simple-normal-crossings divisor
`D = {z = 0} ∪ {w = 0}`.  A logarithmic one-form is represented by the pair
`(B₁,B₂)` in `B₁ dz/z + B₂ dw/w`, with both coefficients in
`Poly2 = Polynomial (Polynomial ℂ)`, with outer variable `z` and inner `w`.  The two residue maps restrict `B₁` to `z = 0` and `B₂` to
`w = 0`; the regular-form inclusion sends `(a,b)` to `(z*a,w*b)`.

The main theorem is the explicit short exact sequence
`0 → RegularForm2 → LogForm2 → ResiduePair → 0`: injectivity, the kernel
factorization, and surjectivity are all proved from polynomial division.
The coordinate swap is an actual involutive transition, with proved
compatibility with both the inclusion and the residue map.  Evaluation and the
bridge to `Mochizuki.logResidue2` connect the algebraic coefficients to the
existing analytic chart notation.

Source correspondence: `docs/Plan.md` stage B item 4 and the residue
requirements in `docs/Targets.md` (the coefficient of `dz_i/z_i`).  The
coefficient convention follows `LogarithmicForms.lean` and
`TwoCoordinateLogForms.lean`; `originResidue_eq_logResidue2` is the explicit
bridge at the crossing.  This is not a global sheaf construction, an analytic
residue theorem, or a proof of either parabolic endpoint; those remain separate
work.
-/

@[expose] public section

namespace Mochizuki.Parabolic.LogResidueModel

open Polynomial

abbrev Poly2 := Polynomial (Polynomial ℂ)
abbrev AxisPoly := Polynomial ℂ
abbrev LogForm2 := Poly2 × Poly2
abbrev RegularForm2 := Poly2 × Poly2
abbrev ResiduePair := AxisPoly × AxisPoly

noncomputable def z : Poly2 := Polynomial.X
noncomputable def w : Poly2 := Polynomial.C Polynomial.X

noncomputable def innerSwapAlg : AxisPoly →ₐ[ℂ] Poly2 :=
  Polynomial.mapAlgHom (Algebra.ofId ℂ AxisPoly)

noncomputable def swapAlg : Poly2 →ₐ[ℂ] Poly2 :=
  Polynomial.eval₂AlgHom innerSwapAlg w (fun _ => Commute.all _ _)


@[simp] theorem swapAlg_X : swapAlg Polynomial.X = Polynomial.C Polynomial.X := by
  unfold swapAlg
  rw [Polynomial.eval₂AlgHom_apply]
  simp [w]

@[simp] theorem swapAlg_C (q : AxisPoly) :
    swapAlg (Polynomial.C q) = q.map Polynomial.C := by
  unfold swapAlg
  rw [Polynomial.eval₂AlgHom_apply]
  simp [innerSwapAlg]

@[simp] theorem swapAlg_z : swapAlg z = w := by
  exact swapAlg_X

@[simp] theorem swapAlg_w : swapAlg w = z := by
  change swapAlg (Polynomial.C Polynomial.X) = Polynomial.X
  unfold swapAlg
  rw [Polynomial.eval₂AlgHom_apply]
  simp [innerSwapAlg]


noncomputable def residueZ (p : Poly2) : AxisPoly := p.coeff 0
noncomputable def residueW (p : Poly2) : AxisPoly := (swapAlg p).coeff 0

noncomputable def residue (f : LogForm2) : ResiduePair := (residueZ f.1, residueW f.2)

noncomputable def regularToLog (a : RegularForm2) : LogForm2 := (z * a.1, w * a.2)


@[simp] theorem residueZ_C (q : AxisPoly) : residueZ (Polynomial.C q) = q := by
  simp [residueZ]

theorem swapAlg_map_C (q : AxisPoly) : swapAlg (q.map Polynomial.C) = Polynomial.C q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [Polynomial.map_add, map_add, hq, hr, map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [swapAlg, innerSwapAlg, w, Polynomial.eval₂AlgHom_apply,
      ← Polynomial.C_mul_X_pow_eq_monomial]

@[simp] theorem residueW_map_C (q : AxisPoly) : residueW (q.map Polynomial.C) = q := by
  simp [residueW, swapAlg_map_C]

theorem swapAlg_swap (p : Poly2) : swapAlg (swapAlg p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n q =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, swapAlg_C, swapAlg_X]
    rw [swapAlg_map_C]
    simp


theorem z_ne_zero : z ≠ 0 := by
  simp [z]

theorem w_ne_zero : w ≠ 0 := by
  simp [w]

@[simp] theorem residueZ_z_mul (p : Poly2) : residueZ (z * p) = 0 := by
  simp [residueZ, z]

@[simp] theorem residueW_w_mul (p : Poly2) : residueW (w * p) = 0 := by
  simp [residueW, w]

@[simp] theorem residue_regularToLog (a : RegularForm2) :
    residue (regularToLog a) = 0 := by
  apply Prod.ext <;> simp [residue, regularToLog]

theorem regularToLog_injective : Function.Injective regularToLog := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext
  · exact mul_left_cancel₀ z_ne_zero h1
  · exact mul_left_cancel₀ w_ne_zero h2

theorem exists_regularToLog_eq_of_residue_eq_zero {f : LogForm2}
    (hf : residue f = 0) : ∃ a : RegularForm2, regularToLog a = f := by
  have h1 : residueZ f.1 = 0 := congrArg Prod.fst hf
  have h2 : residueW f.2 = 0 := congrArg Prod.snd hf
  have hd1 : z ∣ f.1 := by
    rw [z, Polynomial.X_dvd_iff]
    exact h1
  obtain ⟨a1, ha1⟩ := hd1
  have hd2swap : Polynomial.X ∣ swapAlg f.2 := by
    rw [Polynomial.X_dvd_iff]
    exact h2
  obtain ⟨b, hb⟩ := hd2swap
  have hd2 : w ∣ f.2 := by
    refine ⟨swapAlg b, ?_⟩
    have h := congrArg swapAlg hb
    simpa [z, w, swapAlg_swap] using h
  obtain ⟨a2, ha2⟩ := hd2
  refine ⟨(a1, a2), ?_⟩
  apply Prod.ext
  · exact ha1.symm
  · exact ha2.symm

theorem residue_surjective : Function.Surjective residue := by
  intro r
  refine ⟨(Polynomial.C r.1, r.2.map Polynomial.C), ?_⟩
  apply Prod.ext
  · simp [residue, residueZ]
  · simp [residue, residueW, swapAlg_map_C]

/-- The three nontrivial exactness assertions for the local residue sequence,
packaged together with the vanishing on regular forms. -/
theorem logResidueSequence_exact :
    Function.Injective regularToLog ∧
      (∀ a, residue (regularToLog a) = 0) ∧
      (∀ f, residue f = 0 → ∃ a, regularToLog a = f) ∧
      Function.Surjective residue := by
  refine ⟨regularToLog_injective, ?_, ?_, residue_surjective⟩
  · intro a
    exact residue_regularToLog a
  · intro f hf
    exact exists_regularToLog_eq_of_residue_eq_zero hf

noncomputable def residueZLinear : Poly2 →ₗ[ℂ] AxisPoly where
  toFun := residueZ
  map_add' p q := by simp [residueZ]
  map_smul' c p := by simp [residueZ]

noncomputable def residueWLinear : Poly2 →ₗ[ℂ] AxisPoly where
  toFun := residueW
  map_add' p q := by simp [residueW]
  map_smul' c p := by simp [residueW]

noncomputable def regularToLogLinear : RegularForm2 →ₗ[ℂ] LogForm2 where
  toFun := regularToLog
  map_add' a b := by
    apply Prod.ext <;> simp [regularToLog, mul_add]
  map_smul' c a := by
    apply Prod.ext <;> simp [regularToLog]

noncomputable def residueLinear : LogForm2 →ₗ[ℂ] ResiduePair where
  toFun := residue
  map_add' f g := by
    apply Prod.ext
    · exact residueZLinear.map_add _ _
    · exact residueWLinear.map_add _ _
  map_smul' c f := by
    apply Prod.ext
    · exact residueZLinear.map_smul _ _
    · exact residueWLinear.map_smul _ _


@[simp] theorem residueLinear_regularToLogLinear (a : RegularForm2) :
    residueLinear (regularToLogLinear a) = 0 := by
  exact residue_regularToLog a

theorem residueLinear_eq_zero_iff (f : LogForm2) :
    residueLinear f = 0 ↔ ∃ a, regularToLogLinear a = f := by
  constructor
  · intro hf
    exact exists_regularToLog_eq_of_residue_eq_zero hf
  · rintro ⟨a, rfl⟩
    exact residueLinear_regularToLogLinear a


/-- The transition z ↔ w also interchanges the two logarithmic differentials. -/
noncomputable def coordinateSwap (f : LogForm2) : LogForm2 :=
  (swapAlg f.2, swapAlg f.1)

theorem coordinateSwap_involutive : Function.Involutive coordinateSwap := by
  intro f
  apply Prod.ext <;> simp [coordinateSwap, swapAlg_swap]

theorem coordinateSwap_regularToLog (a : RegularForm2) :
    coordinateSwap (regularToLog a) =
      regularToLog (swapAlg a.2, swapAlg a.1) := by
  apply Prod.ext <;> simp [coordinateSwap, regularToLog]

theorem residue_coordinateSwap (f : LogForm2) :
    residue (coordinateSwap f) = (residue f).swap := by
  apply Prod.ext <;> simp [residue, coordinateSwap, residueZ, residueW, swapAlg_swap]

noncomputable def coordinateSwapLinear : LogForm2 →ₗ[ℂ] LogForm2 where
  toFun := coordinateSwap
  map_add' f g := by apply Prod.ext <;> simp [coordinateSwap]
  map_smul' c f := by apply Prod.ext <;> simp [coordinateSwap]

/-- Evaluation at a point of the algebraic chart, with outer variable z and
inner variable w. -/
noncomputable def evalPoly2 (a b : ℂ) (p : Poly2) : ℂ :=
  Polynomial.eval b (Polynomial.eval (Polynomial.C a) p)

@[simp] theorem evalPoly2_z (a b : ℂ) : evalPoly2 a b z = a := by
  simp [evalPoly2, z]

@[simp] theorem evalPoly2_w (a b : ℂ) : evalPoly2 a b w = b := by
  simp [evalPoly2, w]

@[simp] theorem evalPoly2_C (a b : ℂ) (q : AxisPoly) :
    evalPoly2 a b (Polynomial.C q) = Polynomial.eval b q := by
  simp [evalPoly2]

@[simp] theorem evalPoly2_map_C (a b : ℂ) (q : AxisPoly) :
    evalPoly2 a b (q.map Polynomial.C) = Polynomial.eval a q := by
  simp [evalPoly2, Polynomial.eval_map_apply]

@[simp] theorem evalPoly2_add (a b : ℂ) (p q : Poly2) :
    evalPoly2 a b (p + q) = evalPoly2 a b p + evalPoly2 a b q := by
  simp [evalPoly2]

@[simp] theorem evalPoly2_mul (a b : ℂ) (p q : Poly2) :
    evalPoly2 a b (p * q) = evalPoly2 a b p * evalPoly2 a b q := by
  simp [evalPoly2]


@[simp] theorem evalPoly2_pow (a b : ℂ) (p : Poly2) (n : ℕ) :
    evalPoly2 a b (p ^ n) = (evalPoly2 a b p) ^ n := by
  induction n with
  | zero => simp [evalPoly2]
  | succ n ih => simp [pow_succ, evalPoly2_mul, ih]

theorem evalPoly2_swap (a b : ℂ) (p : Poly2) :
    evalPoly2 a b (swapAlg p) = evalPoly2 b a p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, evalPoly2_add, hp, hq]
  | monomial n q =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [swapAlg_C, swapAlg_X, evalPoly2]


theorem evalPoly2_zero_zero (p : Poly2) :
    evalPoly2 0 0 p = Polynomial.eval 0 (p.coeff 0) := by
  simp [evalPoly2, Polynomial.coeff_zero_eq_eval_zero]

theorem eval_zero_coeff_zero_swap (p : Poly2) :
    Polynomial.eval 0 ((swapAlg p).coeff 0) = Polynomial.eval 0 (p.coeff 0) := by
  have h := evalPoly2_swap 0 0 p
  simpa only [evalPoly2_zero_zero] using h

/-- The polynomial coefficient regarded as a function on the analytic chart. -/
noncomputable def analyticCoeff (p : Poly2) : ℂ × ℂ → ℂ :=
  fun q => evalPoly2 q.1 q.2 p

theorem analyticCoeff_swap (p : Poly2) (q : ℂ × ℂ) :
    analyticCoeff (swapAlg p) q = analyticCoeff p (q.2, q.1) := by
  simpa [analyticCoeff] using evalPoly2_swap q.1 q.2 p

/-- The two scalar residues at the crossing, obtained by evaluating the
axis polynomials at zero. -/
noncomputable def originResidue (f : LogForm2) : ℂ × ℂ :=
  (Polynomial.eval 0 (residue f).1, Polynomial.eval 0 (residue f).2)

theorem originResidue_eq_logResidue2 (f : LogForm2) :
    originResidue f = Mochizuki.logResidue2 (analyticCoeff f.1) (analyticCoeff f.2) := by
  apply Prod.ext
  · simp [originResidue, Mochizuki.logResidue2, analyticCoeff, residue, residueZ,
      evalPoly2_zero_zero]
  · simp [originResidue, Mochizuki.logResidue2, analyticCoeff, residue, residueW,
      evalPoly2_zero_zero, eval_zero_coeff_zero_swap]

/-- A form whose coefficients have regular contributions z and w and whose
residues at the crossing are 1 and 2. -/
noncomputable def sampleForm : LogForm2 :=
  (Polynomial.C (Polynomial.C 1) + z,
    Polynomial.C (Polynomial.C 2) + w)

theorem sampleForm_residue : residue sampleForm = (Polynomial.C 1, Polynomial.C 2) := by
  apply Prod.ext
  · simp [sampleForm, residue, residueZ, z]
  · simp [sampleForm, residue, residueW, z, w]

theorem sampleForm_residue_ne_zero : residue sampleForm ≠ 0 := by
  rw [sampleForm_residue]
  intro h
  have h1 := congrArg Prod.fst h
  norm_num at h1

theorem sampleForm_originResidue : originResidue sampleForm = (1, 2) := by
  rw [originResidue, sampleForm_residue]
  norm_num

theorem sampleForm_coordinateSwap_residue :
    residue (coordinateSwap sampleForm) = (Polynomial.C 2, Polynomial.C 1) := by
  rw [residue_coordinateSwap, sampleForm_residue]
  rfl

noncomputable def sampleRegular : RegularForm2 := (1, 1)

theorem sampleRegular_log_eval :
    (regularToLog sampleRegular).1 = z ∧ (regularToLog sampleRegular).2 = w := by
  constructor <;> simp [regularToLog, sampleRegular]

theorem sampleRegular_residue : residue (regularToLog sampleRegular) = 0 := by
  exact residue_regularToLog sampleRegular

@[simp] theorem evalPoly2_one (a b : ℂ) : evalPoly2 a b 1 = 1 := by
  simp [evalPoly2]

end Mochizuki.Parabolic.LogResidueModel

