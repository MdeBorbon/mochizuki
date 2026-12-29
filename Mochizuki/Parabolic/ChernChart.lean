module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
Local rank-one Chern connection in a holomorphic frame on ℂ.

With the `∇ = d - Ω` convention, a positive smooth Hermitian metric
`h = ‖e‖²` on a trivial holomorphic line defines the Chern coefficient
`Ω = chernCoeff h z dz`, namely `-∂_z h / h`. The rank-one model `h(z) = |z|^{-2a}` gives
`chernCoeff = a / z`, matching the positive residue convention of
`docs/Boundary.md`.
-/

@[expose] public section

namespace Mochizuki

open Complex

noncomputable section

open Complex


lemma hasFDerivAt_normSq (z : ℂ) :
    HasFDerivAt (fun w : ℂ => Complex.normSq w)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z :=
    Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z :=
    Complex.imCLM.hasFDerivAt
  have hmulre := hre.mul hre
  have hmulim := him.mul him
  have hadd := hmulre.add hmulim
  convert hadd using 1
  · ext w
    simp [Complex.normSq_apply, Pi.mul_apply]
  · ext v
    simp [Complex.reCLM_apply, Complex.imCLM_apply]
    ring

noncomputable def partialZ (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ z 1 - Complex.I * fderiv ℝ φ z Complex.I)

noncomputable def chernCoeff (h : ℂ → ℝ) (z : ℂ) : ℂ :=
  - partialZ (fun w => (h w : ℂ)) z / (h z : ℂ)

lemma fderiv_normSq_cast_apply_one (z : ℂ) :
    fderiv ℝ (fun w : ℂ => (Complex.normSq w : ℂ)) z 1 = (2 * z.re : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_normSq z))
  change fderiv ℝ (Complex.ofRealCLM ∘ fun w : ℂ => Complex.normSq w) z 1 = _
  rw [h.fderiv]
  simp [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]

lemma fderiv_normSq_cast_apply_I (z : ℂ) :
    fderiv ℝ (fun w : ℂ => (Complex.normSq w : ℂ)) z Complex.I = (2 * z.im : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_normSq z))
  change fderiv ℝ (Complex.ofRealCLM ∘ fun w : ℂ => Complex.normSq w) z Complex.I = _
  rw [h.fderiv]
  simp [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]

lemma partialZ_normSq_cast (z : ℂ) :
    partialZ (fun w : ℂ => (Complex.normSq w : ℂ)) z = starRingEnd ℂ z := by
  unfold partialZ
  rw [fderiv_normSq_cast_apply_one, fderiv_normSq_cast_apply_I]
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]


lemma hasFDerivAt_rankOneMetric_cast {a : ℝ} {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => (((Complex.normSq w) ^ (-a) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp
        (((-a) * (Complex.normSq z) ^ (-a - 1)) •
          ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM))) z := by
  have hpos : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  have hder : HasDerivAt (fun x : ℝ => x ^ (-a))
      ((-a) * (Complex.normSq z) ^ (-a - 1)) (Complex.normSq z) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos)
  have hreal : HasFDerivAt (fun w : ℂ => (Complex.normSq w) ^ (-a))
      (((-a) * (Complex.normSq z) ^ (-a - 1)) •
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z :=
    hder.comp_hasFDerivAt z (hasFDerivAt_normSq z)
  have hcast := Complex.ofRealCLM.hasFDerivAt.comp z hreal
  convert hcast using 1
  · ext w; rfl

lemma fderiv_rankOneMetric_cast_one {a : ℝ} {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (fun w : ℂ => (((Complex.normSq w) ^ (-a) : ℝ) : ℂ)) z 1 =
      (((-a) * (Complex.normSq z) ^ (-a - 1) * (2 * z.re) : ℝ) : ℂ) := by
  have h := hasFDerivAt_rankOneMetric_cast (a := a) hz
  rw [h.fderiv]
  simp [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]

lemma fderiv_rankOneMetric_cast_I {a : ℝ} {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (fun w : ℂ => (((Complex.normSq w) ^ (-a) : ℝ) : ℂ)) z Complex.I =
      (((-a) * (Complex.normSq z) ^ (-a - 1) * (2 * z.im) : ℝ) : ℂ) := by
  have h := hasFDerivAt_rankOneMetric_cast (a := a) hz
  rw [h.fderiv]
  simp [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]

lemma partialZ_rankOneMetric_cast {a : ℝ} {z : ℂ} (hz : z ≠ 0) :
    partialZ (fun w : ℂ => (((Complex.normSq w) ^ (-a) : ℝ) : ℂ)) z =
      (((-a) * (Complex.normSq z) ^ (-a - 1) : ℝ) : ℂ) * starRingEnd ℂ z := by
  unfold partialZ
  rw [fderiv_rankOneMetric_cast_one (a := a) hz,
    fderiv_rankOneMetric_cast_I (a := a) hz]
  apply Complex.ext <;>
    simp [Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring


/-- The rank-one metric on a trivial holomorphic line with frame norm
`|z|^{-a}`, i.e. squared norm `(normSq z)^{-a}`. -/
noncomputable def rankOneMetric (a : ℝ) (z : ℂ) : ℝ :=
  (Complex.normSq z) ^ (-a)

lemma real_rpow_sub_one_div {s a : ℝ} (hs : 0 < s) :
    s ^ (-a - 1) / s ^ (-a) = 1 / s := by
  have hne : s ≠ 0 := hs.ne'
  have hpos : 0 < s ^ (-a) := Real.rpow_pos_of_pos hs _
  rw [div_eq_iff hpos.ne']
  have hmul : s ^ (-a - 1) * s = s ^ (-a) := by
    calc
      s ^ (-a - 1) * s = s ^ (-a - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = s ^ ((-a - 1) + 1) := (Real.rpow_add hs (-a - 1) 1).symm
      _ = s ^ (-a) := by congr 1; ring
  calc
    s ^ (-a - 1) = (s ^ (-a - 1) * s) / s := by field_simp [hne]
    _ = s ^ (-a) / s := by rw [hmul]
    _ = 1 / s * s ^ (-a) := by field_simp [hne]

lemma real_rpow_sub_one_cast_div {s a : ℝ} (hs : 0 < s) :
    (((s ^ (-a - 1) : ℝ) : ℂ) / ((s ^ (-a) : ℝ) : ℂ)) =
      (1 : ℂ) / (s : ℂ) := by
  norm_cast
  exact mod_cast real_rpow_sub_one_div (s := s) (a := a) hs

theorem chernCoeff_rankOneMetric {a : ℝ} {z : ℂ} (hz : z ≠ 0) :
    chernCoeff (rankOneMetric a) z = (a : ℂ) / z := by
  have hs : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hsne : (Complex.normSq z : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hz' : z ≠ 0 := hz
  have hconj : (Complex.normSq z : ℂ) = z * starRingEnd ℂ z :=
    (Complex.mul_conj z).symm
  unfold chernCoeff rankOneMetric
  rw [partialZ_rankOneMetric_cast hz]
  have hnum : (((-a) * (Complex.normSq z) ^ (-a - 1) : ℝ) : ℂ) =
      -(a : ℂ) * (((Complex.normSq z) ^ (-a - 1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hnum]
  have hR0 : (((Complex.normSq z) ^ (-a) : ℝ) : ℂ) ≠ 0 := by
    have hpos := Real.rpow_pos_of_pos hs (-a)
    exact_mod_cast hpos.ne'
  have hsign : -((-(a : ℂ) * (((Complex.normSq z) ^ (-a - 1) : ℝ) : ℂ)) *
      starRingEnd ℂ z) =
      (a : ℂ) * (((Complex.normSq z) ^ (-a - 1) : ℝ) : ℂ) *
        starRingEnd ℂ z := by
    ring
  rw [hsign]
  have hratio := real_rpow_sub_one_cast_div (s := Complex.normSq z) (a := a) hs
  calc
    ((a : ℂ) * (((Complex.normSq z) ^ (-a - 1) : ℝ) : ℂ) * starRingEnd ℂ z) /
        (((Complex.normSq z) ^ (-a) : ℝ) : ℂ)
        = (a : ℂ) * starRingEnd ℂ z *
            ((((Complex.normSq z) ^ (-a - 1) : ℝ) : ℂ) /
              (((Complex.normSq z) ^ (-a) : ℝ) : ℂ)) := by
          field_simp
    _ = (a : ℂ) * starRingEnd ℂ z * ((1 : ℂ) / (Complex.normSq z : ℂ)) := by
          rw [hratio]
    _ = (a : ℂ) / z := by
          rw [hconj]
          field_simp [hz']


/-- Constant positive metrics have zero Chern coefficient (the flat trivial
connection). -/
@[simp] theorem chernCoeff_const (c : ℝ) (z : ℂ) :
    chernCoeff (fun _ => c) z = 0 := by
  simp [chernCoeff, partialZ]

@[simp] theorem rankOneMetric_pos {a : ℝ} {z : ℂ} (hz : z ≠ 0) :
    0 < rankOneMetric a z :=
  Real.rpow_pos_of_pos (Complex.normSq_pos.mpr hz) _

/-- The holomorphic Leibniz operator `∇ = d - Ω` in one complex coordinate,
acting on local holomorphic functions by `s ↦ s' - Ω s`. -/
noncomputable def leibnizOperator (Ω s : ℂ → ℂ) : ℂ → ℂ :=
  fun z => deriv s z - Ω z * s z

theorem leibnizOperator_add {Ω s t : ℂ → ℂ} {z : ℂ}
    (hs : DifferentiableAt ℂ s z) (ht : DifferentiableAt ℂ t z) :
    leibnizOperator Ω (fun w => s w + t w) z =
      leibnizOperator Ω s z + leibnizOperator Ω t z := by
  unfold leibnizOperator
  rw [deriv_fun_add hs ht]
  ring

theorem leibnizOperator_smul (c : ℂ) (Ω s : ℂ → ℂ) (z : ℂ) :
    leibnizOperator Ω (fun w => c * s w) z = c * leibnizOperator Ω s z := by
  unfold leibnizOperator
  rw [deriv_const_mul_field c]
  ring

theorem leibnizOperator_mul {Ω φ s : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℂ φ z) (hs : DifferentiableAt ℂ s z) :
    leibnizOperator Ω (fun w => φ w * s w) z =
      deriv φ z * s z + φ z * leibnizOperator Ω s z := by
  unfold leibnizOperator
  change deriv (φ * s) z - Ω z * (φ z * s z) = _
  rw [deriv_mul hφ hs]
  ring

/-- The Chern connection operator of a Hermitian line metric in a holomorphic
frame. -/
noncomputable def chernLeibniz (h : ℂ → ℝ) : (ℂ → ℂ) → ℂ → ℂ :=
  leibnizOperator (chernCoeff h)

/-- The rank-one frame `e = 1` for the metric `|z|^{-2a}` satisfies
`∇ e = -(a/z) e`, matching the boundary sign convention. -/
theorem chernLeibniz_rankOne_frame {a : ℝ} {z : ℂ} (hz : z ≠ 0) :
    chernLeibniz (rankOneMetric a) (fun _ => 1) z = -(a : ℂ) / z := by
  unfold chernLeibniz leibnizOperator
  simp [chernCoeff_rankOneMetric hz]
  ring


end

end Mochizuki
