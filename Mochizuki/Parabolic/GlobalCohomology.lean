module

public import Mochizuki.Parabolic.ChernData
public import Mochizuki.Parabolic.ChernLaws
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Module

/-!
# Explicit finite cohomology for the global Chern arithmetic

Source correspondence: `docs/Plan.md`, stage C item 3, and
`docs/Targets.md`, "Chern classes and numerical pairings".  The concrete
base is the even cohomology ring of `P¹ × P¹`, with two ruling divisors.
The module proves the ring and cup-product laws, realizes both existing
finite Chern interfaces, and evaluates nonzero line and direct-sum examples.
It does not assert an analytic metric, connection, or stability existence
theorem; those are outside this finite cohomological construction.
-/

@[expose] public section

namespace Mochizuki.Parabolic.GlobalCohomology

open scoped BigOperators

/-- The four real graded pieces of the cohomology of `P¹ × P¹`, in degrees
zero, two (two coordinates), and four.  Multiplication is the truncated
polynomial multiplication with `a² = b² = 0` and `ab` the top class. -/
@[ext]
structure Class where
  deg0 : ℝ
  deg2a : ℝ
  deg2b : ℝ
  deg4 : ℝ

namespace Class

def zero : Class := ⟨0, 0, 0, 0⟩
def one : Class := ⟨1, 0, 0, 0⟩
def add (x y : Class) : Class :=
  ⟨x.deg0 + y.deg0, x.deg2a + y.deg2a, x.deg2b + y.deg2b, x.deg4 + y.deg4⟩
def neg (x : Class) : Class := ⟨-x.deg0, -x.deg2a, -x.deg2b, -x.deg4⟩
def mul (x y : Class) : Class :=
  ⟨x.deg0 * y.deg0,
    x.deg0 * y.deg2a + x.deg2a * y.deg0,
    x.deg0 * y.deg2b + x.deg2b * y.deg0,
    x.deg0 * y.deg4 + x.deg2a * y.deg2b + x.deg2b * y.deg2a + x.deg4 * y.deg0⟩


def nsmul : ℕ → Class → Class
  | 0, _ => zero
  | n + 1, x => add (nsmul n x) x

def zsmul : ℤ → Class → Class
  | Int.ofNat n, x => nsmul n x
  | Int.negSucc n, x => neg (nsmul (n + 1) x)

def natCast (n : ℕ) : Class := nsmul n one
def intCast (n : ℤ) : Class := zsmul n one

instance : Zero Class := ⟨zero⟩
instance : One Class := ⟨one⟩
instance : Add Class := ⟨add⟩
instance : Neg Class := ⟨neg⟩
instance : Mul Class := ⟨mul⟩
instance : Sub Class := ⟨fun x y => add x (neg y)⟩

@[simp] theorem zero_deg0 : (0 : Class).deg0 = 0 := rfl
@[simp] theorem zero_deg2a : (0 : Class).deg2a = 0 := rfl
@[simp] theorem zero_deg2b : (0 : Class).deg2b = 0 := rfl
@[simp] theorem zero_deg4 : (0 : Class).deg4 = 0 := rfl
@[simp] theorem one_deg0 : (1 : Class).deg0 = 1 := rfl
@[simp] theorem one_deg2a : (1 : Class).deg2a = 0 := rfl
@[simp] theorem one_deg2b : (1 : Class).deg2b = 0 := rfl
@[simp] theorem one_deg4 : (1 : Class).deg4 = 0 := rfl

@[simp] theorem add_deg0 (x y : Class) : (x + y).deg0 = x.deg0 + y.deg0 := rfl
@[simp] theorem add_deg2a (x y : Class) : (x + y).deg2a = x.deg2a + y.deg2a := rfl
@[simp] theorem add_deg2b (x y : Class) : (x + y).deg2b = x.deg2b + y.deg2b := rfl
@[simp] theorem add_deg4 (x y : Class) : (x + y).deg4 = x.deg4 + y.deg4 := rfl
@[simp] theorem neg_deg0 (x : Class) : (-x).deg0 = -x.deg0 := rfl
@[simp] theorem neg_deg2a (x : Class) : (-x).deg2a = -x.deg2a := rfl
@[simp] theorem neg_deg2b (x : Class) : (-x).deg2b = -x.deg2b := rfl
@[simp] theorem neg_deg4 (x : Class) : (-x).deg4 = -x.deg4 := rfl
@[simp] theorem mul_deg0 (x y : Class) : (x * y).deg0 = x.deg0 * y.deg0 := rfl
@[simp] theorem mul_deg2a (x y : Class) :
    (x * y).deg2a = x.deg0 * y.deg2a + x.deg2a * y.deg0 := rfl
@[simp] theorem mul_deg2b (x y : Class) :
    (x * y).deg2b = x.deg0 * y.deg2b + x.deg2b * y.deg0 := rfl
@[simp] theorem mul_deg4 (x y : Class) :
    (x * y).deg4 = x.deg0 * y.deg4 + x.deg2a * y.deg2b +
      x.deg2b * y.deg2a + x.deg4 * y.deg0 := rfl

instance : CommRing Class where
  add_assoc := by intros; ext <;> simp <;> ring
  zero_add := by intros; ext <;> simp
  add_zero := by intros; ext <;> simp
  add_comm := by intros; ext <;> simp [add_comm]
  neg_add_cancel := by intros; ext <;> simp
  sub_eq_add_neg := by intros; rfl
  natCast := natCast
  natCast_zero := rfl
  natCast_succ := by
    intro n
    change nsmul (n + 1) one = add (nsmul n one) one
    rfl
  intCast := intCast
  intCast_ofNat := by intro n; rfl
  intCast_negSucc := by intro n; rfl
  nsmul := nsmul
  nsmul_zero := by intro x; rfl
  nsmul_succ := by intro n x; rfl
  zsmul := zsmul
  zsmul_zero' := by intro x; rfl
  zsmul_succ' := by intro n x; rfl
  zsmul_neg' := by intro n x; rfl
  mul_assoc := by intros; ext <;> simp <;> ring
  one_mul := by intros; ext <;> simp
  mul_one := by intros; ext <;> simp
  left_distrib := by intros; ext <;> simp <;> ring
  right_distrib := by intros; ext <;> simp <;> ring
  mul_comm := by intros; ext <;> simp <;> ring
  zero_mul := by intros; ext <;> simp
  mul_zero := by intros; ext <;> simp

end Class

/-- Degree-two cohomology, with coordinates dual to the two rulings. -/
abbrev H2 := ℝ × ℝ
/-- Degree-four cohomology, identified with its fundamental-class coefficient. -/
abbrev H4 := ℝ

/-- Inclusion of a degree-two class into the full graded model. -/
def include2 (x : H2) : Class := ⟨0, x.1, x.2, 0⟩
/-- Inclusion of a degree-four class into the full graded model. -/
def include4 (x : H4) : Class := ⟨0, 0, 0, x⟩

/-- The cup product on degree-two classes, computed in the full model. -/
def cupValue (x y : H2) : H4 := x.1 * y.2 + x.2 * y.1

def cupLeft (x : H2) : H2 →ₗ[ℝ] H4 where
  toFun y := cupValue x y
  map_add' := by intro y z; simp [cupValue]; ring
  map_smul' := by intro r y; simp [cupValue]; ring

def cupLinear : H2 →ₗ[ℝ] H2 →ₗ[ℝ] H4 where
  toFun := cupLeft
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change cupValue (x + y) z = cupValue x z + cupValue y z
    simp [cupValue]
    ring
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro z
    change cupValue (r • x) z = r • cupValue x z
    simp [cupValue]
    ring

/-- The explicit commutative cup product `H² × H² → H⁴`. -/
def surfaceCup : Cup H2 H4 where
  cup := cupLinear
  comm := by
    intro x y
    simp [cupLinear, cupLeft, cupValue]
    ring

/-- Evaluation of a top class on the fundamental class. -/
def surfaceEval : Eval4 H4 where
  eval := LinearMap.id

@[simp] theorem surfaceCup_apply (x y : H2) :
    surfaceCup.cup x y = x.1 * y.2 + x.2 * y.1 := rfl

@[simp] theorem surfaceEval_apply (x : H4) : surfaceEval.eval x = x := rfl

/-- The degree-two cup product is exactly multiplication in the full graded
ring, followed by projection to degree four. -/
theorem include2_mul_include2 (x y : H2) :
    (include2 x * include2 y).deg4 = surfaceCup.cup x y := by
  simp [include2, surfaceCup_apply]

/-- The full graded equality, not only equality of top coefficients. -/
theorem include2_mul_include2_eq (x y : H2) :
    include2 x * include2 y = include4 (surfaceCup.cup x y) := by
  ext <;> simp [include2, include4, surfaceCup_apply]

/-- The two ruling classes have zero self-intersection and mixed intersection
one. -/
def rulingA : H2 := (1, 0)
def rulingB : H2 := (0, 1)

@[simp] theorem rulingA_sq : surfaceCup.cup rulingA rulingA = 0 := by norm_num [rulingA]
@[simp] theorem rulingB_sq : surfaceCup.cup rulingB rulingB = 0 := by norm_num [rulingB]
@[simp] theorem rulingA_mul_rulingB : surfaceCup.cup rulingA rulingB = 1 := by
  norm_num [rulingA, rulingB]
@[simp] theorem rulingB_mul_rulingA : surfaceCup.cup rulingB rulingA = 1 := by
  norm_num [rulingA, rulingB]

/-- The degree-two generator corresponding to the first ruling. -/
def rulingAClass : Class := include2 rulingA
/-- The degree-two generator corresponding to the second ruling. -/
def rulingBClass : Class := include2 rulingB
/-- The fundamental top class. -/
def topClass : Class := include4 1

@[simp] theorem rulingAClass_sq : rulingAClass * rulingAClass = 0 := by
  ext <;> norm_num [rulingAClass, include2, rulingA]

@[simp] theorem rulingBClass_sq : rulingBClass * rulingBClass = 0 := by
  ext <;> norm_num [rulingBClass, include2, rulingB]

@[simp] theorem rulingAClass_mul_rulingBClass : rulingAClass * rulingBClass = topClass := by
  change include2 rulingA * include2 rulingB = include4 1
  rw [include2_mul_include2_eq, rulingA_mul_rulingB]

@[simp] theorem topClass_ne_zero : topClass ≠ 0 := by
  intro h
  have ht := congrArg Class.deg4 h
  norm_num [topClass, include4] at ht


/-! ## A concrete parabolic line on the two-ruling surface

The following is a finite cohomological model, not an analytic existence
theorem.  `surfaceLineDatum a b` is the formal real-coefficient extension
with first Chern class `(a,b)`.  For integral parameters, the wrapper
`surfaceLineBundleDatum m n` below is the cohomological parabolic line datum
for `O(m,n)` on `P¹ × P¹`, with the two ruling divisors as an SNC pair and
weights `1/2` and `1/3`.  Its Gysin fields are the projection-formula classes
`c₁ · dᵢ`, and its ordinary `ch₂` is `c₁²/2`.
-/

/-- The finite weights on the two ruling components. -/
noncomputable def lineWeights : Fin 2 → Finset ℝ := fun i =>
  if i = 0 then ({1 / 2} : Finset ℝ) else ({1 / 3} : Finset ℝ)

/-- The stratum equivalence for the one-point intersection of the two
rulings.  The diagonal is ignored by the ordered-pair sum. -/
def lineSwap : ∀ _ _ : Fin 2, Unit ≃ Unit := fun _ _ => Equiv.refl Unit

/-- Real-coefficient cohomological parabolic line datum. -/
noncomputable def surfaceLineDatum (a b : ℝ) :
    ChernDatum lineWeights lineSwap H2 H4 :=
  lineDatum surfaceCup (a, b) rulingA rulingB (1 / 2) (1 / 3)

/-- The integral specialization modelling the line bundle `O(m,n)`. -/
noncomputable def surfaceLineBundleDatum (m n : ℤ) :
    ChernDatum lineWeights lineSwap H2 H4 :=
  surfaceLineDatum (m : ℝ) (n : ℝ)

/-- The first Chern class used by the concrete `O(2,3)` test. -/
noncomputable abbrev surfaceLineData : ChernDatum lineWeights lineSwap H2 H4 :=
  surfaceLineBundleDatum 2 3

/-- A second line, used for the direct-sum regression. -/
noncomputable abbrev surfaceLine2Data : ChernDatum lineWeights lineSwap H2 H4 :=
  surfaceLineBundleDatum 1 1

@[simp] theorem surfaceLineDatum_c1 (a b : ℝ) :
    (surfaceLineDatum a b).c1E = (a, b) := rfl

@[simp] theorem surfaceLineDatum_divisor (a b : ℝ) (i : Fin 2) :
    (surfaceLineDatum a b).d i = if i = 0 then rulingA else rulingB := rfl

/-- The real-coefficient extension of the ordinary `ch₂ = ab` formula for
`O(a,b)`; the two rulings have zero self-intersection and mixed intersection
one. -/
theorem surfaceLineDatum_ch2 (a b : ℝ) :
    (surfaceLineDatum a b).ch2E = a * b := by
  simp [surfaceLineDatum, lineDatum, surfaceCup_apply]
  ring

/-- The projection formula for every Gysin field of the line datum. -/
theorem surfaceLineDatum_gysin (a b : ℝ) (i : Fin 2) (w : ℝ) :
    (surfaceLineDatum a b).gysin i w =
      surfaceCup.cup (surfaceLineDatum a b).c1E ((surfaceLineDatum a b).d i) := rfl

/-- The explicit intersection law for distinct ruling components. -/
theorem surfaceLineDatum_intersectionProduct (a b : ℝ) :
    IntersectionProductLaw surfaceCup (surfaceLineDatum a b) := by
  exact lineDatum_intersectionProduct surfaceCup (a, b) rulingA rulingB (1 / 2) (1 / 3)

/-- The first parabolic Chern class in ruling coordinates. -/
theorem surfaceLineDatum_C (a b : ℝ) :
    (surfaceLineDatum a b).C = (a - 1 / 2, b - 1 / 3) := by
  apply Prod.ext
  · simp [ChernDatum.C, surfaceLineDatum, lineDatum, lineWeights,
      Fin.sum_univ_two, rulingA, rulingB]
  · simp [ChernDatum.C, surfaceLineDatum, lineDatum, lineWeights,
      Fin.sum_univ_two, rulingA, rulingB]

/-- Rank-one regression in the concrete surface model, including the mixed
ruling term. -/
theorem surfaceLineDatum_B_regression (a b : ℝ) :
    (surfaceLineDatum a b).B surfaceCup =
      (1 / 2 : ℝ) • surfaceCup.cup (surfaceLineDatum a b).C
        (surfaceLineDatum a b).C := by
  exact lineDatum_B_eq_half_C_sq surfaceCup (a, b) rulingA rulingB (1 / 2) (1 / 3)

/-- In coordinates, the rank-one identity says `B = (a-1/2)(b-1/3)`. -/
theorem surfaceLineDatum_B (a b : ℝ) :
    (surfaceLineDatum a b).B surfaceCup = (a - 1 / 2) * (b - 1 / 3) := by
  rw [surfaceLineDatum_B_regression, surfaceLineDatum_C]
  simp [surfaceCup_apply]
  ring

theorem surfaceLineBundleDatum_C (m n : ℤ) :
    (surfaceLineBundleDatum m n).C = ((m : ℝ) - 1 / 2, (n : ℝ) - 1 / 3) := by
  exact surfaceLineDatum_C (m : ℝ) (n : ℝ)

theorem surfaceLineBundleDatum_B (m n : ℤ) :
    (surfaceLineBundleDatum m n).B surfaceCup =
      ((m : ℝ) - 1 / 2) * ((n : ℝ) - 1 / 3) := by
  exact surfaceLineDatum_B (m : ℝ) (n : ℝ)

theorem surfaceLineBundleDatum_intersectionProduct (m n : ℤ) :
    IntersectionProductLaw surfaceCup (surfaceLineBundleDatum m n) := by
  exact surfaceLineDatum_intersectionProduct (m : ℝ) (n : ℝ)

/-- The concrete `O(2,3)` line has nonzero parabolic classes. -/
theorem surfaceLine_C : surfaceLineData.C = (3 / 2, 8 / 3) := by
  rw [show surfaceLineData = surfaceLineBundleDatum 2 3 from rfl, surfaceLineBundleDatum_C]
  norm_num

theorem surfaceLine_B : surfaceLineData.B surfaceCup = 4 := by
  rw [show surfaceLineData = surfaceLineBundleDatum 2 3 from rfl, surfaceLineBundleDatum_B]
  norm_num

theorem surfaceLine2_C : surfaceLine2Data.C = (1 / 2, 2 / 3) := by
  rw [show surfaceLine2Data = surfaceLineBundleDatum 1 1 from rfl, surfaceLineBundleDatum_C]
  norm_num

theorem surfaceLine2_B : surfaceLine2Data.B surfaceCup = 1 / 3 := by
  rw [show surfaceLine2Data = surfaceLineBundleDatum 1 1 from rfl, surfaceLineBundleDatum_B]
  norm_num

theorem surfaceLine_C_ne_zero : surfaceLineData.C ≠ 0 := by
  rw [surfaceLine_C]
  intro h
  have hf := congrArg Prod.fst h
  norm_num at hf

theorem surfaceLine_B_ne_zero : surfaceLineData.B surfaceCup ≠ 0 := by
  rw [surfaceLine_B]
  norm_num

/-- The bundled arithmetic interface realized by the explicit surface cup
product, top evaluation, and `O(2,3)` line datum. -/
noncomputable def surfaceInterface :
    CohomologyArithmeticInterface lineWeights lineSwap H2 H4 where
  cup := surfaceCup
  eval4 := surfaceEval
  datum := surfaceLineData
  intersectionProduct := by
    intro i j hij
    exact (surfaceLineBundleDatum_intersectionProduct 2 3).intersection_product i j hij

theorem surfaceInterface_evalB : surfaceInterface.evalB = 4 := by
  change surfaceEval.eval (surfaceLineData.B surfaceCup) = 4
  rw [surfaceLine_B]
  rfl

/-- The polarization `(1,1)` is the explicit ample class used in this
finite surface regression. -/
def polarization : H2 := (1, 1)

theorem surfaceInterface_parabolicDegree :
    surfaceInterface.parabolicDegree polarization = 25 / 6 := by
  change surfaceEval.eval (surfaceCup.cup surfaceLineData.C polarization) = 25 / 6
  rw [surfaceLine_C]
  norm_num [polarization, surfaceCup_apply]

theorem surfaceInterface_evalB_ne_zero : surfaceInterface.evalB ≠ 0 := by
  rw [surfaceInterface_evalB]
  norm_num

/-- Direct sum of the two explicit line data on the same divisor geometry. -/
noncomputable abbrev surfaceDirectSum : ChernDatum lineWeights lineSwap H2 H4 :=
  ChernDatum.directSum surfaceLineData surfaceLine2Data rfl rfl

theorem surfaceDirectSum_C_add :
    surfaceDirectSum.C = surfaceLineData.C + surfaceLine2Data.C := by
  exact ChernDatum.C_directSum surfaceLineData surfaceLine2Data rfl rfl

theorem surfaceDirectSum_B_add :
    surfaceDirectSum.B surfaceCup =
      surfaceLineData.B surfaceCup + surfaceLine2Data.B surfaceCup := by
  exact ChernDatum.B_directSum surfaceCup surfaceLineData surfaceLine2Data rfl rfl

theorem surfaceDirectSum_C_value : surfaceDirectSum.C = (2, 10 / 3) := by
  rw [surfaceDirectSum_C_add, surfaceLine_C, surfaceLine2_C]
  apply Prod.ext <;> norm_num

theorem surfaceDirectSum_B_value : surfaceDirectSum.B surfaceCup = 13 / 3 := by
  rw [surfaceDirectSum_B_add, surfaceLine_B, surfaceLine2_B]
  norm_num

theorem surfaceDirectSum_B_ne_zero : surfaceDirectSum.B surfaceCup ≠ 0 := by
  rw [surfaceDirectSum_B_value]
  norm_num


/-! ## Typed restriction and Gysin laws

This section realizes the more detailed `ChernLaws.Datum` interface on the
same surface.  Each ruling is a `P¹`; its degree-two cohomology is `ℝ`.
Restriction kills the ruling's own class and evaluates the other ruling's
class on a point.  Gysin pushforward is the identity on the top coefficient.
-/

namespace ChernLawsRealization

open Mochizuki.Parabolic.ChernLaws

/-- One point for an off-diagonal ordered pair and no stratum on the
 diagonal. -/
abbrev Stratum (i j : Fin 2) : Type := Fin (if i = j then 0 else 1)

instance (i j : Fin 2) : Fintype (Stratum i j) := by
  unfold Stratum
  infer_instance

instance (i : Fin 2) : IsEmpty (Stratum i i) := by
  have h : Stratum i i = Fin 0 := by simp [Stratum]
  rw [h]
  infer_instance

/-- Restriction from the surface to the `i`th ruling. -/
def restriction (i : Fin 2) : H2 →ₗ[ℝ] ℝ where
  toFun x := if i = 0 then x.2 else x.1
  map_add' := by
    intro x y
    by_cases h : i = 0 <;> simp [h]
  map_smul' := by
    intro r x
    by_cases h : i = 0 <;> simp [h]

/-- The divisor class of the `i`th ruling. -/
def component (i : Fin 2) : H2 := if i = 0 then rulingA else rulingB

/-- The detailed real-coefficient finite datum; integral specializations are
`bundleDatum` below. -/
noncomputable def datum (a b : ℝ) :
    ChernLaws.Datum (Fin 2) H2 H4 (fun _ => ℝ) (fun _ => Unit) Stratum where
  wt := fun i _ => if i = 0 then (1 / 2 : ℝ) else (1 / 3 : ℝ)
  rank := fun _ _ => 1
  doubleRank := fun i j _ _ _ => if i = j then 0 else 1
  rkE := 1
  c1 := (a, b)
  ch2 := a * b
  divisor := component
  cup := surfaceCup.cup
  gysin := fun _ => LinearMap.id
  pullback := restriction
  c1G := fun i _ => restriction i (a, b)
  stratumClass := fun _ _ _ => 1
  eval4 := surfaceEval.eval
  evalD := fun _ => LinearMap.id

/-- The integral detailed datum modelling `O(m,n)`. -/
noncomputable def bundleDatum (m n : ℤ) :
    ChernLaws.Datum (Fin 2) H2 H4 (fun _ => ℝ) (fun _ => Unit) Stratum :=
  datum (m : ℝ) (n : ℝ)

/-- All geometric laws of the detailed datum are proved from the explicit
ring and restriction maps. -/
theorem laws (a b : ℝ) : ChernLaws.Laws (datum a b) where
  rank_sum := by
    intro i
    simp [datum]
  margLeft := by
    intro i j hij z k
    simp [datum, hij]
  margRight := by
    intro i j hij z k
    simp [datum, hij]
  c1G_sum := by
    intro i
    simp [datum]
  cup_divisor_eq := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [datum, component, Stratum, surfaceCup_apply, rulingA, rulingB]
  proj := by
    intro i x
    fin_cases i <;>
      simp [datum, restriction, component, surfaceCup_apply, rulingA, rulingB]
  cup_comm := by
    intro x y
    simpa [datum] using surfaceCup.comm x y
  eval_gysin := by
    intro i y
    rfl

/-- The detailed and `ChernDatum` first classes agree. -/
theorem parC_eq_surfaceLineDatum (a b : ℝ) :
    (datum a b).parC = (surfaceLineDatum a b).C := by
  rw [show (datum a b).parC = (a - 1 / 2, b - 1 / 3) by
    apply Prod.ext <;>
      simp [ChernLaws.Datum.parC, datum, component, Fin.sum_univ_two,
        rulingA, rulingB],
    surfaceLineDatum_C]

/-- The detailed ordinary Chern character hypothesis for the rank-one
regression theorem. -/
theorem ch2_eq_half_cup (a b : ℝ) :
    (datum a b).ch2 = (1 / 2 : ℝ) • (datum a b).cup (datum a b).c1 (datum a b).c1 := by
  simp [datum, surfaceCup_apply]
  ring

/-- The detailed rank-one regression, obtained from the general theorem and
the proved laws above. -/
theorem parB_regression (a b : ℝ) :
    (datum a b).parB = (1 / 2 : ℝ) • (datum a b).cup (datum a b).parC (datum a b).parC := by
  exact ChernLaws.parB_eq_half_cup_parC_parC_rankOne (datum a b) (laws a b)
    (fun _ => ()) (fun _ _ => rfl) (fun _ => rfl) (ch2_eq_half_cup a b)
    (fun _ => rfl)

/-- The detailed second class in coordinates. -/
theorem parB_eq_surfaceLineDatum (a b : ℝ) :
    (datum a b).parB = (surfaceLineDatum a b).B surfaceCup := by
  rw [parB_regression, parC_eq_surfaceLineDatum]
  change (1 / 2 : ℝ) • surfaceCup.cup (surfaceLineDatum a b).C
    (surfaceLineDatum a b).C = (surfaceLineDatum a b).B surfaceCup
  exact (surfaceLineDatum_B_regression a b).symm

theorem bundleLaws (m n : ℤ) : ChernLaws.Laws (bundleDatum m n) := by
  exact laws (m : ℝ) (n : ℝ)

theorem bundleParC_eq (m n : ℤ) :
    (bundleDatum m n).parC = (surfaceLineBundleDatum m n).C := by
  exact parC_eq_surfaceLineDatum (m : ℝ) (n : ℝ)

theorem bundleParB_eq (m n : ℤ) :
    (bundleDatum m n).parB = (surfaceLineBundleDatum m n).B surfaceCup := by
  exact parB_eq_surfaceLineDatum (m : ℝ) (n : ℝ)

/-- Nonzero numerical evaluations in the detailed realization. -/
theorem concrete_parC : (bundleDatum 2 3).parC = (3 / 2, 8 / 3) := by
  rw [bundleParC_eq]
  exact surfaceLine_C

theorem concrete_parB : (bundleDatum 2 3).parB = 4 := by
  rw [bundleParB_eq]
  exact surfaceLine_B

theorem concrete_evalB : (bundleDatum 2 3).evalB = 4 := by
  unfold ChernLaws.Datum.evalB
  rw [concrete_parB]
  rfl

theorem concrete_parDegP : (bundleDatum 2 3).parDegP polarization = 25 / 6 := by
  unfold ChernLaws.Datum.parDegP
  rw [concrete_parC]
  norm_num [bundleDatum, datum, polarization, surfaceCup_apply]

theorem concrete_parB_ne_zero : (bundleDatum 2 3).parB ≠ 0 := by
  rw [concrete_parB]
  norm_num

end ChernLawsRealization

end Mochizuki.Parabolic.GlobalCohomology
