module

public import Mochizuki.Parabolic.TwoChartBundle
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
Two-chart Cartier divisor line bundles.

A Cartier divisor on a two-chart cover is recorded by holomorphic local
equations `eqU` on `U` and `eqV` on `V`, with a nowhere-zero holomorphic unit
`unit` on `U ∩ V` satisfying `eqU = unit * eqV`.  The associated line bundle
`O(D)` is the two-chart line bundle whose scalar transition is `unit⁻¹`.
Sections are pairs `(sU, sV)` satisfying `sV = unit⁻¹ * sU` on the overlap,
equivalently `sU = unit * sV`, matching the meromorphic quotient
`h = sU / eqU = sV / eqV` on the overlap.

This module supplies the local transition and section relation.  It is not a
global compact projective variety model; it is the Cartier-divisor sheaf layer
needed for Plan B/C divisor twists.
-/

@[expose] public section

namespace Mochizuki

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Two-chart Cartier divisor data: holomorphic local equations `eqU`, `eqV`
and a nowhere-zero holomorphic unit `unit` on the overlap with
`eqU = unit * eqV`. -/
structure CartierTwoChartData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  U : Set E
  V : Set E
  hU : IsOpen U
  hV : IsOpen V
  eqU : E → ℂ
  eqV : E → ℂ
  holo_eqU : DifferentiableOn ℂ eqU U
  holo_eqV : DifferentiableOn ℂ eqV V
  unit : E → ℂ
  holo_unit : DifferentiableOn ℂ unit (U ∩ V)
  unit_ne : ∀ x ∈ U ∩ V, unit x ≠ 0
  eqU_eq_unit_mul : ∀ x ∈ U ∩ V, eqU x = unit x * eqV x

namespace CartierTwoChartData

variable (D : CartierTwoChartData E)

/-- Reciprocal of the Cartier unit on the overlap. -/
noncomputable def unitInv : E → ℂ :=
  fun x => (D.unit x)⁻¹

theorem holo_unitInv : DifferentiableOn ℂ D.unitInv (D.U ∩ D.V) := by
  change DifferentiableOn ℂ (fun x => (D.unit x)⁻¹) (D.U ∩ D.V)
  exact D.holo_unit.inv D.unit_ne

theorem unitInv_ne {x : E} (hx : x ∈ D.U ∩ D.V) : D.unitInv x ≠ 0 :=
  inv_ne_zero (D.unit_ne x hx)

/-- Scalar transition matrix `unit⁻¹` on the overlap, as a rank-one frame
change. -/
noncomputable def transition : MatrixFrameChange 1 (D.U ∩ D.V) :=
  MatrixFrameChange.scalar 1 D.unitInv D.holo_unitInv
    (fun _ hx => D.unitInv_ne hx)

@[simp] theorem transition_matrixAt (x : E) :
    matrixAt D.transition.G x =
      Matrix.diagonal (fun _ : Fin 1 => D.unitInv x) := by
  ext i j
  by_cases h : i = j <;> simp [transition, MatrixFrameChange.scalar,
    matrixAt, Matrix.diagonal, h]

/-- Sections of the Cartier divisor line bundle `O(D)` on the two charts. -/
noncomputable def cartierLineSections :
    Submodule ℂ
      (holomorphicSections (F := ℂ) D.U × holomorphicSections (F := ℂ) D.V) where
  carrier := {p |
    holomorphicRestrict (F := ℂ) Set.inter_subset_right p.2 =
      lineFrameChange D.unitInv D.holo_unitInv
        (fun _ hx => D.unitInv_ne hx)
        (holomorphicRestrict (F := ℂ) Set.inter_subset_left p.1)}
  add_mem' := by
    rintro p q hp hq
    change holomorphicRestrict (F := ℂ) Set.inter_subset_right (p.2 + q.2) =
      lineFrameChange D.unitInv D.holo_unitInv (fun _ hx => D.unitInv_ne hx)
        (holomorphicRestrict (F := ℂ) Set.inter_subset_left (p.1 + q.1))
    have hp' := hp
    have hq' := hq
    have hsum : holomorphicRestrict (F := ℂ) (U := D.U) (V := D.U ∩ D.V)
          Set.inter_subset_left (p.1 + q.1) =
        holomorphicRestrict (F := ℂ) (U := D.U) (V := D.U ∩ D.V)
          Set.inter_subset_left p.1 +
          holomorphicRestrict (F := ℂ) (U := D.U) (V := D.U ∩ D.V)
            Set.inter_subset_left q.1 := by
      rw [map_add]
    calc
      holomorphicRestrict (F := ℂ) Set.inter_subset_right (p.2 + q.2) =
          holomorphicRestrict (F := ℂ) Set.inter_subset_right p.2 +
            holomorphicRestrict (F := ℂ) Set.inter_subset_right q.2 := by
        rw [map_add]
      _ = lineFrameChange D.unitInv D.holo_unitInv
            (fun _ hx => D.unitInv_ne hx)
              (holomorphicRestrict (F := ℂ) Set.inter_subset_left p.1) +
          lineFrameChange D.unitInv D.holo_unitInv
            (fun _ hx => D.unitInv_ne hx)
              (holomorphicRestrict (F := ℂ) Set.inter_subset_left q.1) := by
        rw [hp', hq']
      _ = lineFrameChange D.unitInv D.holo_unitInv
            (fun _ hx => D.unitInv_ne hx)
              (holomorphicRestrict (F := ℂ) Set.inter_subset_left p.1 +
                holomorphicRestrict (F := ℂ) Set.inter_subset_left q.1) := by
        rw [map_add]
      _ = lineFrameChange D.unitInv D.holo_unitInv
            (fun _ hx => D.unitInv_ne hx)
              (holomorphicRestrict (F := ℂ) Set.inter_subset_left (p.1 + q.1)) := by
        rw [hsum, map_add]
  zero_mem' := by
    change holomorphicRestrict (F := ℂ) Set.inter_subset_right (0 : _) =
      lineFrameChange D.unitInv D.holo_unitInv
        (fun _ hx => D.unitInv_ne hx)
        (holomorphicRestrict (F := ℂ) Set.inter_subset_left (0 : _))
    simp
  smul_mem' := by
    rintro c p hp
    change holomorphicRestrict (F := ℂ) Set.inter_subset_right (c • p.2) =
      lineFrameChange D.unitInv D.holo_unitInv
        (fun _ hx => D.unitInv_ne hx)
        (holomorphicRestrict (F := ℂ) Set.inter_subset_left (c • p.1))
    have hp' := hp
    have hsmul : holomorphicRestrict (F := ℂ) (U := D.U) (V := D.U ∩ D.V)
          Set.inter_subset_left (c • p.1) =
        c • holomorphicRestrict (F := ℂ) (U := D.U) (V := D.U ∩ D.V)
          Set.inter_subset_left p.1 := by
      rw [map_smul]
    calc
      holomorphicRestrict (F := ℂ) Set.inter_subset_right (c • p.2) =
          c • holomorphicRestrict (F := ℂ) Set.inter_subset_right p.2 := by
        rw [map_smul]
      _ = c • lineFrameChange D.unitInv D.holo_unitInv
            (fun _ hx => D.unitInv_ne hx)
              (holomorphicRestrict (F := ℂ) Set.inter_subset_left p.1) := by
        rw [hp']
      _ = lineFrameChange D.unitInv D.holo_unitInv
            (fun _ hx => D.unitInv_ne hx)
              (c • holomorphicRestrict (F := ℂ) Set.inter_subset_left p.1) := by
        rw [map_smul]
      _ = lineFrameChange D.unitInv D.holo_unitInv
            (fun _ hx => D.unitInv_ne hx)
              (holomorphicRestrict (F := ℂ) Set.inter_subset_left (c • p.1)) := by
        rw [hsmul, map_smul]

/-- Membership characterization for Cartier line-bundle sections. -/
theorem mem_cartierLineSections_iff
    (p : holomorphicSections (F := ℂ) D.U × holomorphicSections (F := ℂ) D.V) :
    p ∈ D.cartierLineSections ↔
      holomorphicRestrict (F := ℂ) Set.inter_subset_right p.2 =
        lineFrameChange D.unitInv D.holo_unitInv
          (fun _ hx => D.unitInv_ne hx)
          (holomorphicRestrict (F := ℂ) Set.inter_subset_left p.1) :=
  Iff.rfl

/-- The transition identity defining Cartier line-bundle sections. -/
theorem lineSections_transition (p : D.cartierLineSections) :
    holomorphicRestrict (F := ℂ) Set.inter_subset_right p.1.2 =
      lineFrameChange D.unitInv D.holo_unitInv
        (fun _ hx => D.unitInv_ne hx)
        (holomorphicRestrict (F := ℂ) Set.inter_subset_left p.1.1) :=
  p.2

/-- Pointwise transition law `sV = unit⁻¹ * sU` on the overlap. -/
theorem lineSections_apply_overlap (p : D.cartierLineSections)
    {x : E} (hx : x ∈ D.U ∩ D.V) :
    p.1.2.1 ⟨x, hx.2⟩ = D.unitInv x * p.1.1.1 ⟨x, hx.1⟩ := by
  have h := congrArg (fun s : holomorphicSections (F := ℂ) (D.U ∩ D.V) =>
    s.1 ⟨x, hx⟩) (D.lineSections_transition p)
  simpa [holomorphicRestrict_apply, lineFrameChange_apply] using h

/-- Equivalent pointwise divisor relation `sU = unit * sV` on the overlap. -/
theorem lineSections_relation (p : D.cartierLineSections)
    {x : E} (hx : x ∈ D.U ∩ D.V) :
    p.1.1.1 ⟨x, hx.1⟩ = D.unit x * p.1.2.1 ⟨x, hx.2⟩ := by
  have h := D.lineSections_apply_overlap p hx
  have hne := D.unit_ne x hx
  calc
    p.1.1.1 ⟨x, hx.1⟩ =
        D.unit x * (D.unitInv x * p.1.1.1 ⟨x, hx.1⟩) := by
      simp [unitInv, hne]
    _ = D.unit x * p.1.2.1 ⟨x, hx.2⟩ := by rw [← h]

/-- Every pair of Cartier section representatives gives a meromorphic quotient
agreeing on the overlap:
`sU / eqU = sV / eqV` away from the local equations' zeros. -/
theorem lineSections_quotient_eq (p : D.cartierLineSections) {x : E}
    (hx : x ∈ D.U ∩ D.V) (hV : D.eqV x ≠ 0) (hU : D.eqU x ≠ 0) :
    p.1.1.1 ⟨x, hx.1⟩ / D.eqU x = p.1.2.1 ⟨x, hx.2⟩ / D.eqV x := by
  have hrel := D.eqU_eq_unit_mul x hx
  have hsec := D.lineSections_relation p hx
  field_simp [hU, hV]
  rw [hrel, hsec]
  ring

end CartierTwoChartData

/-- Principal Cartier divisor data associated to a global holomorphic function
`f` on `U` (the two charts coincide). -/
noncomputable def principalCartierTwoChartData (U : Set E) (hU : IsOpen U)
    (f : E → ℂ) (hf : DifferentiableOn ℂ f U) : CartierTwoChartData E where
  U := U
  V := U
  hU := hU
  hV := hU
  eqU := f
  eqV := f
  holo_eqU := hf
  holo_eqV := hf
  unit := fun _ => 1
  holo_unit := differentiableOn_const (𝕜 := ℂ) (s := U ∩ U) (1 : ℂ)
  unit_ne := by intro x hx; norm_num
  eqU_eq_unit_mul := by
    intro x hx
    simp

/-- Concrete Cartier data for the divisor `z = 0` on `ℂ`: local equation `z`
on the full chart and local equation `1` on the punctured chart. -/
noncomputable def originCartierData : CartierTwoChartData ℂ where
  U := Set.univ
  V := {z : ℂ | z ≠ 0}
  hU := isOpen_univ
  hV := isOpen_ne
  eqU := fun z => z
  eqV := fun _ => 1
  holo_eqU := differentiableOn_id
  holo_eqV := differentiableOn_const (𝕜 := ℂ) (s := {z : ℂ | z ≠ 0}) (1 : ℂ)
  unit := fun z => z
  holo_unit := by
    have h : DifferentiableOn ℂ (fun z : ℂ => z) (Set.univ ∩ {z : ℂ | z ≠ 0}) :=
      differentiableOn_id.mono (by intro z hz; exact Set.mem_univ z)
    simpa using h
  unit_ne := by
    intro x hx
    exact hx.2
  eqU_eq_unit_mul := by
    intro x hx
    simp

/-- Explicit nonzero section of the Cartier line bundle for the divisor
`z = 0`: `(z, 1)` on `(univ, ℂ \ {0})`. -/
noncomputable def originCartierSection :
    originCartierData.cartierLineSections := by
  refine ⟨(⟨fun z : Set.univ => z.1,
      ⟨fun z : ℂ => z, differentiableOn_id, fun z => rfl⟩⟩,
    ⟨fun _ : {z : ℂ | z ≠ 0} => (1 : ℂ),
      ⟨fun _ : ℂ => (1 : ℂ), differentiableOn_const 1, fun z => rfl⟩⟩), ?_⟩
  change holomorphicRestrict (F := ℂ) Set.inter_subset_right
      (⟨fun _ : {z : ℂ | z ≠ 0} => (1 : ℂ),
        ⟨fun _ : ℂ => (1 : ℂ), differentiableOn_const 1, fun z => rfl⟩⟩ :
          holomorphicSections (F := ℂ) {z : ℂ | z ≠ 0}) =
    lineFrameChange originCartierData.unitInv originCartierData.holo_unitInv
      (fun _ hx => originCartierData.unitInv_ne hx)
      (holomorphicRestrict (F := ℂ) Set.inter_subset_left
        (⟨fun z : Set.univ => z.1,
          ⟨fun z : ℂ => z, differentiableOn_id, fun z => rfl⟩⟩ :
            holomorphicSections (F := ℂ) Set.univ))
  apply Subtype.ext
  funext x
  have hx : x.1 ≠ 0 := by simpa using x.2.2
  change (1 : ℂ) = x.1⁻¹ * x.1
  field_simp [hx]

@[simp] theorem originCartierSection_second_one :
    originCartierSection.1.2.1 ⟨1, by simp [originCartierData]⟩ = 1 := rfl

theorem originCartierSection_nonzero : originCartierSection ≠ 0 := by
  intro h
  have hval := congrArg (fun p : originCartierData.cartierLineSections =>
    p.1.2.1 ⟨1, by simp [originCartierData]⟩) h
  rw [originCartierSection_second_one] at hval
  have hzero : ((0 : originCartierData.cartierLineSections).1.2.1
      ⟨1, by simp [originCartierData]⟩) = 0 := rfl
  rw [hzero] at hval
  exact one_ne_zero hval

end Mochizuki
