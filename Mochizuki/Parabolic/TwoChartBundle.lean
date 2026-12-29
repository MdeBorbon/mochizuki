module

public import Mochizuki.Parabolic.VectorBundleSheaf
public import Mochizuki.Parabolic.HolomorphicSheaf

/-!
Sections of a holomorphic vector bundle defined by a two-chart trivialization.

Let `U,V ⊆ E` be open sets and let `T` be a holomorphic matrix frame change on
the overlap `U ∩ V`.  A section of the associated rank-`r` bundle is a pair of
holomorphic sections `(s_U, s_V)` on the two charts whose restrictions to the
overlap satisfy `s_V = T(s_U)`.  This is the sheaf-level transition condition
used in Plan B for nontrivial bundles; the transition matrix is invertible on
the overlap and HolomorphicSheaf's restriction is linear.
-/

@[expose] public section

namespace Mochizuki

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Identity frame change in arbitrary rank: the constant identity matrix. -/
noncomputable def MatrixFrameChange.identity (r : ℕ) (U : Set E) :
    MatrixFrameChange r U :=
  MatrixFrameChange.scalar r (fun _ : E => (1 : ℂ))
    (differentiableOn_const (𝕜 := ℂ) (s := U) (1 : ℂ))
    (by intro x hx; norm_num)

/-- The matrix of the identity frame change is the identity matrix. -/
@[simp] theorem MatrixFrameChange.matrixAt_identity (r : ℕ) (U : Set E) (x : E) :
    matrixAt (MatrixFrameChange.identity r U).G x = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matrixAt, MatrixFrameChange.identity,
    MatrixFrameChange.scalar, Matrix.one_apply, h]

/-- The identity frame change acts as the identity on holomorphic sections. -/
@[simp] theorem MatrixFrameChange.toLinearEquiv_identity_apply (r : ℕ) (U : Set E)
    (s : holomorphicSections (F := Fin r → ℂ) U) (x : U) :
    ((MatrixFrameChange.identity r U).toLinearEquiv s).1 x = s.1 x := by
  rw [MatrixFrameChange.toLinearEquiv_apply]
  rw [MatrixFrameChange.matrixAt_identity]
  simp

/-- Sections of the two-chart rank-`r` bundle associated to a transition
matrix on the overlap of two open charts. -/
noncomputable def twoChartBundleSections {U V : Set E} (r : ℕ)
    (T : MatrixFrameChange r (U ∩ V)) :
    Submodule ℂ
      (holomorphicSections (F := Fin r → ℂ) U ×
        holomorphicSections (F := Fin r → ℂ) V) where
  carrier := {p |
    holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right p.2 =
      T.toLinearEquiv (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left p.1)}
  add_mem' := by
    rintro p q hp hq
    change holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right (p.2 + q.2) =
      T.toLinearEquiv
        (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left (p.1 + q.1))
    have hp' : holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right p.2 =
        T.toLinearEquiv
          (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left p.1) := hp
    have hq' : holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right q.2 =
        T.toLinearEquiv
          (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left q.1) := hq
    calc
      holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right (p.2 + q.2) =
          holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right p.2 +
            holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right q.2 := by
        rw [map_add]
      _ = T.toLinearEquiv
            (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left p.1) +
          T.toLinearEquiv
            (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left q.1) := by
        rw [hp', hq']
      _ = T.toLinearEquiv
            (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left p.1 +
              holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left q.1) := by
        rw [map_add]
      _ = T.toLinearEquiv
            (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left (p.1 + q.1)) := by
        simp only [map_add]
  zero_mem' := by
    change holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right (0 : _) =
      T.toLinearEquiv
        (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left (0 : _))
    simp
  smul_mem' := by
    rintro c p hp
    change holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right (c • p.2) =
      T.toLinearEquiv
        (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left (c • p.1))
    have hp' : holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right p.2 =
        T.toLinearEquiv
          (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left p.1) := hp
    calc
      holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right (c • p.2) =
          c • holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right p.2 := by
        rw [map_smul]
      _ = c • T.toLinearEquiv
            (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left p.1) := by
        rw [hp']
      _ = T.toLinearEquiv
            (c • holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left p.1) := by
        rw [map_smul]
      _ = T.toLinearEquiv
            (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left (c • p.1)) := by
        simp only [map_smul]

/-- The transition condition for a pair in `twoChartBundleSections`. -/
theorem twoChartBundleSections_transition {U V : Set E} {r : ℕ}
    {T : MatrixFrameChange r (U ∩ V)}
    (p : twoChartBundleSections r T) :
    holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right p.1.2 =
      T.toLinearEquiv
        (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left p.1.1) :=
  p.2

/-- The diagonal section of the trivial bundle over `U ∪ V` gives a section in
the two-chart description with identity transition. -/
theorem twoChartBundleSections_trivial (r : ℕ) {U V : Set E}
    (_hU : IsOpen U) (_hV : IsOpen V) (s : holomorphicSections (F := Fin r → ℂ) (U ∪ V)) :
    (holomorphicRestrict (F := Fin r → ℂ) Set.subset_union_left s,
      holomorphicRestrict (F := Fin r → ℂ) Set.subset_union_right s) ∈
      twoChartBundleSections r (MatrixFrameChange.identity r (U ∩ V)) := by
  change holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_right
      (holomorphicRestrict (F := Fin r → ℂ) Set.subset_union_right s) =
    (MatrixFrameChange.identity r (U ∩ V)).toLinearEquiv
      (holomorphicRestrict (F := Fin r → ℂ) Set.inter_subset_left
        (holomorphicRestrict (F := Fin r → ℂ) Set.subset_union_left s))
  apply Subtype.ext
  funext x
  simp [holomorphicRestrict_apply]

end Mochizuki
