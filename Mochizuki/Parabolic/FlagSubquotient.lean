module

public import Mochizuki.Parabolic.Flag
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
Induced flags on a submodule and on a quotient of the ambient fibre.

For a flag `F` on `V` and a submodule `S ≤ V`, the submodule flag
`F.comapSubmodule S` on `S` has steps `S ∩ F_t`, and the quotient flag
`F.quotient S` on `V ⧸ S` has steps `(F_t + S)/S = image(F_t)`.  Both have
the same finite jump set as `F`.  The quotient lower filtration is exactly the
image of the ambient lower filtration, while the restricted lower filtration
is contained in the preimage of the ambient lower filtration.  These are the
finite-fibre filtration structures used for saturated subsheaves and
torsion-free quotients in Plan C.
-/

@[expose] public section

namespace Mochizuki

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Flag

/-- Induced flag on a submodule `S`: the step at `t` is `S ∩ F_t`. -/
noncomputable def comapSubmodule (F : Flag V) (S : Submodule ℂ V) : Flag S where
  step t := (F.step t).comap S.subtype
  mono := fun _ _ h => Submodule.comap_mono (F.mono h)
  levels := F.levels
  exhaustive := by
    rcases F.exhaustive with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    apply Submodule.eq_top_iff'.2
    intro x
    rw [Submodule.mem_comap, ht]
    exact Submodule.mem_top
  attained := by
    intro t x hx hne
    have hxV : x.1 ∈ F.step t := by simpa [Submodule.mem_comap] using hx
    have hneV : x.1 ≠ 0 := by
      intro h
      apply hne
      apply Subtype.ext
      exact h
    obtain ⟨w, hw, hwt, hxw⟩ := F.attained t x.1 hxV hneV
    exact ⟨w, hw, hwt, by simpa [Submodule.mem_comap] using hxw⟩

/-- Quotient flag on `V ⧸ S`: the step at `t` is the image of `F_t` in the
quotient. -/
noncomputable def quotient (F : Flag V) (S : Submodule ℂ V) : Flag (V ⧸ S) where
  step t := (F.step t).map (Submodule.mkQ S)
  mono := fun _ _ h => Submodule.map_mono (F.mono h)
  levels := F.levels
  exhaustive := by
    rcases F.exhaustive with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [ht, Submodule.map_top, Submodule.range_mkQ]
  attained := by
    intro t x hx hne
    rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
    by_cases hy0 : y = 0
    · exfalso
      apply hne
      simp [hy0]
    · obtain ⟨w, hw, hwt, hyw⟩ := F.attained t y hy hy0
      exact ⟨w, hw, hwt, Submodule.mem_map.mpr ⟨y, hyw, rfl⟩⟩

@[simp] theorem comapSubmodule_step (F : Flag V) (S : Submodule ℂ V) (t : ℝ) :
    (F.comapSubmodule S).step t = (F.step t).comap S.subtype := rfl

@[simp] theorem comapSubmodule_levels (F : Flag V) (S : Submodule ℂ V) :
    (F.comapSubmodule S).levels = F.levels := rfl

@[simp] theorem quotient_step (F : Flag V) (S : Submodule ℂ V) (t : ℝ) :
    (F.quotient S).step t = (F.step t).map (Submodule.mkQ S) := rfl

@[simp] theorem quotient_levels (F : Flag V) (S : Submodule ℂ V) :
    (F.quotient S).levels = F.levels := rfl

/-- The quotient lower filtration is the image of the ambient lower
filtration. -/
theorem quotient_lower (F : Flag V) (S : Submodule ℂ V) (t : ℝ) :
    (F.quotient S).lower t = (F.lower t).map (Submodule.mkQ S) := by
  unfold Flag.lower
  simp_rw [Submodule.map_iSup, quotient_step]

/-- The restricted lower filtration lies in the preimage of the ambient lower
filtration. -/
theorem comapSubmodule_lower_le (F : Flag V) (S : Submodule ℂ V) (t : ℝ) :
    (F.comapSubmodule S).lower t ≤ (F.lower t).comap S.subtype := by
  unfold Flag.lower
  refine iSup_le fun u => iSup_le fun hu => ?_
  exact Submodule.comap_mono (F.le_lower hu)

/-- The image of the restricted step in the ambient space is `S ∩ F_t`. -/
theorem comapSubmodule_step_map (F : Flag V) (S : Submodule ℂ V) (t : ℝ) :
    ((F.comapSubmodule S).step t).map S.subtype = (F.step t) ⊓ S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa [Submodule.mem_comap] using hy, y.2⟩
  · rintro ⟨hxP, hxS⟩
    exact ⟨⟨x, hxS⟩, by simpa [Submodule.mem_comap] using hxP, rfl⟩

/-- The submodule intersection with every ambient step is a step of the
restricted flag. -/
theorem comapSubmodule_step_eq_inf (F : Flag V) (S : Submodule ℂ V) (t : ℝ) :
    (F.comapSubmodule S).step t =
      Submodule.comap S.subtype (F.step t) := rfl

/-- Every two-step submodule restriction has the same jump set `{0,a}`. -/
theorem twoStep_comapSubmodule_levels {T : Submodule ℂ V} {a : ℝ} (ha : 0 < a)
    (S : Submodule ℂ V) :
    ((Flag.twoStep T a ha).comapSubmodule S).levels = {0, a} := rfl

end Flag

end Mochizuki
