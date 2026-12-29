module

public import Mochizuki.Parabolic.Flag
public import Mochizuki.Parabolic.DoubleGrade
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mochizuki.Parabolic.ChernRankAdapter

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


/-- If `w` is the largest jump below `t`, the lower filtration at `t` equals
the step at `w`. -/
theorem lower_eq_step_of_isMax (F : Flag V) {t w : ℝ}
    (_hwmem : w ∈ F.levels) (hwt : w < t)
    (hmax : ∀ u ∈ F.levels, u < t → u ≤ w) :
    F.lower t = F.step w := by
  apply le_antisymm
  · unfold Flag.lower
    refine iSup_le fun u => iSup_le fun hu => ?_
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact (F.step w).zero_mem
    · obtain ⟨v, hv, hvu, hxv⟩ := F.attained u x hx hx0
      have hvt : v < t := lt_of_le_of_lt hvu hu
      exact F.mono (hmax v hv hvt) hxv
  · exact F.le_lower hwt

/-- The lower filtration is either the step at the largest jump below `t`, or
zero when there is no jump below `t`. -/
theorem lower_eq_step_max (F : Flag V) (t : ℝ) :
    (∃ w, (w ∈ F.levels ∧ w < t ∧
        (∀ u ∈ F.levels, u < t → u ≤ w) ∧ F.lower t = F.step w)) ∨
      ((∀ u ∈ F.levels, ¬ u < t) ∧ F.lower t = ⊥) := by
  classical
  let s : Finset ℝ := F.levels.filter (fun u => u < t)
  by_cases hs : s.Nonempty
  · let w : ℝ := s.max' hs
    have hwS : w ∈ s := Finset.max'_mem s hs
    have hw := Finset.mem_filter.mp hwS
    have hmax : ∀ u ∈ F.levels, u < t → u ≤ w := by
      intro u hu hut
      exact Finset.le_max' s u (Finset.mem_filter.mpr ⟨hu, hut⟩)
    exact Or.inl ⟨w, hw.1, hw.2, hmax,
      lower_eq_step_of_isMax F hw.1 hw.2 hmax⟩
  · right
    refine ⟨?_, ?_⟩
    · intro u hu hut
      exact hs ⟨u, Finset.mem_filter.mpr ⟨hu, hut⟩⟩
    · apply le_bot_iff.mp
      unfold Flag.lower
      refine iSup_le fun u => iSup_le fun hu => ?_
      rw [le_bot_iff]
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      obtain ⟨v, hv, hvu, hxv⟩ := F.attained u x hx hx0
      exact (show ¬ (v < t) from fun h =>
          hs ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩)
        (lt_of_le_of_lt hvu hu)

/-- The lower filtration on a restricted submodule is the preimage of the
ambient lower filtration. -/
theorem comapSubmodule_lower (F : Flag V) (S : Submodule ℂ V) (t : ℝ) :
    (F.comapSubmodule S).lower t = (F.lower t).comap S.subtype := by
  rcases F.lower_eq_step_max t with ⟨w, ⟨hw, hwt, hmax, hlow⟩⟩ |
    ⟨hnone, hlow⟩
  · have hmax' : ∀ u ∈ (F.comapSubmodule S).levels, u < t → u ≤ w :=
      fun u hu hut => hmax u hu hut
    have hlow' : (F.comapSubmodule S).lower t = (F.comapSubmodule S).step w :=
      lower_eq_step_of_isMax (F.comapSubmodule S) hw hwt hmax'
    rw [hlow, hlow', comapSubmodule_step]
  · have hlow' : (F.comapSubmodule S).lower t = ⊥ := by
      apply le_bot_iff.mp
      unfold Flag.lower
      refine iSup_le fun u => iSup_le fun hu => ?_
      rw [le_bot_iff]
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hxV : x.1 ∈ F.step u := by simpa [Submodule.mem_comap] using hx
      by_contra hx0
      have hxV0 : x.1 ≠ 0 := by
        intro h
        apply hx0
        apply Subtype.ext
        exact h
      obtain ⟨v, hv, hvu, hxv⟩ := F.attained u x.1 hxV hxV0
      exact (hnone v hv) (lt_of_le_of_lt hvu hu)
    rw [hlow, hlow']
    ext x
    simp

/-- The image of the preimage of `P` under `S.subtype` is `P ∩ S`. -/
theorem map_subtype_comap_eq_inf (P S : Submodule ℂ V) :
    (P.comap S.subtype).map S.subtype = P ⊓ S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa [Submodule.mem_comap] using hy, y.2⟩
  · rintro ⟨hxP, hxS⟩
    exact ⟨⟨x, hxS⟩, by simpa [Submodule.mem_comap] using hxP, rfl⟩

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


section FiniteDimensional

variable [FiniteDimensional ℂ V]

/-- Dimension formula for the image of a submodule under the quotient map:
`dim(image(P)) = dim(P) - dim(P ∩ S)`. -/
theorem finrank_map_mkQ_add_finrank_inf (S P : Submodule ℂ V) :
    Module.finrank ℂ ↥(P.map (Submodule.mkQ S)) +
        Module.finrank ℂ ↥(P ⊓ S) =
      Module.finrank ℂ ↥P := by
  let π : P →ₗ[ℂ] V ⧸ S := (Submodule.mkQ S).comp P.subtype
  have hrange : π.range = P.map (Submodule.mkQ S) := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y.1, y.2, ?_⟩
      simpa [π] using hy
    · rintro ⟨y, hyP, rfl⟩
      exact ⟨⟨y, hyP⟩, by simp [π]⟩
  have hker_eq : LinearMap.ker π = (P ⊓ S).comap P.subtype := by
    ext y
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    constructor
    · intro hy
      have hyS : (y : V) ∈ S := by
        have hmem : (y : V) ∈ (Submodule.mkQ S).ker := by
          simpa [π] using hy
        simpa [Submodule.ker_mkQ] using hmem
      exact ⟨y.2, hyS⟩
    · intro hy
      have hmem : (y : V) ∈ (Submodule.mkQ S).ker := by
        simpa [Submodule.ker_mkQ] using hy.2
      have hzero : (Submodule.mkQ S) (y : V) = 0 := by
        simpa [LinearMap.mem_ker] using hmem
      simpa [π] using hzero
  have hker : Module.finrank ℂ ↥(LinearMap.ker π) = Module.finrank ℂ ↥(P ⊓ S) := by
    rw [hker_eq]
    exact LinearEquiv.finrank_eq
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : P ⊓ S ≤ P))
  have h := LinearMap.finrank_range_add_finrank_ker π
  rw [hrange, hker] at h
  exact h

/-- Graded rank of the quotient flag expressed through the image dimensions of
its step and lower step. -/
theorem quotient_gradedRank_eq_sub (F : Flag V) (S : Submodule ℂ V) (t : ℝ) :
    Flag.gradedRank (F.quotient S) t =
      Module.finrank ℂ ↥((F.step t).map (Submodule.mkQ S)) -
        Module.finrank ℂ ↥((F.lower t).map (Submodule.mkQ S)) := by
  have h := Flag.gradedRank_add_finrank_lower (F.quotient S) t
  have hlow : Module.finrank ℂ ↥((F.quotient S).lower t) =
      Module.finrank ℂ ↥((F.lower t).map (Submodule.mkQ S)) := by
    rw [Flag.quotient_lower]
  change Module.finrank ℂ ((F.quotient S).Gr t) =
    Module.finrank ℂ ↥((F.quotient S).step t) -
      Module.finrank ℂ ↥((F.lower t).map (Submodule.mkQ S))
  omega

/-- Quotient graded rank decreases by the rank of the intersection with `S`
at the step and lower step:
`r_quot(t) = (dim(F_t) - dim(F_t∩S)) - (dim(F_<t) - dim(F_<t∩S))`. -/
theorem quotient_gradedRank_eq (F : Flag V) (S : Submodule ℂ V) (t : ℝ) :
    Flag.gradedRank (F.quotient S) t =
      (Module.finrank ℂ ↥(F.step t) -
          Module.finrank ℂ ↥((F.step t) ⊓ S)) -
        (Module.finrank ℂ ↥(F.lower t) -
          Module.finrank ℂ ↥((F.lower t) ⊓ S)) := by
  rw [quotient_gradedRank_eq_sub]
  have hs := finrank_map_mkQ_add_finrank_inf S (F.step t)
  have hl := finrank_map_mkQ_add_finrank_inf S (F.lower t)
  omega

/-- Graded rank of the restricted flag: `(dim(F_t ∩ S) - dim(F_<t ∩ S))`. -/
theorem comapSubmodule_gradedRank_eq (F : Flag V) (S : Submodule ℂ V) (t : ℝ) :
    Flag.gradedRank (F.comapSubmodule S) t =
      Module.finrank ℂ ↥((F.step t) ⊓ S) -
        Module.finrank ℂ ↥((F.lower t) ⊓ S) := by
  have h := Flag.gradedRank_add_finrank_lower (F.comapSubmodule S) t
  have hstep : Module.finrank ℂ ↥((F.comapSubmodule S).step t) =
      Module.finrank ℂ ↥((F.step t) ⊓ S) := by
    rw [← Submodule.finrank_map_subtype_eq (p := S)
      (q := (F.comapSubmodule S).step t)]
    rw [Flag.comapSubmodule_step_map]
  have hlow : Module.finrank ℂ ↥((F.comapSubmodule S).lower t) =
      Module.finrank ℂ ↥((F.lower t) ⊓ S) := by
    rw [Flag.comapSubmodule_lower]
    rw [← Submodule.finrank_map_subtype_eq (p := S)
      (q := (F.lower t).comap S.subtype)]
    rw [Flag.map_subtype_comap_eq_inf]
  rw [hstep, hlow] at h
  have hle : Module.finrank ℂ ↥((F.lower t) ⊓ S) ≤
      Module.finrank ℂ ↥((F.step t) ⊓ S) :=
    Submodule.finrank_mono (inf_le_inf_right S (F.lower_le t))
  change Module.finrank ℂ ((F.comapSubmodule S).Gr t) = _
  omega

/-- Exact rank decomposition for the quotient sequence of flags:
`gradedRank(F|_S) + gradedRank(F/S) = gradedRank(F)`. -/
theorem gradedRank_comapSubmodule_add_quotient (F : Flag V) (S : Submodule ℂ V) (t : ℝ) :
    Flag.gradedRank (F.comapSubmodule S) t + Flag.gradedRank (F.quotient S) t =
      Flag.gradedRank F t := by
  rw [comapSubmodule_gradedRank_eq, quotient_gradedRank_eq]
  let sF : ℕ := Module.finrank ℂ ↥(F.step t)
  let lF : ℕ := Module.finrank ℂ ↥(F.lower t)
  let iS : ℕ := Module.finrank ℂ ↥((F.step t) ⊓ S)
  let iL : ℕ := Module.finrank ℂ ↥((F.lower t) ⊓ S)
  let qS : ℕ := Module.finrank ℂ ↥((F.step t).map (Submodule.mkQ S))
  let qL : ℕ := Module.finrank ℂ ↥((F.lower t).map (Submodule.mkQ S))
  have hs : qS + iS = sF := finrank_map_mkQ_add_finrank_inf S (F.step t)
  have hl : qL + iL = lF := finrank_map_mkQ_add_finrank_inf S (F.lower t)
  have hF : Flag.gradedRank F t + lF = sF := Flag.gradedRank_add_finrank_lower F t
  have hql : qL ≤ qS := Submodule.finrank_mono
    (Submodule.map_mono (F.lower_le t) :
      (F.lower t).map (Submodule.mkQ S) ≤ (F.step t).map (Submodule.mkQ S))
  have hil : iL ≤ iS := Submodule.finrank_mono (inf_le_inf_right S (F.lower_le t))
  change (iS - iL) + ((sF - iS) - (lF - iL)) = Flag.gradedRank F t
  omega

/-- Weighted rank sums are additive in the exact sequence
`0 → F|_S → F → F/S → 0`. -/
theorem weightedRankSum_comapSubmodule_add_quotient {M : Type*}
    [AddCommGroup M] [Module ℝ M]
    (F : Flag V) (S : Submodule ℂ V) (x : ℝ → M) :
    (F.comapSubmodule S).weightedRankSum x + (F.quotient S).weightedRankSum x =
      F.weightedRankSum x := by
  unfold Flag.weightedRankSum
  rw [Flag.comapSubmodule_levels, Flag.quotient_levels]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hr := gradedRank_comapSubmodule_add_quotient F S a
  have hq : ((Flag.gradedRank (F.comapSubmodule S) a : ℝ) +
      (Flag.gradedRank (F.quotient S) a : ℝ)) =
      (Flag.gradedRank F a : ℝ) := by
    exact_mod_cast hr
  calc
    (a * (Flag.gradedRank (F.comapSubmodule S) a : ℝ)) • x a +
        (a * (Flag.gradedRank (F.quotient S) a : ℝ)) • x a =
        (a * ((Flag.gradedRank (F.comapSubmodule S) a : ℝ) +
          (Flag.gradedRank (F.quotient S) a : ℝ))) • x a := by
      rw [← add_smul]
      congr 1
      ring
    _ = (a * (Flag.gradedRank F a : ℝ)) • x a := by rw [hq]

/-- Quadratic weighted rank sums are additive in the exact sequence. -/
theorem weightedSqRankSum_comapSubmodule_add_quotient {M : Type*}
    [AddCommGroup M] [Module ℝ M]
    (F : Flag V) (S : Submodule ℂ V) (x : ℝ → M) :
    (F.comapSubmodule S).weightedSqRankSum x +
        (F.quotient S).weightedSqRankSum x =
      F.weightedSqRankSum x := by
  unfold Flag.weightedSqRankSum
  rw [Flag.comapSubmodule_levels, Flag.quotient_levels]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hr := gradedRank_comapSubmodule_add_quotient F S a
  have hq : ((Flag.gradedRank (F.comapSubmodule S) a : ℝ) +
      (Flag.gradedRank (F.quotient S) a : ℝ)) =
      (Flag.gradedRank F a : ℝ) := by
    exact_mod_cast hr
  calc
    (a ^ 2 * (Flag.gradedRank (F.comapSubmodule S) a : ℝ)) • x a +
        (a ^ 2 * (Flag.gradedRank (F.quotient S) a : ℝ)) • x a =
        (a ^ 2 * ((Flag.gradedRank (F.comapSubmodule S) a : ℝ) +
          (Flag.gradedRank (F.quotient S) a : ℝ))) • x a := by
      rw [← add_smul]
      congr 1
      ring
    _ = (a ^ 2 * (Flag.gradedRank F a : ℝ)) • x a := by rw [hq]

end FiniteDimensional

end Mochizuki
