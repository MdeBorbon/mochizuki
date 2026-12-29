module

public import Mochizuki.Parabolic.DoubleGrade
public import Mathlib.Data.Finset.Basic

/-!
Finite nonzero supports of graded flag ranks.  Redundant entries in
`Flag.levels` are removed without changing the rank telescoping identity.
-/

@[expose] public section

namespace Mochizuki

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
variable [AddCommGroup W] [Module ℂ W]

namespace Flag

noncomputable section

/-- A linear map preserving every step of one flag in another flag. -/
def PreservesBetween (F : Flag V) (G : Flag W) (A : V →ₗ[ℂ] W) : Prop :=
  ∀ t : ℝ, ∀ x : V, x ∈ F.step t → A x ∈ G.step t

theorem PreservesBetween.lower {F : Flag V} {G : Flag W} {A : V →ₗ[ℂ] W}
    (h : F.PreservesBetween G A) (t : ℝ) :
    F.lower t ≤ (G.lower t).comap A := by
  unfold Flag.lower
  refine iSup_le ?_
  intro u
  refine iSup_le ?_
  intro hu x hx
  exact G.le_lower hu (h u x hx)

/-- Add a possibly redundant level to the finite generating set without
changing any step of the flag. -/
def insertLevel (F : Flag V) (t : ℝ) : Flag V where
  step := F.step
  mono := F.mono
  levels := insert t F.levels
  exhaustive := F.exhaustive
  attained := by
    intro s x hx hx0
    obtain ⟨w, hw, hws, hxw⟩ := F.attained s x hx hx0
    exact ⟨w, Finset.mem_insert_of_mem hw, hws, hxw⟩

/-- The restriction of a flag-preserving map to one step. -/
def stepMapBetween (F : Flag V) (G : Flag W) (A : V →ₗ[ℂ] W)
    (h : F.PreservesBetween G A) (t : ℝ) : F.step t →ₗ[ℂ] G.step t :=
  A.restrict (h t)

/-- The map induced on graded quotients by a flag-preserving linear map. -/
def gradedMapBetween (F : Flag V) (G : Flag W) (A : V →ₗ[ℂ] W)
    (h : F.PreservesBetween G A) (t : ℝ) : F.Gr t →ₗ[ℂ] G.Gr t :=
  let p : Submodule ℂ (F.step t) := (F.lower t).comap (F.step t).subtype
  let q : Submodule ℂ (G.step t) := (G.lower t).comap (G.step t).subtype
  p.mapQ q (F.stepMapBetween G A h t) (fun _ hx => h.lower t hx)

@[simp] theorem gradedMapBetween_mk (F : Flag V) (G : Flag W) (A : V →ₗ[ℂ] W)
    (h : F.PreservesBetween G A) (t : ℝ) (x : F.step t) :
    F.gradedMapBetween G A h t (F.grMk t x) =
      G.grMk t (F.stepMapBetween G A h t x) := rfl

/-- A two-sided flag-preserving linear equivalence induces an equivalence of
every graded quotient. -/
noncomputable def gradedEquivBetween (F : Flag V) (G : Flag W)
    (e : V ≃ₗ[ℂ] W) (h : F.PreservesBetween G e.toLinearMap)
    (hinv : G.PreservesBetween F e.symm.toLinearMap) (t : ℝ) :
    F.Gr t ≃ₗ[ℂ] G.Gr t := by
  let f := F.gradedMapBetween G e.toLinearMap h t
  let g := G.gradedMapBetween F e.symm.toLinearMap hinv t
  have hgf : g.comp f = LinearMap.id := by
    apply Submodule.quot_hom_ext
    intro x
    change g (f (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x
    simp [f, g, gradedMapBetween, stepMapBetween]
    congr 1
    apply Subtype.ext
    exact e.symm_apply_apply x.1
  have hfg : f.comp g = LinearMap.id := by
    apply Submodule.quot_hom_ext
    intro x
    change f (g (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x
    simp [f, g, gradedMapBetween, stepMapBetween]
    congr 1
    apply Subtype.ext
    exact e.apply_symm_apply x.1
  have hleft : Function.LeftInverse g f := by
    intro x
    simpa using DFunLike.congr_fun hgf x
  have hright : Function.RightInverse g f := by
    intro x
    simpa using DFunLike.congr_fun hfg x
  exact
    { toFun := f
      invFun := g
      map_add' := f.map_add
      map_smul' := f.map_smul
      left_inv := hleft
      right_inv := hright }

section FiniteDimensional

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The finite list of levels carrying a nonzero graded piece. -/
def activeLevels (F : Flag V) : Finset ℝ :=
  F.levels.filter fun t => gradedRank F t ≠ 0

/-- A level not listed in the finite generating set has zero graded rank. -/
theorem gradedRank_eq_zero_of_not_mem_levels (F : Flag V) {t : ℝ}
    (ht : t ∉ F.levels) : gradedRank F t = 0 := by
  change Module.finrank ℂ (F.Gr t) = 0
  have h := gradedRank_add_finrank_lower F t
  have hlower : Module.finrank ℂ (F.lower t) = Module.finrank ℂ (F.step t) :=
    congrArg (fun S : Submodule ℂ V => Module.finrank ℂ S) (lower_eq_of_not_mem F ht)
  omega

theorem mem_activeLevels_iff (F : Flag V) {t : ℝ} :
    t ∈ F.activeLevels ↔ gradedRank F t ≠ 0 := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro hrank
    have ht : t ∈ F.levels := by
      by_contra ht
      exact hrank (gradedRank_eq_zero_of_not_mem_levels F ht)
    exact Finset.mem_filter.mpr ⟨ht, hrank⟩

/-- Restricting the telescoping sum to nonzero grades changes neither the
sum nor the total rank. -/
theorem sum_gradedRank_activeLevels (F : Flag V) :
    ∑ t ∈ F.activeLevels, gradedRank F t = Module.finrank ℂ V := by
  calc
    ∑ t ∈ F.activeLevels, gradedRank F t = ∑ t ∈ F.levels, gradedRank F t := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hx
      by_contra hne
      exact hx (mem_activeLevels_iff F |>.mpr hne)
    _ = Module.finrank ℂ V := by
      simpa only [gradedRank] using F.sum_gradedRank_levels

/-- The nonzero support depends only on the graded ranks, not on redundant
choices of the finite generating level set. -/
theorem activeLevels_eq_of_gradedRank_eq {F : Flag V} {G : Flag W}
    (h : ∀ t, gradedRank F t = gradedRank G t) :
    F.activeLevels = G.activeLevels := by
  ext t
  rw [mem_activeLevels_iff, mem_activeLevels_iff, h t]

/-- Inserting a redundant generating level leaves the nonzero support fixed. -/
theorem activeLevels_insertLevel (F : Flag V) (t : ℝ) :
    (F.insertLevel t).activeLevels = F.activeLevels := by
  apply activeLevels_eq_of_gradedRank_eq
  intro s
  rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- A two-sided flag equivalence preserves every graded-piece rank. -/
theorem gradedRank_eq_of_gradedEquivBetween {F : Flag V} {G : Flag W}
    (e : V ≃ₗ[ℂ] W) (h : F.PreservesBetween G e.toLinearMap)
    (hinv : G.PreservesBetween F e.symm.toLinearMap) (t : ℝ) :
    gradedRank F t = gradedRank G t := by
  simpa only [gradedRank] using
    (F.gradedEquivBetween G e h hinv t).finrank_eq

/-- Consequently a two-sided flag equivalence preserves the finite nonzero
weight spectrum, including removal of redundant listed levels. -/
theorem activeLevels_eq_of_gradedEquivBetween {F : Flag V} {G : Flag W}
    (e : V ≃ₗ[ℂ] W) (h : F.PreservesBetween G e.toLinearMap)
    (hinv : G.PreservesBetween F e.symm.toLinearMap) :
    F.activeLevels = G.activeLevels := by
  apply activeLevels_eq_of_gradedRank_eq
  intro t
  exact gradedRank_eq_of_gradedEquivBetween e h hinv t

end FiniteDimensional

section Examples

/-- For the two-step flag `0 < ⊥ < ℂ` at levels `0` and `1`, the initial
level is redundant and the nonzero weight spectrum is exactly `{1}`. -/
theorem activeLevels_twoStep_bot :
    (twoStep (⊥ : Submodule ℂ ℂ) 1 zero_lt_one).activeLevels = {1} := by
  let F : Flag ℂ := twoStep (⊥ : Submodule ℂ ℂ) 1 zero_lt_one
  have hstep0 : F.step 0 = ⊥ := by simp [F, twoStep]
  have hlower0 : F.lower 0 = ⊥ := by
    simpa [F] using
      (twoStep_lower_zero (⊥ : Submodule ℂ ℂ) (a := 1) zero_lt_one)
  have hrank0 : gradedRank F 0 = 0 := by
    have h := gradedRank_add_finrank_lower F 0
    have hlower : Module.finrank ℂ (F.lower 0) = 0 := by rw [hlower0]; simp
    have hstep : Module.finrank ℂ (F.step 0) = 0 := by rw [hstep0]; simp
    change Module.finrank ℂ (F.Gr 0) = 0
    omega
  have hstep1 : F.step 1 = ⊤ := by simp [F, twoStep]
  have hlower1 : F.lower 1 = ⊥ := by
    simpa [F] using
      (twoStep_lower_jump (⊥ : Submodule ℂ ℂ) (a := 1) zero_lt_one)
  have hrank1 : gradedRank F 1 = 1 := by
    have h := gradedRank_add_finrank_lower F 1
    have hlower : Module.finrank ℂ (F.lower 1) = 0 := by rw [hlower1]; simp
    have hstep : Module.finrank ℂ (F.step 1) = 1 := by rw [hstep1]; simp
    change Module.finrank ℂ (F.Gr 1) = 1
    omega
  change F.activeLevels = {1}
  ext t
  rw [mem_activeLevels_iff]
  simp only [Finset.mem_singleton]
  constructor
  · intro ht
    have htlevels : t ∈ F.levels := by
      by_contra hnot
      exact ht (gradedRank_eq_zero_of_not_mem_levels F hnot)
    have ht01 : t = 0 ∨ t = 1 := by simpa [F, twoStep] using htlevels
    rcases ht01 with rfl | rfl
    · exact (ht (by rw [hrank0])).elim
    · rfl
  · intro ht
    have ht1 : t = 1 := ht
    subst t
    rw [hrank1]
    norm_num

/-- Inserting the redundant half-level does not create a new weight. -/
theorem activeLevels_twoStep_bot_insert_half :
    ((twoStep (⊥ : Submodule ℂ ℂ) 1 zero_lt_one).insertLevel (1 / 2)).activeLevels = {1} := by
  rw [activeLevels_insertLevel]
  exact activeLevels_twoStep_bot

/-- The same concrete flag has total graded rank one after restricting to its
nonzero support. -/
theorem sum_gradedRank_activeLevels_twoStep_bot :
    ∑ t ∈ (twoStep (⊥ : Submodule ℂ ℂ) 1 zero_lt_one).activeLevels,
      gradedRank (twoStep (⊥ : Submodule ℂ ℂ) 1 zero_lt_one) t = 1 := by
  let F : Flag ℂ := twoStep (⊥ : Submodule ℂ ℂ) 1 zero_lt_one
  change ∑ t ∈ F.activeLevels, gradedRank F t = 1
  rw [sum_gradedRank_activeLevels]
  exact Module.finrank_self ℂ

end Examples

end
end Flag
end Mochizuki
