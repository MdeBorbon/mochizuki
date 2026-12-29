module

public import Mochizuki.Parabolic.Flag

/-!
Endomorphisms of the graded quotients induced by a map preserving the flag.
This implements Plan A, items 1–2: preservation of every step, induced maps on
`Flag.Gr t`, and the equivalence between the graded action and scalar action.
-/

@[expose] public section

namespace Mochizuki

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Flag

/-- `A` preserves the flag `F` if it maps each step into itself. -/
def Preserves (F : Flag V) (A : V →ₗ[ℂ] V) : Prop :=
  ∀ t : ℝ, ∀ x : V, x ∈ F.step t → A x ∈ F.step t

theorem Preserves.lower {F : Flag V} {A : V →ₗ[ℂ] V} (h : F.Preserves A) (t : ℝ) :
    F.lower t ≤ (F.lower t).comap A := by
  unfold Flag.lower
  refine iSup_le ?_
  intro u
  refine iSup_le ?_
  intro hu x hx
  exact F.le_lower hu (h u x hx)

/-- The quotient map from the step at `t` to the graded quotient `F.Gr t`. -/
def grMk (F : Flag V) (t : ℝ) : F.step t →ₗ[ℂ] F.Gr t :=
  ((F.lower t).comap (F.step t).subtype).mkQ

@[simp] theorem grMk_apply (F : Flag V) (t : ℝ) (x : F.step t) :
    F.grMk t x = Submodule.Quotient.mk x := rfl

/-- `A` induces a linear map on the graded quotient `F.Gr t`. -/
def gradedMap (F : Flag V) (A : V →ₗ[ℂ] V) (h : F.Preserves A) (t : ℝ) :
    F.Gr t →ₗ[ℂ] F.Gr t :=
  let p : Submodule ℂ (F.step t) := (F.lower t).comap (F.step t).subtype
  let At : F.step t →ₗ[ℂ] F.step t := A.restrict (fun x hx => h t x hx)
  p.mapQ p At (fun _ hx => h.lower t hx)

@[simp] theorem gradedMap_mk (F : Flag V) (A : V →ₗ[ℂ] V) (h : F.Preserves A) (t : ℝ)
    (x : F.step t) :
    F.gradedMap A h t (F.grMk t x) = F.grMk t ⟨A x.1, h t x.1 x.2⟩ := rfl

/-- A graded action is equivalent to the induced graded map being scalar
multiplication by the weight at every level. -/
theorem gradedAction_iff_gradedMap (F : Flag V) (A : V →ₗ[ℂ] V) (h : F.Preserves A) :
    F.GradedAction A ↔ ∀ t : ℝ,
      F.gradedMap A h t = (t : ℂ) • (LinearMap.id : F.Gr t →ₗ[ℂ] F.Gr t) := by
  constructor
  · intro hA t
    let p : Submodule ℂ (F.step t) := (F.lower t).comap (F.step t).subtype
    apply Submodule.quot_hom_ext
    intro x
    have hmem : (⟨A x.1, h t x.1 x.2⟩ : F.step t) - (t : ℂ) • x ∈ p := by
      simpa [p] using hA t x.1 x.2
    have hmk : p.mkQ (⟨A x.1, h t x.1 x.2⟩ : F.step t) = (t : ℂ) • p.mkQ x := by
      have hker : (⟨A x.1, h t x.1 x.2⟩ : F.step t) - (t : ℂ) • x ∈ LinearMap.ker p.mkQ := by
        rw [Submodule.ker_mkQ]
        exact hmem
      rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hker
      exact hker
    change F.gradedMap A h t (F.grMk t x) = (t : ℂ) • F.grMk t x
    rw [F.gradedMap_mk]
    simpa [F.grMk_apply] using hmk
  · intro hscalar t x hx
    let p : Submodule ℂ (F.step t) := (F.lower t).comap (F.step t).subtype
    let x' : F.step t := ⟨x, hx⟩
    have hmap : F.gradedMap A h t (F.grMk t x') = (t : ℂ) • F.grMk t x' := by
      have := congrArg (fun f : F.Gr t →ₗ[ℂ] F.Gr t => f (F.grMk t x')) (hscalar t)
      simpa using this
    rw [F.gradedMap_mk] at hmap
    have hmap' : p.mkQ (⟨A x, h t x hx⟩ : F.step t) = (t : ℂ) • p.mkQ x' := by
      simpa [p, F.grMk_apply] using hmap
    have hmem : (⟨A x, h t x hx⟩ : F.step t) - (t : ℂ) • x' ∈ p := by
      rw [← Submodule.ker_mkQ (p := p), LinearMap.mem_ker, map_sub, map_smul, hmap', sub_self]
    simpa [p, x'] using hmem

theorem GradedAction.preservesFlag {F : Flag V} {A : V →ₗ[ℂ] V} (h : F.GradedAction A) :
    F.Preserves A :=
  fun t x hx => h.preserves (x := x) t hx

/-- For a two-step flag with levels `0 < a`, the graded action is exactly a
two-step residue in the sense of `TwoStepResidue`. -/
theorem twoStep_gradedAction_iff {T : Submodule ℂ V} {a : ℝ} (ha : 0 < a)
    {A : V →ₗ[ℂ] V} :
    (twoStep T a ha).GradedAction A ↔ TwoStepResidue T (a : ℂ) A := by
  constructor
  · exact twoStep_residue
  · intro hR t x hx
    let F : Flag V := twoStep T a ha
    change A x - (t : ℂ) • x ∈ F.lower t
    rcases lt_trichotomy t 0 with ht | rfl | ht0
    · have hx0 : x ∈ (⊥ : Submodule ℂ V) := by simpa [F, twoStep, ht] using hx
      rw [Submodule.mem_bot] at hx0
      subst x
      simp
    · have hxT : x ∈ T := by simpa [F, twoStep, ha] using hx
      have hAx : A x = 0 := by
        have hz := hR.zero_on_initial hxT
        simpa [LinearMap.mem_ker] using hz
      change A x - (0 : ℂ) • x ∈ (twoStep T a ha).lower 0
      rw [twoStep_lower_zero T ha]
      simp [hAx]
    · rcases lt_trichotomy t a with hta | haeq | hta
      · have hxT : x ∈ T := by
          simpa [F, twoStep, not_lt.mpr ht0.le, hta] using hx
        have hAx : A x = 0 := by
          have hz := hR.zero_on_initial hxT
          simpa [LinearMap.mem_ker] using hz
        have hTlower : T ≤ F.lower t := by
          have h0 : F.step 0 = T := by simp [F, twoStep, ha]
          rw [← h0]
          exact F.le_lower ht0
        apply hTlower
        have hmem : (t : ℂ) • x ∈ T := T.smul_mem (t : ℂ) hxT
        simpa [hAx] using T.neg_mem hmem
      · subst t
        change A x - (a : ℂ) • x ∈ (twoStep T a ha).lower a
        rw [twoStep_lower_jump T ha]
        exact hR.scalar_mod_initial x
      · have htop : F.lower t = ⊤ := by
          apply eq_top_iff.mpr
          have hatop : F.step a = ⊤ := by simp [F, twoStep, ha.not_gt]
          rw [← hatop]
          exact F.le_lower hta
        rw [htop]
        exact Submodule.mem_top

end Flag

end Mochizuki
