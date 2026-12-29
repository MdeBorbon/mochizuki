module

public import Mochizuki.Parabolic.DoubleGrade
public import Mathlib.Tactic.Ring

/-!
# Finite rank input for parabolic Chern arithmetic

This module adapts the existing fibre flags to the finite rank data used in
Chern formulas. It does not posit a cohomology theory. The only classes below
are elements of an arbitrary real module supplied by the caller.
-/

@[expose] public section

namespace Mochizuki

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

namespace Flag

/-- The componentwise flag on a direct sum, represented by a product module.
Its finite level set is the union of the two level sets. -/
noncomputable def prod (F : Flag V) (G : Flag W) : Flag (V × W) where
  step t := (F.step t).prod (G.step t)
  mono _ _ h := Submodule.prod_mono (F.mono h) (G.mono h)
  levels := F.levels ∪ G.levels
  exhaustive := by
    obtain ⟨s, hs⟩ := F.exhaustive
    obtain ⟨t, ht⟩ := G.exhaustive
    refine ⟨max s t, ?_⟩
    have hs' : F.step (max s t) = ⊤ := by
      apply top_unique
      rw [← hs]
      exact F.mono (le_max_left _ _)
    have ht' : G.step (max s t) = ⊤ := by
      apply top_unique
      rw [← ht]
      exact G.mono (le_max_right _ _)
    simp [hs', ht']
  attained := by
    intro t x hx hxne
    rcases x with ⟨v, w⟩
    change v ∈ F.step t ∧ w ∈ G.step t at hx
    by_cases hv : v = 0
    · have hw : w ≠ 0 := by
        intro hw
        apply hxne
        simp [hv, hw]
      obtain ⟨b, hb, hbt, hwb⟩ := G.attained t w hx.2 hw
      exact ⟨b, Finset.mem_union_right _ hb, hbt, by simpa [hv] using hwb⟩
    · by_cases hw : w = 0
      · obtain ⟨a, ha, hat, hva⟩ := F.attained t v hx.1 hv
        exact ⟨a, Finset.mem_union_left _ ha, hat, by simpa [hw] using hva⟩
      · obtain ⟨a, ha, hat, hva⟩ := F.attained t v hx.1 hv
        obtain ⟨b, hb, hbt, hwb⟩ := G.attained t w hx.2 hw
        have hab : max a b ∈ F.levels ∪ G.levels := by
          rcases le_total a b with hab | hba
          · rw [max_eq_right hab]
            exact Finset.mem_union_right _ hb
          · rw [max_eq_left hba]
            exact Finset.mem_union_left _ ha
        refine ⟨max a b, hab, max_le hat hbt, ?_⟩
        exact ⟨F.mono (le_max_left _ _) hva, G.mono (le_max_right _ _) hwb⟩

/-- The subtype of a product submodule is the product of the subtypes. -/
def submoduleProdEquiv (p : Submodule ℂ V) (q : Submodule ℂ W) :
    p.prod q ≃ₗ[ℂ] p × q where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun x := ⟨(x.1.1, x.2.1), ⟨x.1.2, x.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Strict lower steps are componentwise for a direct-sum flag. -/
theorem prod_lower (F : Flag V) (G : Flag W) (t : ℝ) :
    (F.prod G).lower t = (F.lower t).prod (G.lower t) := by
  apply le_antisymm
  · unfold lower
    exact iSup_le fun u => iSup_le fun hu =>
      Submodule.prod_mono (F.le_lower hu) (G.le_lower hu)
  · apply (Submodule.prod_le_iff ℂ V W).mpr
    constructor
    · change (⨆ u, ⨆ (_ : u < t), F.step u).map (LinearMap.inl ℂ V W) ≤ _
      simp only [Submodule.map_iSup]
      refine iSup_le fun u => iSup_le fun hu => ?_
      apply le_trans ?_ ((F.prod G).le_lower hu)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hx, Submodule.zero_mem _⟩
    · change (⨆ u, ⨆ (_ : u < t), G.step u).map (LinearMap.inr ℂ V W) ≤ _
      simp only [Submodule.map_iSup]
      refine iSup_le fun u => iSup_le fun hu => ?_
      apply le_trans ?_ ((F.prod G).le_lower hu)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨Submodule.zero_mem _, hx⟩

/-- Double steps commute with split direct sums. -/
theorem prod_doubleStep (F₁ : Flag V) (F₂ : Flag W) (G₁ : Flag V) (G₂ : Flag W)
    (a b : ℝ) :
    (F₁.prod F₂).doubleStep (G₁.prod G₂) a b =
      (F₁.doubleStep G₁ a b).prod (F₂.doubleStep G₂ a b) := by
  simp [doubleStep, prod, Submodule.prod_inf_prod]

/-- Double denominators commute with split direct sums. -/
theorem prod_doubleLower (F₁ : Flag V) (F₂ : Flag W) (G₁ : Flag V) (G₂ : Flag W)
    (a b : ℝ) :
    (F₁.prod F₂).doubleLower (G₁.prod G₂) a b =
      (F₁.doubleLower G₁ a b).prod (F₂.doubleLower G₂ a b) := by
  unfold doubleLower
  rw [prod_lower F₁ F₂ a, prod_lower G₁ G₂ b]
  change (((F₁.lower a).prod (F₂.lower a) ⊓ (G₁.step b).prod (G₂.step b)) ⊔
    ((F₁.step a).prod (F₂.step a) ⊓ (G₁.lower b).prod (G₂.lower b))) = _
  rw [Submodule.prod_inf_prod, Submodule.prod_inf_prod, Submodule.prod_sup_prod]

section FiniteDimensional

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- A quotient by the whole numerator is subsingleton. This small lemma avoids
rewriting a submodule inside the dependent quotient type. -/
theorem subsingleton_quotient_of_eq {N D : Submodule ℂ V} (h : D = N) :
    Subsingleton (N ⧸ D.comap N.subtype) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  exact eq_top_iff.mpr fun x _ => h.symm ▸ x.2

/-- A flag has no graded contribution away from its declared finite levels. -/
theorem gradedRank_eq_zero_of_not_mem (F : Flag V) {t : ℝ} (ht : t ∉ F.levels) :
    F.gradedRank t = 0 := by
  exact Module.finrank_zero_iff.mpr
    (subsingleton_quotient_of_eq (F.lower_eq_of_not_mem ht))

omit [FiniteDimensional ℂ V] in
/-- The double denominator is the whole numerator away from a left level. -/
theorem doubleLower_eq_doubleStep_of_not_mem_left (F G : Flag V) {a : ℝ}
    (ha : a ∉ F.levels) (b : ℝ) :
    F.doubleLower G a b = F.doubleStep G a b := by
  unfold doubleLower doubleStep
  rw [Flag.lower_eq_of_not_mem F ha]
  exact sup_eq_left.mpr (inf_le_inf le_rfl (G.lower_le b))

omit [FiniteDimensional ℂ V] in
/-- The double denominator is the whole numerator away from a right level. -/
theorem doubleLower_eq_doubleStep_of_not_mem_right (F G : Flag V) (a : ℝ) {b : ℝ}
    (hb : b ∉ G.levels) :
    F.doubleLower G a b = F.doubleStep G a b := by
  unfold doubleLower doubleStep
  rw [Flag.lower_eq_of_not_mem G hb]
  exact sup_eq_right.mpr (inf_le_inf (F.lower_le a) le_rfl)

/-- Rank–nullity for a double graded piece. -/
theorem doubleRank_add_finrank_doubleLower (F G : Flag V) (a b : ℝ) :
    F.doubleRank G a b + Module.finrank ℂ (F.doubleLower G a b) =
      Module.finrank ℂ (F.doubleStep G a b) := by
  let N : Submodule ℂ V := F.doubleStep G a b
  let D : Submodule ℂ V := F.doubleLower G a b
  have hD : D ≤ N := F.doubleLower_le G a b
  let p : Submodule ℂ N := D.comap N.subtype
  have hq := Submodule.finrank_quotient_add_finrank p
  have he : Module.finrank ℂ p = Module.finrank ℂ D :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hD)
  change Module.finrank ℂ (N ⧸ p) + Module.finrank ℂ D = Module.finrank ℂ N
  rw [← he]
  exact hq

/-- Double ranks are supported on the finite product of the two level sets. -/
theorem doubleRank_eq_zero_of_not_mem_left (F G : Flag V) {a : ℝ}
    (ha : a ∉ F.levels) (b : ℝ) : F.doubleRank G a b = 0 := by
  exact Module.finrank_zero_iff.mpr
    (subsingleton_quotient_of_eq (doubleLower_eq_doubleStep_of_not_mem_left F G ha b))

/-- Double ranks are supported on the finite product of the two level sets. -/
theorem doubleRank_eq_zero_of_not_mem_right (F G : Flag V) (a : ℝ) {b : ℝ}
    (hb : b ∉ G.levels) : F.doubleRank G a b = 0 := by
  exact Module.finrank_zero_iff.mpr
    (subsingleton_quotient_of_eq (doubleLower_eq_doubleStep_of_not_mem_right F G a hb))

/-- Rank-weighted input on one divisor component. The caller supplies the
class attached to each potential weight; only the finite levels contribute. -/
noncomputable def weightedRankSum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : Flag V) (x : ℝ → M) : M :=
  ∑ a ∈ F.levels, (a * (F.gradedRank a : ℝ)) • x a

/-- Quadratically weighted rank input for the degree-four correction. -/
noncomputable def weightedSqRankSum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : Flag V) (x : ℝ → M) : M :=
  ∑ a ∈ F.levels, (a ^ 2 * (F.gradedRank a : ℝ)) • x a

/-- Enlarging the finite index set does not change rank-weighted input. -/
theorem weightedRankSum_eq_sum_of_subset {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : Flag V) (x : ℝ → M) {s : Finset ℝ} (hs : F.levels ⊆ s) :
    F.weightedRankSum x = ∑ a ∈ s, (a * (F.gradedRank a : ℝ)) • x a := by
  unfold weightedRankSum
  apply Finset.sum_subset hs
  intro a ha hna
  rw [F.gradedRank_eq_zero_of_not_mem hna]
  simp

/-- Enlarging the finite index set does not change quadratic rank input. -/
theorem weightedSqRankSum_eq_sum_of_subset {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : Flag V) (x : ℝ → M) {s : Finset ℝ} (hs : F.levels ⊆ s) :
    F.weightedSqRankSum x = ∑ a ∈ s, (a ^ 2 * (F.gradedRank a : ℝ)) • x a := by
  unfold weightedSqRankSum
  apply Finset.sum_subset hs
  intro a ha hna
  rw [F.gradedRank_eq_zero_of_not_mem hna]
  simp

section Product

variable [FiniteDimensional ℂ W]

/-- Graded ranks are additive on a split direct sum, at every real weight. -/
theorem prod_gradedRank (F : Flag V) (G : Flag W) (t : ℝ) :
    (F.prod G).gradedRank t = F.gradedRank t + G.gradedRank t := by
  have hF := gradedRank_add_finrank_lower F t
  have hG := gradedRank_add_finrank_lower G t
  have hP := gradedRank_add_finrank_lower (F.prod G) t
  have hfinstep : Module.finrank ℂ ((F.prod G).step t) =
      Module.finrank ℂ (F.step t) + Module.finrank ℂ (G.step t) := by
    change Module.finrank ℂ ((F.step t).prod (G.step t)) = _
    calc
      _ = Module.finrank ℂ (F.step t × G.step t) :=
        LinearEquiv.finrank_eq (submoduleProdEquiv (F.step t) (G.step t))
      _ = _ := Module.finrank_prod (R := ℂ) (M := F.step t) (M' := G.step t)
  have hfinlower : Module.finrank ℂ ((F.prod G).lower t) =
      Module.finrank ℂ (F.lower t) + Module.finrank ℂ (G.lower t) := by
    calc
      _ = Module.finrank ℂ ((F.lower t).prod (G.lower t)) :=
        LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (prod_lower F G t))
      _ = Module.finrank ℂ (F.lower t × G.lower t) :=
        LinearEquiv.finrank_eq (submoduleProdEquiv (F.lower t) (G.lower t))
      _ = _ := Module.finrank_prod (R := ℂ) (M := F.lower t) (M' := G.lower t)
  change F.gradedRank t + Module.finrank ℂ (F.lower t) =
    Module.finrank ℂ (F.step t) at hF
  change G.gradedRank t + Module.finrank ℂ (G.lower t) =
    Module.finrank ℂ (G.step t) at hG
  change (F.prod G).gradedRank t + Module.finrank ℂ ((F.prod G).lower t) =
    Module.finrank ℂ ((F.prod G).step t) at hP
  rw [hfinstep, hfinlower] at hP
  omega

/-- Double-graded ranks are additive on split direct sums. -/
theorem prod_doubleRank (F₁ : Flag V) (F₂ : Flag W) (G₁ : Flag V) (G₂ : Flag W)
    (a b : ℝ) :
    (F₁.prod F₂).doubleRank (G₁.prod G₂) a b =
      F₁.doubleRank G₁ a b + F₂.doubleRank G₂ a b := by
  have h₁ := doubleRank_add_finrank_doubleLower F₁ G₁ a b
  have h₂ := doubleRank_add_finrank_doubleLower F₂ G₂ a b
  have hP := doubleRank_add_finrank_doubleLower (F₁.prod F₂) (G₁.prod G₂) a b
  have hfinstep : Module.finrank ℂ ((F₁.prod F₂).doubleStep (G₁.prod G₂) a b) =
      Module.finrank ℂ (F₁.doubleStep G₁ a b) +
        Module.finrank ℂ (F₂.doubleStep G₂ a b) := by
    calc
      _ = Module.finrank ℂ ((F₁.doubleStep G₁ a b).prod (F₂.doubleStep G₂ a b)) :=
        LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (prod_doubleStep F₁ F₂ G₁ G₂ a b))
      _ = Module.finrank ℂ (F₁.doubleStep G₁ a b × F₂.doubleStep G₂ a b) :=
        LinearEquiv.finrank_eq (submoduleProdEquiv _ _)
      _ = _ := Module.finrank_prod
  have hfinlower : Module.finrank ℂ ((F₁.prod F₂).doubleLower (G₁.prod G₂) a b) =
      Module.finrank ℂ (F₁.doubleLower G₁ a b) +
        Module.finrank ℂ (F₂.doubleLower G₂ a b) := by
    calc
      _ = Module.finrank ℂ ((F₁.doubleLower G₁ a b).prod (F₂.doubleLower G₂ a b)) :=
        LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (prod_doubleLower F₁ F₂ G₁ G₂ a b))
      _ = Module.finrank ℂ (F₁.doubleLower G₁ a b × F₂.doubleLower G₂ a b) :=
        LinearEquiv.finrank_eq (submoduleProdEquiv _ _)
      _ = _ := Module.finrank_prod
  change F₁.doubleRank G₁ a b + Module.finrank ℂ (F₁.doubleLower G₁ a b) =
    Module.finrank ℂ (F₁.doubleStep G₁ a b) at h₁
  change F₂.doubleRank G₂ a b + Module.finrank ℂ (F₂.doubleLower G₂ a b) =
    Module.finrank ℂ (F₂.doubleStep G₂ a b) at h₂
  change (F₁.prod F₂).doubleRank (G₁.prod G₂) a b +
    Module.finrank ℂ ((F₁.prod F₂).doubleLower (G₁.prod G₂) a b) =
      Module.finrank ℂ ((F₁.prod F₂).doubleStep (G₁.prod G₂) a b) at hP
  rw [hfinstep, hfinlower] at hP
  omega

/-- Rank-weighted Chern input is additive on split direct sums. The same
class-valued weight function is used on both summands. -/
theorem prod_weightedRankSum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : Flag V) (G : Flag W) (x : ℝ → M) :
    (F.prod G).weightedRankSum x = F.weightedRankSum x + G.weightedRankSum x := by
  rw [F.weightedRankSum_eq_sum_of_subset x (s := F.levels ∪ G.levels)
      Finset.subset_union_left,
    G.weightedRankSum_eq_sum_of_subset x (s := F.levels ∪ G.levels)
      Finset.subset_union_right]
  change (∑ a ∈ F.levels ∪ G.levels,
      (a * ((F.prod G).gradedRank a : ℝ)) • x a) = _
  simp_rw [prod_gradedRank, Nat.cast_add, mul_add, add_smul]
  exact Finset.sum_add_distrib

/-- The quadratic rank input is additive on split direct sums. -/
theorem prod_weightedSqRankSum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : Flag V) (G : Flag W) (x : ℝ → M) :
    (F.prod G).weightedSqRankSum x = F.weightedSqRankSum x + G.weightedSqRankSum x := by
  rw [F.weightedSqRankSum_eq_sum_of_subset x (s := F.levels ∪ G.levels)
      Finset.subset_union_left,
    G.weightedSqRankSum_eq_sum_of_subset x (s := F.levels ∪ G.levels)
      Finset.subset_union_right]
  change (∑ a ∈ F.levels ∪ G.levels,
      (a ^ 2 * ((F.prod G).gradedRank a : ℝ)) • x a) = _
  simp_rw [prod_gradedRank, Nat.cast_add, mul_add, add_smul]
  exact Finset.sum_add_distrib

end Product

/-- The zero graded piece of a two-step flag has the rank of its initial step. -/
theorem twoStep_gradedRank_zero (T : Submodule ℂ V) {a : ℝ} (ha : 0 < a) :
    (twoStep T a ha).gradedRank 0 = Module.finrank ℂ T := by
  have h := gradedRank_add_finrank_lower (twoStep T a ha) 0
  have hstep : (twoStep T a ha).step 0 = T := by simp [twoStep, ha]
  have hfinstep : Module.finrank ℂ ((twoStep T a ha).step 0) = Module.finrank ℂ T :=
    LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hstep)
  have hfinlower : Module.finrank ℂ ((twoStep T a ha).lower 0) = 0 := by
    calc
      _ = Module.finrank ℂ (⊥ : Submodule ℂ V) :=
        LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (twoStep_lower_zero T ha))
      _ = 0 := by simp
  rw [hfinstep, hfinlower] at h
  simpa [gradedRank] using h

/-- The jump graded piece of a two-step flag accounts for the remaining rank. -/
theorem twoStep_gradedRank_add (T : Submodule ℂ V) {a : ℝ} (ha : 0 < a) :
    (twoStep T a ha).gradedRank a + Module.finrank ℂ T = Module.finrank ℂ V := by
  have h := gradedRank_add_finrank_lower (twoStep T a ha) a
  have hstep : (twoStep T a ha).step a = ⊤ := by simp [twoStep, ha.not_gt]
  have hfinstep : Module.finrank ℂ ((twoStep T a ha).step a) = Module.finrank ℂ V := by
    calc
      _ = Module.finrank ℂ (⊤ : Submodule ℂ V) :=
        LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hstep)
      _ = _ := by simp
  have hfinlower : Module.finrank ℂ ((twoStep T a ha).lower a) = Module.finrank ℂ T :=
    LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (twoStep_lower_jump T ha))
  rw [hfinstep, hfinlower] at h
  exact h

/-- With zero initial subspace, the only nonzero two-step rank is the total
rank at the jump. -/
theorem twoStep_bot_gradedRank_jump {a : ℝ} (ha : 0 < a) :
    (twoStep (⊥ : Submodule ℂ V) a ha).gradedRank a = Module.finrank ℂ V := by
  have h := twoStep_gradedRank_add (⊥ : Submodule ℂ V) ha
  simpa using h

/-- With exhaustive initial subspace, the redundant positive jump has rank zero. -/
theorem twoStep_top_gradedRank_jump {a : ℝ} (ha : 0 < a) :
    (twoStep (⊤ : Submodule ℂ V) a ha).gradedRank a = 0 := by
  have h := twoStep_gradedRank_add (⊤ : Submodule ℂ V) ha
  have htop : Module.finrank ℂ (⊤ : Submodule ℂ V) = Module.finrank ℂ V := by simp
  rw [htop] at h
  omega

/-- Two weighted line-shaped flags have a full-rank double graded piece at
their two jumps. The weights may be different real numbers. -/
theorem twoStep_bot_doubleRank_jumps {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (twoStep (⊥ : Submodule ℂ V) a ha).doubleRank
      (twoStep (⊥ : Submodule ℂ V) b hb) a b = Module.finrank ℂ V := by
  let F := twoStep (⊥ : Submodule ℂ V) a ha
  let G := twoStep (⊥ : Submodule ℂ V) b hb
  have h := doubleRank_add_finrank_doubleLower F G a b
  have hstep : F.doubleStep G a b = ⊤ := by
    simp [F, G, doubleStep, twoStep, ha.not_gt, hb.not_gt]
  have hFa : F.lower a = ⊥ := twoStep_lower_jump (⊥ : Submodule ℂ V) ha
  have hGb : G.lower b = ⊥ := twoStep_lower_jump (⊥ : Submodule ℂ V) hb
  have hlower : F.doubleLower G a b = ⊥ := by
    unfold doubleLower
    rw [hFa, hGb]
    simp [F, G, twoStep, ha.not_gt, hb.not_gt]
  have hfinstep : Module.finrank ℂ (F.doubleStep G a b) = Module.finrank ℂ V := by
    calc
      _ = Module.finrank ℂ (⊤ : Submodule ℂ V) :=
        LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hstep)
      _ = _ := by simp
  have hfinlower : Module.finrank ℂ (F.doubleLower G a b) = 0 := by
    calc
      _ = Module.finrank ℂ (⊥ : Submodule ℂ V) :=
        LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hlower)
      _ = 0 := by simp
  change F.doubleRank G a b + Module.finrank ℂ (F.doubleLower G a b) =
    Module.finrank ℂ (F.doubleStep G a b) at h
  rw [hfinstep, hfinlower] at h
  simpa [F, G] using h

/-- A genuine weighted line-shaped flag supplies its jump weight multiplied by
the total rank. This formula is nonzero for a nonzero line and nonzero weight. -/
theorem twoStep_bot_weightedRankSum {M : Type*} [AddCommGroup M] [Module ℝ M]
    {a : ℝ} (ha : 0 < a) (x : ℝ → M) :
    (twoStep (⊥ : Submodule ℂ V) a ha).weightedRankSum x =
      (a * (Module.finrank ℂ V : ℝ)) • x a := by
  classical
  unfold weightedRankSum
  change (∑ b ∈ ({0, a} : Finset ℝ),
    (b * (((twoStep (⊥ : Submodule ℂ V) a ha).gradedRank b : ℕ) : ℝ)) • x b) = _
  simp [ha.ne, twoStep_bot_gradedRank_jump]

/-- Rank-one specialization of the weighted-line calculation. -/
theorem twoStep_bot_weightedRankSum_of_finrank_one {M : Type*} [AddCommGroup M] [Module ℝ M]
    {a : ℝ} (ha : 0 < a) (x : ℝ → M) (hr : Module.finrank ℂ V = 1) :
    (twoStep (⊥ : Submodule ℂ V) a ha).weightedRankSum x = a • x a := by
  rw [twoStep_bot_weightedRankSum, hr]
  simp

/-- Quadratic weighted-line calculation for the degree-four correction. -/
theorem twoStep_bot_weightedSqRankSum {M : Type*} [AddCommGroup M] [Module ℝ M]
    {a : ℝ} (ha : 0 < a) (x : ℝ → M) :
    (twoStep (⊥ : Submodule ℂ V) a ha).weightedSqRankSum x =
      (a ^ 2 * (Module.finrank ℂ V : ℝ)) • x a := by
  classical
  unfold weightedSqRankSum
  change (∑ b ∈ ({0, a} : Finset ℝ),
    (b ^ 2 * (((twoStep (⊥ : Submodule ℂ V) a ha).gradedRank b : ℕ) : ℝ)) • x b) = _
  simp [ha.ne, twoStep_bot_gradedRank_jump]

/-- Rank-one quadratic weighted-line calculation. -/
theorem twoStep_bot_weightedSqRankSum_of_finrank_one {M : Type*} [AddCommGroup M] [Module ℝ M]
    {a : ℝ} (ha : 0 < a) (x : ℝ → M) (hr : Module.finrank ℂ V = 1) :
    (twoStep (⊥ : Submodule ℂ V) a ha).weightedSqRankSum x = a ^ 2 • x a := by
  rw [twoStep_bot_weightedSqRankSum, hr]
  simp

/-- The unweighted two-step flag has zero rank-weighted correction. -/
theorem twoStep_top_weightedRankSum {M : Type*} [AddCommGroup M] [Module ℝ M]
    {a : ℝ} (ha : 0 < a) (x : ℝ → M) :
    (twoStep (⊤ : Submodule ℂ V) a ha).weightedRankSum x = 0 := by
  classical
  unfold weightedRankSum
  change (∑ b ∈ ({0, a} : Finset ℝ),
    (b * (((twoStep (⊤ : Submodule ℂ V) a ha).gradedRank b : ℕ) : ℝ)) • x b) = 0
  simp [ha.ne, twoStep_top_gradedRank_jump]

/-- The unweighted flag also has zero quadratic rank correction. -/
theorem twoStep_top_weightedSqRankSum {M : Type*} [AddCommGroup M] [Module ℝ M]
    {a : ℝ} (ha : 0 < a) (x : ℝ → M) :
    (twoStep (⊤ : Submodule ℂ V) a ha).weightedSqRankSum x = 0 := by
  classical
  unfold weightedSqRankSum
  change (∑ b ∈ ({0, a} : Finset ℝ),
    (b ^ 2 * (((twoStep (⊤ : Submodule ℂ V) a ha).gradedRank b : ℕ) : ℝ)) • x b) = 0
  simp [ha.ne, twoStep_top_gradedRank_jump]

end FiniteDimensional

section RegressionTests

/-- A concrete nonzero real-weight calculation, not a vacuous rewrite of zero. -/
example {a : ℝ} (ha : 0 < a) :
    (twoStep (⊥ : Submodule ℂ ℂ) a ha).weightedRankSum (fun _ => (1 : ℝ)) = a := by
  simpa using twoStep_bot_weightedRankSum_of_finrank_one
    (V := ℂ) (M := ℝ) ha (fun _ => (1 : ℝ)) (by simp)

/-- The quadratic input is the square of a nonzero real jump on a line. -/
example {a : ℝ} (ha : 0 < a) :
    (twoStep (⊥ : Submodule ℂ ℂ) a ha).weightedSqRankSum (fun _ => (1 : ℝ)) = a ^ 2 := by
  simpa using twoStep_bot_weightedSqRankSum_of_finrank_one
    (V := ℂ) (M := ℝ) ha (fun _ => (1 : ℝ)) (by simp)

/-- Two split copies of a weighted line double the rank-weighted input. -/
example {a : ℝ} (ha : 0 < a) :
    ((twoStep (⊥ : Submodule ℂ ℂ) a ha).prod
      (twoStep (⊥ : Submodule ℂ ℂ) a ha)).weightedRankSum (fun _ => (1 : ℝ)) = 2 * a := by
  rw [prod_weightedRankSum]
  rw [twoStep_bot_weightedRankSum_of_finrank_one (V := ℂ) (M := ℝ) ha
      (fun _ => (1 : ℝ)) (by simp)]
  simp only [smul_eq_mul, mul_one]
  ring

/-- The mixed double-graded rank at two distinct jump weights is one on a line. -/
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (twoStep (⊥ : Submodule ℂ ℂ) a ha).doubleRank
      (twoStep (⊥ : Submodule ℂ ℂ) b hb) a b = 1 := by
  rw [twoStep_bot_doubleRank_jumps]
  simp

/-- An off-level weight contributes exactly zero, even in a nonzero flag. -/
example {a : ℝ} (ha : 0 < a) :
    (twoStep (⊥ : Submodule ℂ ℂ) a ha).gradedRank (a / 2) = 0 := by
  apply gradedRank_eq_zero_of_not_mem
  have h₀ : a / 2 ≠ 0 := by linarith
  have h₁ : a / 2 ≠ a := by linarith
  simp [twoStep, h₀, h₁]

end RegressionTests


end Flag

end Mochizuki
