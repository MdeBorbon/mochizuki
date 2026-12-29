module

public import Mochizuki.Parabolic.GradedMap
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Tactic.Linarith

/-!
Double graded pieces for two flags on the same vector space and the rank
telescoping for a single finite flag. This supplies the algebra of Plan A:
the quotient `DoubleGr F G a b`, its symmetry, and the identity
`∑ t ∈ F.levels, finrank (F.Gr t) = finrank V`.
-/

@[expose] public section

namespace Mochizuki

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Flag

/-- The numerator of the double graded piece: both steps at `a` and `b`. -/
def doubleStep (F G : Flag V) (a b : ℝ) : Submodule ℂ V :=
  F.step a ⊓ G.step b

/-- The denominator of the double graded piece. -/
def doubleLower (F G : Flag V) (a b : ℝ) : Submodule ℂ V :=
  (F.lower a ⊓ G.step b) ⊔ (F.step a ⊓ G.lower b)

theorem doubleLower_le (F G : Flag V) (a b : ℝ) :
    F.doubleLower G a b ≤ F.doubleStep G a b := by
  refine sup_le ?_ ?_
  · exact le_inf (inf_le_left.trans (F.lower_le a)) inf_le_right
  · exact le_inf inf_le_left (inf_le_right.trans (G.lower_le b))

/-- The two-flag bigraded piece `G^{12}_{a,b}` of a pair of flags. -/
abbrev DoubleGr (F G : Flag V) (a b : ℝ) :=
  (F.doubleStep G a b) ⧸
    ((F.doubleLower G a b).comap (F.doubleStep G a b).subtype)

/-- The canonical quotient map onto `DoubleGr F G a b`. -/
def doubleGrMk (F G : Flag V) (a b : ℝ) :
    F.doubleStep G a b →ₗ[ℂ] F.DoubleGr G a b :=
  ((F.doubleLower G a b).comap (F.doubleStep G a b).subtype).mkQ

@[simp] theorem doubleGrMk_apply (F G : Flag V) (a b : ℝ) (x : F.doubleStep G a b) :
    F.doubleGrMk G a b x = Submodule.Quotient.mk x := rfl

/-- Quotients of equal submodules by equal denominators are linearly
equivalent. -/
noncomputable def quotEquivOfEqSubmodule
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    {N₁ N₂ : Submodule ℂ M} (hN : N₁ = N₂)
    {D₁ D₂ : Submodule ℂ M} (hD : D₁ = D₂) :
    (N₁ ⧸ D₁.comap N₁.subtype) ≃ₗ[ℂ] (N₂ ⧸ D₂.comap N₂.subtype) := by
  let e : N₁ ≃ₗ[ℂ] N₂ := LinearEquiv.ofEq N₁ N₂ hN
  let f : N₁ →ₗ[ℂ] N₂ ⧸ D₂.comap N₂.subtype :=
    (D₂.comap N₂.subtype).mkQ.comp e.toLinearMap
  have hf : D₁.comap N₁.subtype ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker]
    change (D₂.comap N₂.subtype).mkQ (e x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (e x : M) ∈ D₂
    have hx' : (x : M) ∈ D₁ := hx
    have hev : (e x : M) = x := rfl
    rw [hev, ← hD]
    exact hx'
  let F : (N₁ ⧸ D₁.comap N₁.subtype) →ₗ[ℂ] (N₂ ⧸ D₂.comap N₂.subtype) :=
    (D₁.comap N₁.subtype).liftQ f hf
  have heq : ∀ x : N₁,
      F ((D₁.comap N₁.subtype).mkQ x) = (D₂.comap N₂.subtype).mkQ (e x) := by
    intro x
    change ((D₁.comap N₁.subtype).liftQ f hf) (Submodule.Quotient.mk x) = f x
    exact (Submodule.liftQ_apply (p := D₁.comap N₁.subtype) (f := f) (h := hf) x)
  let g : N₂ →ₗ[ℂ] N₁ ⧸ D₁.comap N₁.subtype :=
    (D₁.comap N₁.subtype).mkQ.comp e.symm.toLinearMap
  have hg : D₂.comap N₂.subtype ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.mem_ker]
    change (D₁.comap N₁.subtype).mkQ (e.symm x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (e.symm x : M) ∈ D₁
    have hx' : (x : M) ∈ D₂ := hx
    have hev : (e.symm x : M) = x := rfl
    rw [hev, hD]
    exact hx'
  let G : (N₂ ⧸ D₂.comap N₂.subtype) →ₗ[ℂ] (N₁ ⧸ D₁.comap N₁.subtype) :=
    (D₂.comap N₂.subtype).liftQ g hg
  have heq' : ∀ x : N₂,
      G ((D₂.comap N₂.subtype).mkQ x) = (D₁.comap N₁.subtype).mkQ (e.symm x) := by
    intro x
    change ((D₂.comap N₂.subtype).liftQ g hg) (Submodule.Quotient.mk x) = g x
    exact (Submodule.liftQ_apply (p := D₂.comap N₂.subtype) (f := g) (h := hg) x)
  refine
    { toFun := F
      invFun := G
      map_add' := F.map_add
      map_smul' := F.map_smul
      left_inv := ?_
      right_inv := ?_ }
  · intro y
    refine Submodule.Quotient.induction_on _ y ?_
    intro x
    change G (F ((D₁.comap N₁.subtype).mkQ x)) = (D₁.comap N₁.subtype).mkQ x
    rw [heq, heq']
    simp
  · intro y
    refine Submodule.Quotient.induction_on _ y ?_
    intro x
    change F (G ((D₂.comap N₂.subtype).mkQ x)) = (D₂.comap N₂.subtype).mkQ x
    rw [heq', heq]
    simp

theorem doubleStep_comm (F G : Flag V) (a b : ℝ) :
    F.doubleStep G a b = G.doubleStep F b a := by
  simp [doubleStep, inf_comm]

theorem doubleLower_comm (F G : Flag V) (a b : ℝ) :
    F.doubleLower G a b = G.doubleLower F b a := by
  simp [doubleLower, inf_comm, sup_comm]

/-- Symmetry of the double graded piece under swapping the two flags and
the two weights. -/
noncomputable def doubleGrComm (F G : Flag V) (a b : ℝ) :
    F.DoubleGr G a b ≃ₗ[ℂ] G.DoubleGr F b a :=
  quotEquivOfEqSubmodule (doubleStep_comm F G a b) (doubleLower_comm F G a b)

/-- A flag whose strict lower step at `u` lies below every listed level is
trivial. -/
theorem step_eq_bot_of_forall_lt (F : Flag V) {u : ℝ}
    (h : ∀ w ∈ F.levels, u < w) : F.step u = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  by_contra hx0
  obtain ⟨w, hw, hwu, hxw⟩ := F.attained u x hx hx0
  exact (not_lt.mpr hwu) (h w hw)

theorem lower_eq_bot_of_sorted_head (F : Flag V) (l : List ℝ)
    (hlist : ∀ t, t ∈ l ↔ t ∈ F.levels)
    (hsorted : l.Pairwise (· < ·)) (hlen : 0 < l.length) :
    F.lower l[0] = ⊥ := by
  rw [eq_bot_iff, Flag.lower]
  refine iSup_le fun u => ?_
  refine iSup_le fun hu => ?_
  apply le_of_eq
  apply F.step_eq_bot_of_forall_lt
  intro w hw
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hlist w).mpr hw)
  have h0le : l[0] ≤ l[j] := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted) 0 j hlen hj hjpos)
  have : u < w := by rw [← hjeq]; linarith
  exact this

theorem step_last_eq_top (F : Flag V) (l : List ℝ)
    (hlist : ∀ t, t ∈ l ↔ t ∈ F.levels)
    (hsorted : l.Pairwise (· < ·)) (hlen : 0 < l.length) :
    F.step l[l.length - 1] = ⊤ := by
  have hlast : l.length - 1 < l.length := Nat.sub_lt hlen Nat.zero_lt_one
  obtain ⟨t0, ht0⟩ := F.exhaustive
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · rw [hx]; exact (F.step _).zero_mem
  have hx0 : x ∈ F.step t0 := by rw [ht0]; exact Submodule.mem_top
  obtain ⟨w, hw, _, hxw⟩ := F.attained t0 x hx0 hx
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hlist w).mpr hw)
  have hle_last : w ≤ l[l.length - 1] := by
    rw [← hjeq]
    have hjle : j ≤ l.length - 1 := by omega
    rcases eq_or_lt_of_le hjle with h_eq | h_lt
    · subst j
      exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted) j (l.length - 1) hj hlast h_lt)
  exact F.mono hle_last hxw

theorem lower_eq_of_sorted_adjacent (F : Flag V) (l : List ℝ)
    (hlist : ∀ t, t ∈ l ↔ t ∈ F.levels)
    (hsorted : l.Pairwise (· < ·)) (i : ℕ) (hi : i + 1 < l.length) :
    F.lower l[i+1] = F.step l[i] := by
  have hia : i < l.length := Nat.lt_of_succ_lt hi
  have hlt : l[i] < l[i+1] :=
    (List.pairwise_iff_getElem.mp hsorted) i (i+1) hia hi (Nat.lt_succ_self i)
  refine le_antisymm ?_ (F.le_lower hlt)
  rw [Flag.lower]
  refine iSup_le fun u => ?_
  refine iSup_le fun hu => ?_
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact (F.step _).zero_mem
  obtain ⟨w, hw, hwu, hxw⟩ := F.attained u x hx hx0
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hlist w).mpr hw)
  have hle_wi : w ≤ l[i] := by
    rw [← hjeq]
    have hji : ¬ i < j := by
      intro hij
      have hle : l[j] ≤ u := by rw [hjeq]; exact hwu
      have hge : i + 1 ≤ j := Nat.succ_le_of_lt hij
      have hstep_le : l[i+1] ≤ l[j] := by
        rcases eq_or_lt_of_le hge with h_eqj | h_ltj
        · subst j
          exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted) (i+1) j hi hj h_ltj)
      linarith
    have hji' : j ≤ i := Nat.le_of_not_lt hji
    rcases eq_or_lt_of_le hji' with h_eq | h_lt
    · subst j
      exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted) j i hj hia h_lt)
  exact F.mono hle_wi hxw

section FiniteDimensional

variable [FiniteDimensional ℂ V]

/-- The rank of the graded piece at a level. -/
noncomputable def gradedRank (F : Flag V) (t : ℝ) : ℕ :=
  Module.finrank ℂ (F.Gr t)

/-- The rank of a double graded piece. -/
noncomputable def doubleRank (F G : Flag V) (a b : ℝ) : ℕ :=
  Module.finrank ℂ (F.DoubleGr G a b)

theorem gradedRank_add_finrank_lower (F : Flag V) (t : ℝ) :
    Module.finrank ℂ (F.Gr t) + Module.finrank ℂ (F.lower t) =
      Module.finrank ℂ (F.step t) := by
  let N : Submodule ℂ V := F.step t
  let D : Submodule ℂ V := F.lower t
  have hD : D ≤ N := F.lower_le t
  let p : Submodule ℂ N := D.comap N.subtype
  have hq := Submodule.finrank_quotient_add_finrank p
  have he : Module.finrank ℂ p = Module.finrank ℂ D :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hD)
  change Module.finrank ℂ (N ⧸ p) + Module.finrank ℂ D = Module.finrank ℂ N
  rw [← he]
  exact hq

/-- Telescoping identity for the graded ranks of a finite flag. -/
theorem sum_gradedRank_levels (F : Flag V) :
    ∑ t ∈ F.levels, Module.finrank ℂ (F.Gr t) = Module.finrank ℂ V := by
  let f : ℝ → ℕ := fun t => Module.finrank ℂ (F.Gr t)
  let g : ℝ → ℕ := fun t => Module.finrank ℂ (F.step t)
  have hrank : ∀ t, f t + Module.finrank ℂ (F.lower t) = g t :=
    fun t => gradedRank_add_finrank_lower F t
  by_cases hne : F.levels.Nonempty
  · let l := F.levels.sort (· ≤ ·)
    have hlist : ∀ t, t ∈ l ↔ t ∈ F.levels := fun t => Finset.mem_sort (· ≤ ·)
    have hnodup : l.Nodup := Finset.sort_nodup F.levels (· ≤ ·)
    have hpair_le : l.Pairwise (· ≤ ·) := Finset.pairwise_sort F.levels (· ≤ ·)
    have hpair_ne : l.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp hnodup
    have hsorted : l.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem] at hpair_le hpair_ne ⊢
      intro i j hi hj hij
      exact lt_of_le_of_ne (hpair_le i j hi hj hij) (hpair_ne i j hi hj hij)
    have hlen_pos : 0 < l.length := by
      rw [Finset.length_sort]
      exact Finset.card_pos.mpr hne
    have hlower0 : F.lower l[0] = ⊥ :=
      lower_eq_bot_of_sorted_head F l hlist hsorted hlen_pos
    have hlastTop : F.step l[l.length - 1] = ⊤ :=
      step_last_eq_top F l hlist hsorted hlen_pos
    have htel : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ l.length),
        ((List.take k (l.map f)).sum) = g (l[k-1]'(by omega)) := by
      intro k hk1
      induction k, hk1 using Nat.le_induction with
      | base =>
        intro _
        have hsum1 : (List.take 1 (l.map f)).sum = f l[0] := by
          rw [List.sum_take_succ (l.map f) 0 (by simpa using hlen_pos)]
          rw [List.getElem_map]
          simp
        have h0 : f l[0] = g l[0] := by
          have hr := hrank l[0]
          rw [hlower0] at hr
          simpa using hr
        simpa [hsum1] using h0
      | succ k hk1 ih =>
        intro hkn
        have hltk : k < l.length := Nat.lt_of_succ_le hkn
        have hsum : (List.take (k+1) (l.map f)).sum =
            (List.take k (l.map f)).sum + f l[k] := by
          rw [List.sum_take_succ (l.map f) k (by simpa using hltk)]
          congr 1
          rw [List.getElem_map]
        rw [hsum, ih (Nat.le_of_lt hltk)]
        have hadj : F.lower l[k] = F.step l[k-1] := by
          have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
          have hidx : k - 1 + 1 < l.length := by
            simpa [hk_eq] using hltk
          have hres := lower_eq_of_sorted_adjacent F l hlist hsorted (k-1) hidx
          simpa [hk_eq] using hres
        have hr := hrank l[k]
        rw [hadj] at hr
        rw [add_comm]
        exact hr
    have hnlen : l.length ≤ l.length := le_rfl
    have hfinal := htel l.length (by omega) hnlen
    have htake : (List.take l.length (l.map f)).sum = (l.map f).sum := by
      have htl := List.take_length (l := List.map f l)
      rw [List.length_map] at htl
      rw [htl]
    rw [htake] at hfinal
    have htop : g l[l.length - 1] = Module.finrank ℂ V := by
      dsimp [g]
      rw [hlastTop, finrank_top]
    rw [htop] at hfinal
    have hsumto : F.levels.sum f = (l.map f).sum := by
      rw [← Finset.sort_toFinset F.levels (· ≤ ·)]
      exact List.sum_toFinset f hnodup
    change F.levels.sum f = Module.finrank ℂ V
    rw [hsumto, hfinal]
  · have hempty : F.levels = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hstepbot : ∀ t, F.step t = ⊥ := by
      intro t
      exact F.step_eq_bot_of_forall_lt (by simp [hempty])
    obtain ⟨t0, ht0⟩ := F.exhaustive
    have htopbot : (⊤ : Submodule ℂ V) = ⊥ := by
      rw [← ht0, hstepbot t0]
    have hsub : Subsingleton V := by
      refine ⟨fun x y => ?_⟩
      have hx : x ∈ (⊥ : Submodule ℂ V) := by rw [← htopbot]; exact Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule ℂ V) := by rw [← htopbot]; exact Submodule.mem_top
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]
    rw [hempty, Finset.sum_empty]
    exact (Module.finrank_zero_iff (R := ℂ) (M := V)).mpr hsub |>.symm

end FiniteDimensional

end Flag

end Mochizuki
