module

public import Mochizuki.Parabolic.DoubleGrade
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
/-!
# Finite rank and pair-stratum combinatorics for parabolic Chern data

This module isolates the finite rank bookkeeping used by the parabolic
Chern-class formulas in `docs/Targets.md`.  It has two independent parts.

* From the existing two-flag quotient `Flag.DoubleGr`, we prove the
  inclusion-exclusion formula for `Flag.doubleRank`, the symmetry
  `doubleRank F G a b = doubleRank G F b a`, and the row/column
  decompositions
  `∑ b ∈ G.levels, doubleRank F G a b = gradedRank F a` and
  `∑ a ∈ F.levels, doubleRank F G a b = gradedRank G b`.
  Summing gives `∑ a ∑ b doubleRank F G a b = finrank V`.

* For abstract finite rank data (finite index set of components `I`,
  finite sets of real weights `W i`, finite pair-stratum labels `Z i j`
  with an involution-compatible swap, ranks `r i a` and double ranks
  `r2 i j z a b`), we prove the finite-sum reindexing lemmas and the
  ordered-pair versus unordered-pair identity: the ordered coefficient
  sum equals twice the sum over a chosen half `i < j`, so the factor
  `1/2` in the ordered formula disappears in the unordered formula.
  Concrete nonvacuous numerical instances are checked by `norm_num`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Mochizuki

namespace Flag

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The rank of the denominator of `DoubleGr F G a b`. -/
theorem finrank_doubleLower (F G : Flag V) (a b : ℝ) :
    Module.finrank ℂ ↥(F.doubleLower G a b) =
      Module.finrank ℂ ↥(F.lower a ⊓ G.step b) +
      Module.finrank ℂ ↥(F.step a ⊓ G.lower b) -
      Module.finrank ℂ ↥(F.lower a ⊓ G.lower b) := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (F.lower a ⊓ G.step b) (F.step a ⊓ G.lower b)
  have hinf : (F.lower a ⊓ G.step b) ⊓ (F.step a ⊓ G.lower b) =
      F.lower a ⊓ G.lower b := by
    ext x
    constructor
    · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, G.lower_le b h2⟩, ⟨F.lower_le a h1, h2⟩⟩
  have hC_A : Module.finrank ℂ ↥(F.lower a ⊓ G.lower b) ≤
      Module.finrank ℂ ↥(F.lower a ⊓ G.step b) :=
    Submodule.finrank_mono (inf_le_inf_left _ (G.lower_le b))
  have hC_B : Module.finrank ℂ ↥(F.lower a ⊓ G.lower b) ≤
      Module.finrank ℂ ↥(F.step a ⊓ G.lower b) :=
    Submodule.finrank_mono (inf_le_inf_right _ (F.lower_le a))
  change Module.finrank ℂ ↥((F.lower a ⊓ G.step b) ⊔ (F.step a ⊓ G.lower b)) = _
  rw [hinf] at hsup
  omega

/-- Inclusion-exclusion formula for the double graded rank in terms of the
ranks of the four intersections of steps. -/
theorem doubleRank_eq_finrank_sub (F G : Flag V) (a b : ℝ) :
    doubleRank F G a b =
      (Module.finrank ℂ ↥(F.step a ⊓ G.step b) -
        Module.finrank ℂ ↥(F.lower a ⊓ G.step b)) -
      (Module.finrank ℂ ↥(F.step a ⊓ G.lower b) -
        Module.finrank ℂ ↥(F.lower a ⊓ G.lower b)) := by
  let N : Submodule ℂ V := F.step a ⊓ G.step b
  let D : Submodule ℂ V := F.doubleLower G a b
  have hDle : D ≤ N := F.doubleLower_le G a b
  have hq := Submodule.finrank_quotient_add_finrank (D.comap N.subtype)
  have hsub : Module.finrank ℂ ↥(D.comap N.subtype) = Module.finrank ℂ ↥D :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hDle)
  have hquot : doubleRank F G a b + Module.finrank ℂ ↥D = Module.finrank ℂ ↥N := by
    change Module.finrank ℂ (N ⧸ (D.comap N.subtype)) + Module.finrank ℂ ↥D =
      Module.finrank ℂ ↥N
    rw [← hsub]
    exact hq
  have hlow := finrank_doubleLower F G a b
  -- Name the four intersection ranks and the denominator rank.
  set n : ℕ := Module.finrank ℂ ↥N
  set q : ℕ := doubleRank F G a b
  set d : ℕ := Module.finrank ℂ ↥D
  set al : ℕ := Module.finrank ℂ ↥(F.lower a ⊓ G.step b)
  set bl : ℕ := Module.finrank ℂ ↥(F.step a ⊓ G.lower b)
  set cl : ℕ := Module.finrank ℂ ↥(F.lower a ⊓ G.lower b)
  have hq' : q + d = n := hquot
  have hd' : d = al + bl - cl := by simpa [al, bl, cl, d] using hlow
  have hca : cl ≤ al := by
    dsimp [cl, al]
    exact Submodule.finrank_mono (inf_le_inf_left _ (G.lower_le b))
  have hcb : cl ≤ bl := by
    dsimp [cl, bl]
    exact Submodule.finrank_mono (inf_le_inf_right _ (F.lower_le a))
  have hcla : cl ≤ bl := hcb
  have hal : al ≤ n := by
    dsimp [al, n, N]
    exact Submodule.finrank_mono (inf_le_inf_right _ (F.lower_le a))
  have hbl : bl ≤ n := by
    dsimp [bl, n, N]
    exact Submodule.finrank_mono (inf_le_inf_left _ (G.lower_le b))
  change q = (n - al) - (bl - cl)
  omega

/-- Symmetry of the double graded rank under swapping the two flags. -/
theorem doubleRank_comm (F G : Flag V) (a b : ℝ) :
    doubleRank F G a b = doubleRank G F b a := by
  unfold doubleRank
  exact LinearEquiv.finrank_eq (doubleGrComm F G a b)

/-- The difference of intersection ranks against a step and a lower step is
nonnegative: `F.lower a ∩ S ⊆ F.step a ∩ S`. -/
theorem finrank_lower_inter_le_step_inter (F : Flag V) (a : ℝ) (S : Submodule ℂ V) :
    Module.finrank ℂ ↥(F.lower a ⊓ S) ≤ Module.finrank ℂ ↥(F.step a ⊓ S) :=
  Submodule.finrank_mono (inf_le_inf_right _ (F.lower_le a))

/-- Helper: `h S = dim(F.step a ∩ S) - dim(F.lower a ∩ S)` in `ℤ`. -/
def interDiffRank (F : Flag V) (a : ℝ) (S : Submodule ℂ V) : ℤ :=
  (Module.finrank ℂ ↥(F.step a ⊓ S) : ℤ) -
    (Module.finrank ℂ ↥(F.lower a ⊓ S) : ℤ)

theorem interDiffRank_bot (F : Flag V) (a : ℝ) :
    interDiffRank F a ⊥ = 0 := by
  unfold interDiffRank
  rw [inf_bot_eq, inf_bot_eq]
  simp

theorem interDiffRank_top (F : Flag V) (a : ℝ) :
    interDiffRank F a ⊤ = (gradedRank F a : ℤ) := by
  unfold interDiffRank
  rw [inf_top_eq, inf_top_eq]
  have h := gradedRank_add_finrank_lower F a
  have hZ : (gradedRank F a : ℤ) + (Module.finrank ℂ ↥(F.lower a) : ℤ) =
      (Module.finrank ℂ ↥(F.step a) : ℤ) := by exact_mod_cast h
  omega

private lemma cast_nat_sub_sub (n al bl cl q d : ℕ)
    (hcl : cl ≤ al + bl) (hq : q + d = n) (hd : d = al + bl - cl) :
    (q : ℤ) = ((n : ℤ) - (al : ℤ)) - ((bl : ℤ) - (cl : ℤ)) := by
  have hdZ : (d : ℤ) = (al : ℤ) + (bl : ℤ) - (cl : ℤ) := by
    rw [hd, Nat.cast_sub hcl]
    push_cast
    ring
  have hqZ : (q : ℤ) + (d : ℤ) = (n : ℤ) := by exact_mod_cast hq
  omega

/-- The double rank, cast to `ℤ`, is `interDiffRank` at the step minus
`interDiffRank` at the lower step. -/
theorem doubleRank_cast_eq_interDiffRank (F G : Flag V) (a b : ℝ) :
    (doubleRank F G a b : ℤ) =
      interDiffRank F a (G.step b) - interDiffRank F a (G.lower b) := by
  let N : Submodule ℂ V := F.step a ⊓ G.step b
  let D : Submodule ℂ V := F.doubleLower G a b
  have hDle : D ≤ N := F.doubleLower_le G a b
  have hq := Submodule.finrank_quotient_add_finrank (D.comap N.subtype)
  have hsub : Module.finrank ℂ ↥(D.comap N.subtype) = Module.finrank ℂ ↥D :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hDle)
  have hquot : doubleRank F G a b + Module.finrank ℂ ↥D = Module.finrank ℂ ↥N := by
    change Module.finrank ℂ (N ⧸ (D.comap N.subtype)) + Module.finrank ℂ ↥D =
      Module.finrank ℂ ↥N
    rw [← hsub]
    exact hq
  have hlow := finrank_doubleLower F G a b
  have hcl : Module.finrank ℂ ↥(F.lower a ⊓ G.lower b) ≤
      Module.finrank ℂ ↥(F.lower a ⊓ G.step b) +
        Module.finrank ℂ ↥(F.step a ⊓ G.lower b) := by
    have hca : Module.finrank ℂ ↥(F.lower a ⊓ G.lower b) ≤
        Module.finrank ℂ ↥(F.lower a ⊓ G.step b) :=
      Submodule.finrank_mono (inf_le_inf_left _ (G.lower_le b))
    exact le_trans hca (Nat.le_add_right _ _)
  have h := cast_nat_sub_sub
    (n := Module.finrank ℂ ↥N)
    (al := Module.finrank ℂ ↥(F.lower a ⊓ G.step b))
    (bl := Module.finrank ℂ ↥(F.step a ⊓ G.lower b))
    (cl := Module.finrank ℂ ↥(F.lower a ⊓ G.lower b))
    (q := doubleRank F G a b) (d := Module.finrank ℂ ↥D)
    hcl hquot hlow
  have hN : Module.finrank ℂ ↥N =
      Module.finrank ℂ ↥(F.step a ⊓ G.step b) := rfl
  rw [hN] at h
  unfold interDiffRank
  exact h

/-- Row decomposition: for a fixed level `a` of `F`, the double graded
ranks over all levels of `G` sum to the graded rank of `F` at `a`. -/
theorem sum_doubleRank_right (F G : Flag V) (a : ℝ) :
    ∑ b ∈ G.levels, doubleRank F G a b = gradedRank F a := by
  have hdouble := doubleRank_cast_eq_interDiffRank (F := F) (G := G) (a := a)
  let term : ℝ → ℤ := fun b => (doubleRank F G a b : ℤ)
  let H : Submodule ℂ V → ℤ := interDiffRank F a
  by_cases hne : G.levels.Nonempty
  · let l := G.levels.sort (· ≤ ·)
    have hlist : ∀ t, t ∈ l ↔ t ∈ G.levels := fun t => Finset.mem_sort (· ≤ ·)
    have hnodup : l.Nodup := Finset.sort_nodup G.levels (· ≤ ·)
    have hpair_le : l.Pairwise (· ≤ ·) := Finset.pairwise_sort G.levels (· ≤ ·)
    have hpair_ne : l.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp hnodup
    have hsorted : l.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem] at hpair_le hpair_ne ⊢
      intro i j hi hj hij
      exact lt_of_le_of_ne (hpair_le i j hi hj hij) (hpair_ne i j hi hj hij)
    have hlen_pos : 0 < l.length := by
      rw [Finset.length_sort]
      exact Finset.card_pos.mpr hne
    have hlower0 : G.lower l[0] = ⊥ :=
      lower_eq_bot_of_sorted_head G l hlist hsorted hlen_pos
    have hlastTop : G.step l[l.length - 1] = ⊤ :=
      step_last_eq_top G l hlist hsorted hlen_pos
    have hterm0 : term l[0] = H (G.step l[0]) - H ⊥ := by
      dsimp [term, H]
      rw [hdouble l[0], hlower0]
    have htermk : ∀ k (hk : k + 1 < l.length),
        term l[k+1] = H (G.step l[k+1]) - H (G.step l[k]) := by
      intro k hk
      have hadj : G.lower l[k+1] = G.step l[k] := by
        have hk' : k + 1 < l.length := hk
        have := lower_eq_of_sorted_adjacent G l hlist hsorted k hk'
        simpa using this
      dsimp [term, H]
      rw [hdouble l[k+1], hadj]
    have htel : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ l.length),
        (List.take k (l.map term)).sum = H (G.step l[k-1]) - H ⊥ := by
      intro k hk1
      induction k, hk1 using Nat.le_induction with
      | base =>
        intro _
        have hsum1 : (List.take 1 (l.map term)).sum = term l[0] := by
          rw [List.sum_take_succ (l.map term) 0 (by simpa using hlen_pos)]
          rw [List.getElem_map]
          simp
        rw [hsum1, hterm0]
      | succ k hk1 ih =>
        intro hkn
        have hltk : k < l.length := Nat.lt_of_succ_le hkn
        have hsum : (List.take (k+1) (l.map term)).sum =
            (List.take k (l.map term)).sum + term l[k] := by
          rw [List.sum_take_succ (l.map term) k (by simpa using hltk)]
          congr 1
          rw [List.getElem_map]
        rw [hsum, ih (Nat.le_of_lt hltk)]
        have hadj : term l[k] = H (G.step l[k]) - H (G.step l[k-1]) := by
          have hkpos : k - 1 + 1 = k := Nat.sub_add_cancel hk1
          have hlt : k - 1 + 1 < l.length := by simpa [hkpos] using hltk
          have h := htermk (k-1) hlt
          simpa [hkpos] using h
        rw [hadj]
        have hidx : k + 1 - 1 = k := by omega
        simp only [hidx]
        ring
    have hfinal := htel l.length (by omega) le_rfl
    have htake : (List.take l.length (l.map term)).sum = (l.map term).sum := by
      have htl := List.take_length (l := List.map term l)
      rw [List.length_map] at htl
      rw [htl]
    rw [htake] at hfinal
    have htop : H (G.step l[l.length - 1]) = (gradedRank F a : ℤ) := by
      dsimp [H]
      rw [hlastTop, interDiffRank_top]
    have hbot : H ⊥ = 0 := by
      dsimp [H]
      exact interDiffRank_bot F a
    rw [htop, hbot, sub_zero] at hfinal
    have hsumto : ∑ b ∈ G.levels, term b = (l.map term).sum := by
      rw [← Finset.sort_toFinset G.levels (· ≤ ·)]
      exact List.sum_toFinset term hnodup
    have hcast : (∑ b ∈ G.levels, (doubleRank F G a b : ℤ)) = (gradedRank F a : ℤ) := by
      rw [show (∑ b ∈ G.levels, (doubleRank F G a b : ℤ)) =
          ∑ b ∈ G.levels, term b from rfl]
      rw [hsumto]
      exact hfinal
    have hcast' : ((∑ b ∈ G.levels, doubleRank F G a b : ℕ) : ℤ) = (gradedRank F a : ℤ) := by
      push_cast
      exact hcast
    exact_mod_cast hcast'
  · have hempty : G.levels = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨t0, ht0⟩ := G.exhaustive
    have hstepbot : ∀ t, G.step t = ⊥ := by
      intro t
      exact G.step_eq_bot_of_forall_lt (by simp [hempty])
    have htopbot : (⊤ : Submodule ℂ V) = ⊥ := by
      rw [← ht0, hstepbot t0]
    have hV0 : Module.finrank ℂ V = 0 := by
      have htop : Module.finrank ℂ ↥(⊤ : Submodule ℂ V) = Module.finrank ℂ V := finrank_top ℂ V
      have hbot : Module.finrank ℂ ↥(⊥ : Submodule ℂ V) = 0 := finrank_bot ℂ V
      rw [htopbot] at htop
      omega
    have hstep0 : Module.finrank ℂ ↥(F.step a) = 0 := by
      have hle : Module.finrank ℂ ↥(F.step a) ≤ Module.finrank ℂ V :=
        Submodule.finrank_le (F.step a)
      omega
    have hgr : gradedRank F a = 0 := by
      unfold gradedRank
      have h := gradedRank_add_finrank_lower F a
      omega
    rw [hempty, Finset.sum_empty, hgr]

/-- Column decomposition, obtained from symmetry. -/
theorem sum_doubleRank_left (F G : Flag V) (b : ℝ) :
    ∑ a ∈ F.levels, doubleRank F G a b = gradedRank G b := by
  rw [← sum_doubleRank_right G F b]
  refine Finset.sum_congr rfl ?_
  intro a _
  exact doubleRank_comm F G a b

/-- Total double-graded rank decomposition. -/
theorem sum_doubleRank_total (F G : Flag V) :
    ∑ a ∈ F.levels, ∑ b ∈ G.levels, doubleRank F G a b = Module.finrank ℂ V := by
  calc
    ∑ a ∈ F.levels, ∑ b ∈ G.levels, doubleRank F G a b
        = ∑ a ∈ F.levels, gradedRank F a := by
          refine Finset.sum_congr rfl ?_
          intro a _
          exact sum_doubleRank_right F G a
    _ = Module.finrank ℂ V := sum_gradedRank_levels F

/-- Total double-graded rank decomposition with the sum order reversed. -/
theorem sum_doubleRank_total' (F G : Flag V) :
    ∑ b ∈ G.levels, ∑ a ∈ F.levels, doubleRank F G a b = Module.finrank ℂ V := by
  calc
    ∑ b ∈ G.levels, ∑ a ∈ F.levels, doubleRank F G a b
        = ∑ b ∈ G.levels, gradedRank G b := by
          refine Finset.sum_congr rfl ?_
          intro b _
          exact sum_doubleRank_left F G b
    _ = Module.finrank ℂ V := sum_gradedRank_levels G

/-- Each double graded rank at a level is bounded by the corresponding
single graded rank. -/
theorem doubleRank_le_gradedRank_of_mem {F G : Flag V} {a b : ℝ}
    (hb : b ∈ G.levels) : doubleRank F G a b ≤ gradedRank F a := by
  rw [← sum_doubleRank_right F G a]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb

end

end Flag

/-! ## Finite component, weight and pair-stratum sums -/

section FinitePairSums

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Z : I → I → Type*} [∀ i j, Fintype (Z i j)]

/-- Contribution of one ordered pair `(i, j)` of components to the
pair-stratum coefficient sum (without the class `[Z]`). -/
def pairInner (W : I → Finset ℝ) (r2 : ∀ i j, Z i j → ℝ → ℝ → ℕ) (i j : I) : ℝ :=
  ∑ z : Z i j, ∑ a ∈ W i, ∑ b ∈ W j, a * b * (r2 i j z a b : ℝ)

/-- The ordered-pair coefficient sum from `docs/Targets.md`.  The diagonal
`i = j` is excluded, as in the displayed formula. -/
def orderedPairCoeff (W : I → Finset ℝ) (r2 : ∀ i j, Z i j → ℝ → ℝ → ℕ) : ℝ :=
  ∑ i, ∑ j, if i = j then (0 : ℝ) else pairInner W r2 i j

/-- Reindexing the pair-stratum label through the swap equivalence and
renaming the two weights shows that the ordered pair contribution is
symmetric. -/
theorem pairInner_swap (W : I → Finset ℝ) (r2 : ∀ i j, Z i j → ℝ → ℝ → ℕ)
    (swapZ : ∀ i j, Z i j ≃ Z j i)
    (r2_swap : ∀ i j (z : Z i j) (a b : ℝ),
      r2 j i (swapZ i j z) b a = r2 i j z a b)
    (i j : I) : pairInner W r2 j i = pairInner W r2 i j := by
  unfold pairInner
  rw [← Fintype.sum_equiv (swapZ i j)
    (fun z : Z i j => ∑ b ∈ W j, ∑ a ∈ W i, b * a * (r2 j i (swapZ i j z) b a : ℝ))
    (fun z' : Z j i => ∑ b ∈ W j, ∑ a ∈ W i, b * a * (r2 j i z' b a : ℝ))
    (fun z => rfl)]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [r2_swap i j z a b]
  ring

/-- The ordered coefficient sum as a sum over all pairs of components,
with the diagonal set to zero. -/
theorem orderedPairCoeff_eq_sum_prod (W : I → Finset ℝ)
    (r2 : ∀ i j, Z i j → ℝ → ℝ → ℕ) :
    orderedPairCoeff W r2 =
      ∑ p : I × I, if p.1 = p.2 then (0 : ℝ) else pairInner W r2 p.1 p.2 := by
  unfold orderedPairCoeff
  rw [← Fintype.sum_prod_type
    (f := fun p : I × I => if p.1 = p.2 then (0 : ℝ) else pairInner W r2 p.1 p.2)]

/-- The unordered-pair coefficient sum: choose the half `i < j` using a
linear order on the finite component set.  This is the version with the
factor `1/2` omitted. -/
noncomputable def unorderedPairCoeff [LinearOrder I] (W : I → Finset ℝ)
    (r2 : ∀ i j, Z i j → ℝ → ℝ → ℕ) : ℝ := by
  classical
  exact ∑ p ∈ Finset.univ.filter (fun p : I × I => p.1 < p.2),
    pairInner W r2 p.1 p.2

/-- **Ordered versus unordered pairs.**  Under the symmetry of the double
graded rank data (swapping `i, j` and `a, b` simultaneously), the ordered
pair sum is twice the unordered pair sum.  Hence the factor `1/2` in the
ordered formula is exactly cancelled when one sums over unordered pairs
`i < j`. -/
theorem orderedPairCoeff_eq_two_mul_unordered [LinearOrder I]
    (W : I → Finset ℝ) (r2 : ∀ i j, Z i j → ℝ → ℝ → ℕ)
    (swapZ : ∀ i j, Z i j ≃ Z j i)
    (r2_swap : ∀ i j (z : Z i j) (a b : ℝ),
      r2 j i (swapZ i j z) b a = r2 i j z a b) :
    orderedPairCoeff W r2 = 2 * unorderedPairCoeff W r2 := by
  classical
  have hcomm : ∀ i j, pairInner W r2 j i = pairInner W r2 i j :=
    fun i j => pairInner_swap W r2 swapZ r2_swap i j
  rw [orderedPairCoeff_eq_sum_prod]
  have hsplit : ∀ p : I × I,
      (if p.1 = p.2 then (0 : ℝ) else pairInner W r2 p.1 p.2) =
        (if p.1 < p.2 then pairInner W r2 p.1 p.2 else 0) +
          (if p.2 < p.1 then pairInner W r2 p.1 p.2 else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · have hne : p.1 ≠ p.2 := ne_of_lt hlt
      have hnot : ¬ p.2 < p.1 := not_lt.mpr hlt.le
      simp [hne, hlt, hnot]
    · simp [heq]
    · have hne : p.1 ≠ p.2 := ne_of_gt hgt
      have hnot : ¬ p.1 < p.2 := not_lt.mpr hgt.le
      simp [hne, hgt, hnot]
  rw [Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_add_distrib]
  have hA : (∑ p : I × I, if p.1 < p.2 then pairInner W r2 p.1 p.2 else 0) =
      unorderedPairCoeff W r2 := by
    unfold unorderedPairCoeff
    rw [Finset.sum_filter]
  have hB : (∑ p : I × I, if p.2 < p.1 then pairInner W r2 p.1 p.2 else 0) =
      ∑ p : I × I, if p.1 < p.2 then pairInner W r2 p.1 p.2 else 0 := by
    refine Fintype.sum_equiv (Equiv.prodComm I I) _ _ ?_
    intro p
    have hp : (Equiv.prodComm I I p).1 = p.2 ∧ (Equiv.prodComm I I p).2 = p.1 := by
      simp [Equiv.prodComm]
    rw [hp.1, hp.2]
    by_cases h : p.2 < p.1
    · simp [h, hcomm p.1 p.2]
    · simp [h]
  rw [hA, hB, hA]
  ring

/-- Additivity of `pairInner` in the double ranks. -/
theorem pairInner_add (W : I → Finset ℝ)
    (r2 s2 : ∀ i j, Z i j → ℝ → ℝ → ℕ) (i j : I) :
    pairInner W (fun i j z a b => r2 i j z a b + s2 i j z a b) i j =
      pairInner W r2 i j + pairInner W s2 i j := by
  unfold pairInner
  simp_rw [Nat.cast_add, mul_add, Finset.sum_add_distrib]

/-- Additivity of the ordered coefficient in the double ranks. -/
theorem orderedPairCoeff_add (W : I → Finset ℝ)
    (r2 s2 : ∀ i j, Z i j → ℝ → ℝ → ℕ) :
    orderedPairCoeff W (fun i j z a b => r2 i j z a b + s2 i j z a b) =
      orderedPairCoeff W r2 + orderedPairCoeff W s2 := by
  unfold orderedPairCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp [h, pairInner_add]

/-- Weighted single-component rank sum, the pure rank input to the
`∑ a r^i_a d_i` correction. -/
def weightedRank (W : I → Finset ℝ) (r : I → ℝ → ℕ) : ℝ :=
  ∑ i, ∑ a ∈ W i, a * (r i a : ℝ)

theorem weightedRank_add (W : I → Finset ℝ) (r s : I → ℝ → ℕ) :
    weightedRank W (fun i a => r i a + s i a) =
      weightedRank W r + weightedRank W s := by
  unfold weightedRank
  simp_rw [Nat.cast_add, mul_add, Finset.sum_add_distrib]

/-- Weighted double-rank coefficient sum, the pure rank input to the
quadratic `∑ a^2 r^i_a d_i^2` correction. -/
def weightedSqRank (W : I → Finset ℝ) (r : I → ℝ → ℕ) : ℝ :=
  ∑ i, ∑ a ∈ W i, a * a * (r i a : ℝ)

theorem weightedSqRank_add (W : I → Finset ℝ) (r s : I → ℝ → ℕ) :
    weightedSqRank W (fun i a => r i a + s i a) =
      weightedSqRank W r + weightedSqRank W s := by
  unfold weightedSqRank
  simp_rw [Nat.cast_add, mul_add, Finset.sum_add_distrib]

end FinitePairSums

/-! ## Nonvacuous numerical instances

Two components, each with one nonzero real weight, and a possibly
disconnected intersection with two irreducible pair-stratum components.
The diagonal ranks are set to a junk value `100` to check that the
ordered and unordered formulas exclude `i = j`.
-/

section NumericalInstances

open Classical

abbrev testZ (_i _j : Fin 2) : Type := Fin 2

noncomputable def testW : Fin 2 → Finset ℝ := fun i =>
  if i = 0 then ({1 / 2} : Finset ℝ) else ({1 / 3} : Finset ℝ)

noncomputable def testR2 : ∀ i j, testZ i j → ℝ → ℝ → ℕ := fun i j z _a _b =>
  if i = 0 ∧ j = 1 then (if z = 0 then 1 else 2)
  else if i = 1 ∧ j = 0 then (if z = 0 then 1 else 2)
  else 100

lemma testR2_swap : ∀ i j (z : testZ i j) (a b : ℝ),
    testR2 j i ((fun _ _ => Equiv.refl (Fin 2)) i j z) b a = testR2 i j z a b := by
  intro i j z a b
  fin_cases i <;> fin_cases j <;> simp [testR2]
  all_goals (split_ifs with hz <;> simp [hz])

theorem test_orderedPairCoeff_value : orderedPairCoeff (Z := testZ) testW testR2 = 1 := by
  simp [orderedPairCoeff, pairInner, Fin.sum_univ_two, testW, testR2]
  norm_num

theorem test_unorderedPairCoeff_value : unorderedPairCoeff (Z := testZ) testW testR2 = 1 / 2 := by
  have hfilter : Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2) =
      {((0 : Fin 2), (1 : Fin 2))} := by
    decide
  rw [unorderedPairCoeff, hfilter]
  simp [pairInner, Fin.sum_univ_two, testW, testR2]
  norm_num

theorem test_ordered_two_mul_unordered : orderedPairCoeff (Z := testZ) testW testR2 =
    2 * unorderedPairCoeff (Z := testZ) testW testR2 :=
  orderedPairCoeff_eq_two_mul_unordered testW testR2
    (fun _ _ => Equiv.refl (Fin 2)) testR2_swap

theorem test_weightedRank_value : weightedRank (I := Fin 2) testW (fun _ _ => 1) = 1 / 2 + 1 / 3 := by
  simp [weightedRank, Fin.sum_univ_two, testW]

theorem test_weightedRank_add_value : weightedRank (I := Fin 2) testW (fun i _ => if i = 0 then 2 else 1) =
      weightedRank (I := Fin 2) testW (fun i _ => if i = 0 then 1 else 0) +
        weightedRank (I := Fin 2) testW (fun _ _ => 1) := by
  simp [weightedRank, Fin.sum_univ_two, testW]
  norm_num

end NumericalInstances

end Mochizuki
