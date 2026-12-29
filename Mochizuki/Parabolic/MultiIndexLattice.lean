module

public import Mochizuki.Parabolic.CoordinateIteration
public import Mochizuki.Parabolic.GrowthLattice
public import Mochizuki.Parabolic.LatticeOrder

/-!
Multi-index growth lattices and periodicity laws.

For `k` coordinates, a frame of norm `∏ |x_i|^{-α_i}` and lattice exponent
vector `b` gives the growth condition `FinGrowthBoundAtZero f (α - b)` and the
coordinatewise lattice monomial `∏ x_i ^ latticeOrder (α_i) (b_i)`.
We record the weighted formulation, its identification with the finite-fiber
factor predicate, and the periodicity law for shifting `b` by an integral
vector, which is the local rank-one form of `E_{b+m} = E_b` twisted by the
corresponding coordinate monomial.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology Metric Set
open scoped Topology BigOperators

/-- Weighted growth in a rank-one frame with norm `∏ |x_i|^{-α_i}`. -/
def MultiWeightedSectionGrowth {k : ℕ} (f : (Fin k → ℂ) → ℂ)
    (α b : Fin k → ℝ) : Prop :=
  FinGrowthBoundAtZero f (fun i => α i - b i)

/-- Holomorphic factorization through the coordinatewise lattice monomial
`∏ x_i ^ latticeOrder (α_i) (b_i)`. -/
def MultiLatticeFactor {k : ℕ} (f : (Fin k → ℂ) → ℂ)
    (α b : Fin k → ℝ) : Prop :=
  HasFinHolomorphicFactorAtZero f (fun i => α i - b i)

/-- The weighted growth predicate is definitionally the finite-coordinate
growth predicate at the difference vector `α - b`. -/
theorem multiWeightedSectionGrowth_iff {k : ℕ} (f : (Fin k → ℂ) → ℂ)
    (α b : Fin k → ℝ) :
    MultiWeightedSectionGrowth f α b ↔
      FinGrowthBoundAtZero f (fun i => α i - b i) := Iff.rfl

/-- The lattice factor predicate uses exactly the coordinatewise ceilings
`latticeOrder (α_i) (b_i)`. -/
theorem multiLatticeFactor_iff_hasFinHolomorphicFactorAtZero {k : ℕ}
    (f : (Fin k → ℂ) → ℂ) (α b : Fin k → ℝ) :
    MultiLatticeFactor f α b ↔
      HasFinHolomorphicFactorAtZero f (fun i => α i - b i) := Iff.rfl

@[simp] theorem coordinateMonomial_ne_zero {k : ℕ} (n : Fin k → ℤ)
    (x : Fin k → ℂ) (hx : ∀ i, x i ≠ 0) : coordinateMonomial n x ≠ 0 := by
  unfold coordinateMonomial
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero (n i) (hx i))

@[simp] theorem norm_coordinateMonomial_pos {k : ℕ} (n : Fin k → ℤ)
    (x : Fin k → ℂ) (hx : ∀ i, x i ≠ 0) : 0 < ‖coordinateMonomial n x‖ := by
  rw [norm_coordinateMonomial]
  exact Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (norm_pos_iff.mpr (hx i)) _)

lemma rpow_prod_add_shift {k : ℕ} (x : Fin k → ℂ) (hpos : ∀ i, 0 < ‖x i‖)
    (q : Fin k → ℝ) (m : Fin k → ℤ) (ε : ℝ) :
    (∏ i, ‖x i‖ ^ (q i + (m i : ℝ) - ε)) =
      (∏ i, ‖x i‖ ^ (q i - ε)) * (∏ i, ‖x i‖ ^ (m i : ℝ)) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hexp : q i + (m i : ℝ) - ε = (q i - ε) + (m i : ℝ) := by ring
  rw [hexp, Real.rpow_add (hpos i)]

/-- Multiplying by an integral coordinate monomial shifts the finite growth
vector by the same integral vector. -/
theorem finGrowthBoundAtZero_coordinateMonomial_mul_iff {k : ℕ}
    (f : (Fin k → ℂ) → ℂ) (m : Fin k → ℤ) (q : Fin k → ℝ) :
    FinGrowthBoundAtZero (fun x => coordinateMonomial m x * f x)
        (fun i => q i + (m i : ℝ)) ↔
      FinGrowthBoundAtZero f q := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
    refine ⟨C, hC, δ, hδ, ?_⟩
    intro x hpos hxδ
    have hxne : ∀ i, x i ≠ 0 := fun i => norm_pos_iff.mp (hpos i)
    have hb' := hb x hpos hxδ
    change ‖coordinateMonomial m x * f x‖ ≤
      C * ∏ i, ‖x i‖ ^ (q i + (m i : ℝ) - ε) at hb'
    rw [norm_mul, norm_coordinateMonomial, rpow_prod_add_shift x hpos q m ε] at hb'
    have hPpos : 0 < ∏ i, ‖x i‖ ^ (m i : ℝ) := by
      simpa [norm_coordinateMonomial] using norm_coordinateMonomial_pos m x hxne
    have hmul : (∏ i, ‖x i‖ ^ (m i : ℝ)) * ‖f x‖ ≤
        (C * ∏ i, ‖x i‖ ^ (q i - ε)) * (∏ i, ‖x i‖ ^ (m i : ℝ)) := by
      calc
        (∏ i, ‖x i‖ ^ (m i : ℝ)) * ‖f x‖
            ≤ C * ((∏ i, ‖x i‖ ^ (q i - ε)) * (∏ i, ‖x i‖ ^ (m i : ℝ))) := hb'
        _ = (C * ∏ i, ‖x i‖ ^ (q i - ε)) * (∏ i, ‖x i‖ ^ (m i : ℝ)) := by ring
    have hmul' : ‖f x‖ * (∏ i, ‖x i‖ ^ (m i : ℝ)) ≤
        (C * ∏ i, ‖x i‖ ^ (q i - ε)) * (∏ i, ‖x i‖ ^ (m i : ℝ)) := by
      simpa [mul_comm] using hmul
    exact le_of_mul_le_mul_right hmul' hPpos
  · intro h ε hε
    obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
    refine ⟨C, hC, δ, hδ, ?_⟩
    intro x hpos hxδ
    change ‖coordinateMonomial m x * f x‖ ≤
      C * ∏ i, ‖x i‖ ^ (q i + (m i : ℝ) - ε)
    have hxne : ∀ i, x i ≠ 0 := fun i => norm_pos_iff.mp (hpos i)
    have hb' := hb x hpos hxδ
    have hPnonneg : 0 ≤ ∏ i, ‖x i‖ ^ (m i : ℝ) := by
      refine Finset.prod_nonneg ?_
      intro i _
      exact Real.rpow_nonneg (norm_nonneg (x i)) _
    rw [norm_mul, norm_coordinateMonomial, rpow_prod_add_shift x hpos q m ε]
    calc
      (∏ i, ‖x i‖ ^ (m i : ℝ)) * ‖f x‖
          ≤ (∏ i, ‖x i‖ ^ (m i : ℝ)) * (C * ∏ i, ‖x i‖ ^ (q i - ε)) :=
        mul_le_mul_of_nonneg_left hb' hPnonneg
      _ = C * ((∏ i, ‖x i‖ ^ (q i - ε)) * (∏ i, ‖x i‖ ^ (m i : ℝ))) := by ring

/-- Weighted growth periodicity: multiplying by `∏ x_i^{m_i}` shifts the
lattice exponent by `m`. -/
theorem multiWeightedSectionGrowth_monomial_shift {k : ℕ}
    (f : (Fin k → ℂ) → ℂ) (α b : Fin k → ℝ) (m : Fin k → ℤ) :
    MultiWeightedSectionGrowth (fun x => coordinateMonomial m x * f x) α b ↔
      MultiWeightedSectionGrowth f α (fun i => b i + (m i : ℝ)) := by
  unfold MultiWeightedSectionGrowth
  have hq : (fun i : Fin k => α i - (b i + (m i : ℝ))) =
      fun i => (α i - b i) - (m i : ℝ) := by
    funext i
    ring
  rw [hq]
  have h := finGrowthBoundAtZero_coordinateMonomial_mul_iff f m
    (fun i => α i - b i - (m i : ℝ))
  simpa [sub_add_cancel] using h

/-- Lattice factor periodicity: shifting `b` by an integral vector and
multiplying by the corresponding coordinate monomial give the same factor
lattice. -/
theorem multiLatticeFactor_monomial_shift {k : ℕ}
    (f : (Fin k → ℂ) → ℂ) (α b : Fin k → ℝ) (m : Fin k → ℤ) :
    MultiLatticeFactor (fun x => coordinateMonomial m x * f x) α b ↔
      MultiLatticeFactor f α (fun i => b i + (m i : ℝ)) := by
  let L : Fin k → ℤ := fun i => latticeOrder (α i) (b i)
  let Lm : Fin k → ℤ := fun i => L i - m i
  have hL : (fun i => ⌈(α i - (b i + (m i : ℝ)))⌉) = Lm := by
    funext i
    dsimp [Lm, L, latticeOrder]
    rw [show α i - (b i + (m i : ℝ)) = (α i - b i) - (m i : ℝ) by ring]
    exact Int.ceil_sub_intCast (α i - b i) (m i)
  have hsum : m + Lm = L := by
    funext i
    dsimp [Lm, L]
    ring
  unfold MultiLatticeFactor HasFinHolomorphicFactorAtZero
  rw [hL]
  constructor
  · rintro ⟨ρ, hρ, g, hg, heq⟩
    refine ⟨ρ, hρ, g, hg, ?_⟩
    intro x hx hne
    have hfac := heq x hx hne
    have hmon : coordinateMonomial m x ≠ 0 := coordinateMonomial_ne_zero m x hne
    have heq1 : coordinateMonomial m x * f x =
        coordinateMonomial m x * (coordinateMonomial Lm x * g x) := by
      calc
        coordinateMonomial m x * f x = coordinateMonomial L x * g x := hfac
        _ = (coordinateMonomial m x * coordinateMonomial Lm x) * g x := by
          rw [← hsum, coordinateMonomial_add m Lm x hne]
        _ = coordinateMonomial m x * (coordinateMonomial Lm x * g x) := by ring
    exact mul_left_cancel₀ hmon heq1
  · rintro ⟨ρ, hρ, g, hg, heq⟩
    refine ⟨ρ, hρ, g, hg, ?_⟩
    intro x hx hne
    have hfac := heq x hx hne
    calc
      coordinateMonomial m x * f x =
          coordinateMonomial m x * (coordinateMonomial Lm x * g x) := by rw [hfac]
      _ = (coordinateMonomial m x * coordinateMonomial Lm x) * g x := by ring
      _ = coordinateMonomial (m + Lm) x * g x := by
        rw [← coordinateMonomial_add m Lm x hne]
      _ = coordinateMonomial L x * g x := by rw [hsum]

end Mochizuki
