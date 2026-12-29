module

public import Mochizuki.Parabolic.MultiVariableRemovable
public import Mochizuki.Parabolic.GrowthLattice
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
Parameterized rank-one lattice intersection with the original holomorphic
extension in the first coordinate.

The parameter `w` ranges over a disc.  Growth in `z` uniform in `w` produces a
joint holomorphic factor `z ^ latticeOrder α b`; intersecting with the original
holomorphic extension replaces that exponent by `max 0 (latticeOrder α b)`.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology Metric Set
open scoped Topology

/-- The original holomorphic extension in the first coordinate, with a full
parameter disc in the second coordinate. -/
def HasHolomorphicExtensionInFirstCoordinate (f : ℂ → ℂ → ℂ) (r s : ℝ) : Prop :=
  ∃ h : ℂ → ℂ → ℂ,
    DifferentiableOn ℂ (fun p : ℂ × ℂ => h p.1 p.2) ((ball 0 r) ×ˢ (ball 0 s)) ∧
      ∀ z ∈ ball 0 r \ {0}, ∀ w ∈ ball 0 s, f z w = h z w

/-- Holomorphic functions on a bidisc satisfy the parameterized all-epsilon
growth bound at any nonpositive exponent. -/
lemma uniformPuncturedGrowth_of_holomorphicOnBall_of_nonpos
    {g : ℂ → ℂ → ℂ} {ρ q : ℝ} (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ (fun p : ℂ × ℂ => g p.1 p.2)
      ((ball 0 ρ) ×ˢ (ball 0 ρ))) (hq : q ≤ 0) :
    UniformPuncturedGrowth g q := by
  have h0mem : ((0 : ℂ), (0 : ℂ)) ∈ (ball 0 ρ ×ˢ ball 0 ρ) :=
    ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩
  have hopen : IsOpen (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hcont : ContinuousAt (fun p : ℂ × ℂ => g p.1 p.2) ((0 : ℂ), (0 : ℂ)) :=
    (hg.differentiableAt (hopen.mem_nhds h0mem)).continuousAt
  obtain ⟨δg, hδg, hclose⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  intro ε hε
  refine ⟨‖g 0 0‖ + 1, by linarith [norm_nonneg (g 0 0)],
    min (min ρ 1) δg, lt_min (lt_min hρ zero_lt_one) hδg, ?_⟩
  intro z w hzpos hzδ hwδ
  have hzδ' : ‖z‖ < min (min ρ 1) δg := hzδ
  have hwδ' : ‖w‖ < min (min ρ 1) δg := hwδ
  have hzρ : ‖z‖ < ρ := by
    have h1 : ‖z‖ < min ρ 1 := lt_of_lt_of_le hzδ' (min_le_left _ _)
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  have hz1 : ‖z‖ < 1 := by
    have h1 : ‖z‖ < min ρ 1 := lt_of_lt_of_le hzδ' (min_le_left _ _)
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  have hzdg : ‖z‖ < δg := lt_of_lt_of_le hzδ' (min_le_right _ _)
  have hwdg : ‖w‖ < δg := lt_of_lt_of_le hwδ' (min_le_right _ _)
  have hdist : dist ((z, w) : ℂ × ℂ) ((0 : ℂ), (0 : ℂ)) < δg := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa [dist_zero_right] using hzdg)
      (by simpa [dist_zero_right] using hwdg)
  have hgnear := hclose hdist
  have hM : ‖g z w‖ ≤ ‖g 0 0‖ + 1 := by
    have hdiff : ‖g z w - g 0 0‖ < 1 := by simpa [dist_eq_norm] using hgnear
    have htri : ‖g z w‖ ≤ ‖g z w - g 0 0‖ + ‖g 0 0‖ := by
      calc
        ‖g z w‖ = ‖(g z w - g 0 0) + g 0 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖g z w - g 0 0‖ + ‖g 0 0‖ := norm_add_le _ _
    linarith [norm_nonneg (g 0 0)]
  have hpow : (1 : ℝ) ≤ ‖z‖ ^ (q - ε) := by
    have hneg : q - ε < 0 := by linarith
    have h := Real.rpow_le_rpow_of_exponent_ge hzpos (le_of_lt hz1)
      (show q - ε ≤ 0 by linarith)
    simpa using h
  calc
    ‖g z w‖ ≤ ‖g 0 0‖ + 1 := hM
    _ ≤ (‖g 0 0‖ + 1) * ‖z‖ ^ (q - ε) := by
      have hc : 0 ≤ ‖g 0 0‖ + 1 := by linarith [norm_nonneg (g 0 0)]
      simpa using mul_le_mul_of_nonneg_left hpow hc

/-- Parameterized intersection theorem: for a section extending holomorphically
across `z=0`, uniform growth in `z` at exponent `α-b` is equivalent to a joint
holomorphic factor with exponent `max 0 (latticeOrder α b)`. -/
theorem uniformPuncturedGrowth_inter_holomorphic_iff
    {f : ℂ → ℂ → ℂ} {r s α b : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hE : HasHolomorphicExtensionInFirstCoordinate f r s) :
    UniformPuncturedGrowth f (α - b) ↔
      ∃ ρ > 0, ∃ g : ℂ × ℂ → ℂ,
        DifferentiableOn ℂ g ((ball 0 ρ) ×ˢ (ball 0 ρ)) ∧
          ∀ z ∈ ball 0 ρ \ {0}, ∀ w ∈ ball 0 ρ,
            f z w = z ^ (max (0 : ℤ) (latticeOrder α b)) * g (z, w) := by
  constructor
  · intro hgrowth
    obtain ⟨h, hh, hEq⟩ := hE
    have hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2)
        ((ball 0 r \ {0}) ×ˢ ball 0 s) := by
      intro p hp
      have hopen : IsOpen ((ball (0 : ℂ) r) ×ˢ ball (0 : ℂ) s) :=
        Metric.isOpen_ball.prod Metric.isOpen_ball
      have hmem : p ∈ (ball (0 : ℂ) r) ×ˢ ball (0 : ℂ) s := ⟨hp.1.1, hp.2⟩
      have hhAt : DifferentiableAt ℂ (fun q : ℂ × ℂ => h q.1 q.2) p :=
        hh.differentiableAt (hopen.mem_nhds hmem)
      have hopen_comp : IsOpen {q : ℂ × ℂ | q.1 ≠ 0} :=
        isOpen_compl_singleton.preimage continuous_fst
      have hcompl : {q : ℂ × ℂ | q.1 ≠ 0} ∈ 𝓝 p :=
        hopen_comp.mem_nhds (by simpa using hp.1.2)
      have hball1_open : IsOpen {q : ℂ × ℂ | q.1 ∈ ball (0 : ℂ) r} :=
        Metric.isOpen_ball.preimage continuous_fst
      have hball2_open : IsOpen {q : ℂ × ℂ | q.2 ∈ ball (0 : ℂ) s} :=
        Metric.isOpen_ball.preimage continuous_snd
      have hball1 : {q : ℂ × ℂ | q.1 ∈ ball (0 : ℂ) r} ∈ 𝓝 p :=
        hball1_open.mem_nhds hp.1.1
      have hball2 : {q : ℂ × ℂ | q.2 ∈ ball (0 : ℂ) s} ∈ 𝓝 p :=
        hball2_open.mem_nhds hp.2
      have hev : (fun q : ℂ × ℂ => f q.1 q.2) =ᶠ[𝓝 p]
          (fun q : ℂ × ℂ => h q.1 q.2) := by
        filter_upwards [hball1, hball2, hcompl] with q hqz hqw hq0
        exact hEq q.1 ⟨hqz, hq0⟩ q.2 hqw
      exact (hhAt.congr_of_eventuallyEq hev).differentiableWithinAt
    by_cases hm : 0 ≤ latticeOrder α b
    · have hmax : max (0 : ℤ) (latticeOrder α b) = latticeOrder α b :=
        max_eq_right hm
      obtain ⟨ρ, hρ, g, hg, hEq'⟩ :=
        exists_joint_factor_mixed (q := α - b) hr hs hf hgrowth
      refine ⟨ρ, hρ, g, hg, ?_⟩
      intro z hz w hw
      have hz0 : z ≠ 0 := hz.2
      have h := hEq' z hz w hw
      rw [hmax]
      simpa [latticeOrder] using h
    · have hm' : latticeOrder α b < 0 := lt_of_not_ge hm
      have hmax : max (0 : ℤ) (latticeOrder α b) = 0 := max_eq_left hm'.le
      let ρ : ℝ := min r s
      have hρ : 0 < ρ := lt_min hr hs
      refine ⟨ρ, hρ, fun p => h p.1 p.2, ?_, ?_⟩
      · apply hh.mono
        intro p hp
        exact ⟨Metric.ball_subset_ball (min_le_left r s) hp.1,
          Metric.ball_subset_ball (min_le_right r s) hp.2⟩
      · intro z hz w hw
        have hzr : z ∈ ball (0 : ℂ) r := Metric.ball_subset_ball (min_le_left r s) hz.1
        have hwS : w ∈ ball (0 : ℂ) s := Metric.ball_subset_ball (min_le_right r s) hw
        rw [hmax, zpow_zero, one_mul]
        exact hEq z ⟨hzr, hz.2⟩ w hwS
  · rintro ⟨ρ, hρ, g, hg, hEq⟩
    let gc : ℂ → ℂ → ℂ := fun a b => g (a, b)
    have hgc : DifferentiableOn ℂ (fun p : ℂ × ℂ => gc p.1 p.2)
        ((ball 0 ρ) ×ˢ (ball 0 ρ)) := by
      simpa [gc] using hg
    by_cases hm : 0 ≤ latticeOrder α b
    · have hmax : max (0 : ℤ) (latticeOrder α b) = latticeOrder α b :=
        max_eq_right hm
      have hdiff0 : DifferentiableAt ℂ (fun p : ℂ × ℂ => gc p.1 p.2)
          ((0 : ℂ), (0 : ℂ)) :=
        hgc.differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          ⟨Metric.mem_ball_self (x := (0 : ℂ)) hρ,
            Metric.mem_ball_self (x := (0 : ℂ)) hρ⟩)
      have hcont : ContinuousAt (fun p : ℂ × ℂ => gc p.1 p.2) ((0 : ℂ), (0 : ℂ)) :=
        hdiff0.continuousAt
      obtain ⟨δg, hδg, hclose⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
      intro ε hε
      refine ⟨max (‖gc 0 0‖ + 1) 0, le_max_right _ _, min (min ρ 1) δg,
        lt_min (lt_min hρ zero_lt_one) hδg, ?_⟩
      intro z w hzpos hzδ hwδ
      have hzδ' : ‖z‖ < min (min ρ 1) δg := hzδ
      have hwδ' : ‖w‖ < min (min ρ 1) δg := hwδ
      have hzρ : ‖z‖ < ρ := by
        have h1 : ‖z‖ < min ρ 1 := lt_of_lt_of_le hzδ' (min_le_left _ _)
        exact lt_of_lt_of_le h1 (min_le_left _ _)
      have hz1 : ‖z‖ < 1 := by
        have h1 : ‖z‖ < min ρ 1 := lt_of_lt_of_le hzδ' (min_le_left _ _)
        exact lt_of_lt_of_le h1 (min_le_right _ _)
      have hwρ : ‖w‖ < ρ := by
        have h1 : ‖w‖ < min ρ 1 := lt_of_lt_of_le hwδ' (min_le_left _ _)
        exact lt_of_lt_of_le h1 (min_le_left _ _)
      have hzdg : ‖z‖ < δg := lt_of_lt_of_le hzδ' (min_le_right _ _)
      have hwdg : ‖w‖ < δg := lt_of_lt_of_le hwδ' (min_le_right _ _)
      have hzmem : z ∈ ball (0 : ℂ) ρ \ {0} :=
        ⟨by simpa [Metric.mem_ball, dist_zero_right] using hzρ,
          norm_pos_iff.mp hzpos⟩
      have hwmem : w ∈ ball (0 : ℂ) ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hwρ
      have hEqzw := hEq z hzmem w hwmem
      rw [hmax] at hEqzw
      have hEqzw' : f z w = z ^ (⌈(α - b)⌉ : ℤ) * gc z w := by
        simpa [latticeOrder, gc] using hEqzw
      have hdist : dist ((z, w) : ℂ × ℂ) ((0 : ℂ), (0 : ℂ)) < δg := by
        rw [Prod.dist_eq]
        exact max_lt (by simpa [dist_zero_right] using hzdg)
          (by simpa [dist_zero_right] using hwdg)
      have hgnear := hclose hdist
      have hM : ‖gc z w‖ ≤ ‖gc 0 0‖ + 1 := by
        have hdiff : ‖gc z w - gc 0 0‖ < 1 := by
          simpa [dist_eq_norm, gc] using hgnear
        have htri : ‖gc z w‖ ≤ ‖gc z w - gc 0 0‖ + ‖gc 0 0‖ := by
          calc
            ‖gc z w‖ = ‖(gc z w - gc 0 0) + gc 0 0‖ := by rw [sub_add_cancel]
            _ ≤ ‖gc z w - gc 0 0‖ + ‖gc 0 0‖ := norm_add_le _ _
        linarith [norm_nonneg (gc 0 0)]
      have hMle : ‖gc z w‖ ≤ max (‖gc 0 0‖ + 1) 0 :=
        hM.trans (le_max_left _ _)
      have hpow : ‖z‖ ^ ((⌈(α - b)⌉ : ℤ) : ℝ) ≤ ‖z‖ ^ (α - b - ε) := by
        apply Real.rpow_le_rpow_of_exponent_ge hzpos (le_of_lt hz1)
        have hceil := Int.le_ceil (α - b)
        linarith
      have hnonneg : 0 ≤ ‖z‖ ^ (α - b - ε) := Real.rpow_nonneg (norm_nonneg z) _
      calc
        ‖f z w‖ = ‖z ^ (⌈(α - b)⌉ : ℤ) * gc z w‖ := by rw [hEqzw']
        _ = ‖z ^ (⌈(α - b)⌉ : ℤ)‖ * ‖gc z w‖ := norm_mul _ _
        _ = ‖z‖ ^ ((⌈(α - b)⌉ : ℤ) : ℝ) * ‖gc z w‖ := by
          rw [Complex.norm_zpow, ← Real.rpow_intCast]
        _ ≤ ‖z‖ ^ (α - b - ε) * max (‖gc 0 0‖ + 1) 0 :=
          mul_le_mul hpow hMle (norm_nonneg _) hnonneg
        _ = max (‖gc 0 0‖ + 1) 0 * ‖z‖ ^ (α - b - ε) := by ring
    · have hm' : latticeOrder α b < 0 := lt_of_not_ge hm
      have hqneg : α - b < 0 := by
        have hle : α - b ≤ (⌈α - b⌉ : ℝ) := Int.le_ceil (α - b)
        have hceil_neg : ⌈α - b⌉ < (0 : ℤ) := by simpa [latticeOrder] using hm'
        have hceil_le : (⌈α - b⌉ : ℝ) ≤ -1 := by
          have : ⌈α - b⌉ ≤ (-1 : ℤ) := by omega
          exact_mod_cast this
        linarith
      have hmax : max (0 : ℤ) (latticeOrder α b) = 0 := max_eq_left hm'.le
      have hgG := uniformPuncturedGrowth_of_holomorphicOnBall_of_nonpos
        (q := α - b) hρ hgc (le_of_lt hqneg)
      intro ε hε
      obtain ⟨C, hC, δ, hδ, hb⟩ := hgG ε hε
      refine ⟨C, hC, min ρ δ, lt_min hρ hδ, ?_⟩
      intro z w hzpos hzδ hwδ
      have hzρ : ‖z‖ < ρ := lt_of_lt_of_le hzδ (min_le_left _ _)
      have hz' : ‖z‖ < δ := lt_of_lt_of_le hzδ (min_le_right _ _)
      have hwρ : ‖w‖ < ρ := by
        have h1 : ‖w‖ < min ρ δ := hwδ
        exact lt_of_lt_of_le h1 (min_le_left _ _)
      have hw' : ‖w‖ < δ := by
        have h1 : ‖w‖ < min ρ δ := hwδ
        exact lt_of_lt_of_le h1 (min_le_right _ _)
      have hzmem : z ∈ ball (0 : ℂ) ρ \ {0} :=
        ⟨by simpa [Metric.mem_ball, dist_zero_right] using hzρ,
          norm_pos_iff.mp hzpos⟩
      have hwmem : w ∈ ball (0 : ℂ) ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hwρ
      have hEqzw := hEq z hzmem w hwmem
      rw [hmax] at hEqzw
      have hfg : f z w = gc z w := by
        simpa [gc] using hEqzw
      rw [hfg]
      exact hb z w hzpos hz' hw'

end Mochizuki
