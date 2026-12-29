module

public import Mochizuki.Parabolic.GrowthQuantifiers
public import Mochizuki.Parabolic.GluingFactor
public import Mochizuki.Parabolic.MultiVariableRemovable
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
Global compact-parameter form of the parameterized removable-singularity lemma.

We combine:
* the one-variable parameterized theorem `exists_joint_factor_mixed`, applied
  locally near each parameter value,
* the growth quantifier normal form `GrowthLocallyUniformStrong`, and
* the gluing/compactness layer `exists_uniform_glue_on_compact`.

The result gives, on every compact subset of an arbitrary open parameter region
in `ℂ`, a uniform positive z-disc radius and open parameter neighborhood on
which a single joint holomorphic factor exists.
-/

@[expose] public section

namespace Mochizuki

open Filter Topology Metric Set
open scoped Topology

/-- Local factor existence at a parameter point from uniform local growth. -/
theorem exists_localFactorAt_of_growthLocallyUniformStrong
    {f : ℂ × ℂ → ℂ} {r q : ℝ} {Ω : Set ℂ}
    (hr : 0 < r) (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f ((ball (0 : ℂ) r \ {0}) ×ˢ Ω))
    (hG : GrowthLocallyUniformStrong (fun z w => f (z, w)) Ω q)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) :
    Nonempty (Mochizuki.MultiVariableRemovable.LocalFactorAt f (⌈q⌉ : ℤ) Ω w₀) := by
  let fc : ℂ → ℂ → ℂ := fun z w => f (z, w)
  obtain ⟨U, hUopen, hwU, hUb⟩ := hG w₀ hw₀
  have hmem_nhds : (Ω ∩ U) ∈ 𝓝 w₀ :=
    (hΩ.inter hUopen).mem_nhds ⟨hw₀, hwU⟩
  obtain ⟨s, hs, hs_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  let r' : ℝ := min r 1
  have hr' : 0 < r' := lt_min hr zero_lt_one
  let fshift : ℂ → ℂ → ℂ := fun z η => fc z (w₀ + η)
  have hfshift : DifferentiableOn ℂ (fun p : ℂ × ℂ => fshift p.1 p.2)
      ((ball (0 : ℂ) r' \ {0}) ×ˢ ball (0 : ℂ) s) := by
    intro p hp
    have hpz : p.1 ∈ ball (0 : ℂ) r \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_left r 1) hp.1.1, hp.1.2⟩
    have hpw : w₀ + p.2 ∈ Ω := by
      have hp2 : p.2 ∈ ball (0 : ℂ) s := hp.2
      have hmem_ball : w₀ + p.2 ∈ ball w₀ s := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hp2' : ‖p.2‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using hp2
        simpa [add_sub_cancel_left] using hp2'
      exact (hs_sub hmem_ball).1
    have hopen_old : IsOpen ((ball (0 : ℂ) r \ {0}) ×ˢ Ω) :=
      (Metric.isOpen_ball.sdiff isClosed_singleton).prod hΩ
    have hfAt : DifferentiableAt ℂ f (p.1, w₀ + p.2) :=
      hf.differentiableAt (hopen_old.mem_nhds ⟨hpz, hpw⟩)
    let map : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, w₀ + q.2)
    have hmapAt : DifferentiableAt ℂ map p := by
      have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.1) p := differentiableAt_fst
      have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => w₀ + q.2) p :=
        differentiableAt_const w₀ |>.add differentiableAt_snd
      exact h1.prodMk h2
    have hcomp : DifferentiableAt ℂ (f ∘ map) p := hfAt.comp p hmapAt
    have hfun : f ∘ map = fun q : ℂ × ℂ => fshift q.1 q.2 := by
      funext q
      rfl
    rw [hfun] at hcomp
    exact hcomp.differentiableWithinAt
  have hA : UniformPuncturedGrowth fshift q := by
    intro ε hε
    obtain ⟨C, hC, δ, hδ, hb⟩ := hUb ε hε
    refine ⟨C, hC, min δ s, lt_min hδ hs, ?_⟩
    intro z η hzpos hzδ hηδ
    have hzsmall : ‖z‖ < δ := lt_of_lt_of_le hzδ (min_le_left _ _)
    have hηsmall : ‖η‖ < s := lt_of_lt_of_le hηδ (min_le_right _ _)
    have hw_mem : w₀ + η ∈ Ω ∩ U := by
      apply hs_sub
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [add_sub_cancel_left] using hηsmall
    have hb' := hb z (w₀ + η) hw_mem hzpos hzsmall
    simpa [fshift, fc] using hb'
  obtain ⟨ρ₀, hρ₀, g₀, hg₀, hEq₀⟩ :=
    exists_joint_factor_mixed (q := q) hr' hs hfshift hA
  let ρloc : ℝ := min ρ₀ s
  have hρloc : 0 < ρloc := lt_min hρ₀ hs
  let Uloc : Set ℂ := ball w₀ ρloc
  let gloc : ℂ × ℂ → ℂ := fun p => g₀ (p.1, p.2 - w₀)
  have hgloc : DifferentiableOn ℂ gloc
      (Mochizuki.MultiVariableRemovable.zDiscProd ρloc Uloc) := by
    intro p hp
    have hpz : p.1 ∈ ball (0 : ℂ) ρloc := hp.1
    have hpw : p.2 - w₀ ∈ ball (0 : ℂ) ρloc := by
      have hp2 : p.2 ∈ ball w₀ ρloc := hp.2
      rw [Metric.mem_ball, dist_eq_norm] at hp2 ⊢
      simpa using hp2
    have hpz₀ : p.1 ∈ ball (0 : ℂ) ρ₀ :=
      Metric.ball_subset_ball (min_le_left ρ₀ s) hpz
    have hpw₀ : p.2 - w₀ ∈ ball (0 : ℂ) ρ₀ :=
      Metric.ball_subset_ball (min_le_left ρ₀ s) hpw
    have hopen₀ : IsOpen (ball (0 : ℂ) ρ₀ ×ˢ ball (0 : ℂ) ρ₀) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hgAt : DifferentiableAt ℂ g₀ (p.1, p.2 - w₀) :=
      hg₀.differentiableAt (hopen₀.mem_nhds ⟨hpz₀, hpw₀⟩)
    let map : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, q.2 - w₀)
    have hmapAt : DifferentiableAt ℂ map p := by
      have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.1) p := differentiableAt_fst
      have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.2 - w₀) p :=
        differentiableAt_snd.sub_const w₀
      exact h1.prodMk h2
    have hcomp : DifferentiableAt ℂ (g₀ ∘ map) p := hgAt.comp p hmapAt
    have hfun : g₀ ∘ map = gloc := by
      funext q
      rfl
    rw [hfun] at hcomp
    exact hcomp.differentiableWithinAt
  have hloc : Mochizuki.MultiVariableRemovable.LocalFactor f (⌈q⌉ : ℤ) ρloc Uloc :=
    { g := gloc
      pos_radius := hρloc
      isOpen_param := Metric.isOpen_ball
      holo := hgloc
      eq_on_punctured := by
        intro z w hz hz0 hw
        have hwρ : dist w w₀ < ρloc := Metric.mem_ball.mp hw
        have hwρ_loc : w - w₀ ∈ ball (0 : ℂ) ρloc := by
          rw [Metric.mem_ball, dist_zero_right]
          simpa [dist_eq_norm] using hwρ
        have hwρ₀ : w - w₀ ∈ ball (0 : ℂ) ρ₀ :=
          Metric.ball_subset_ball (min_le_left ρ₀ s) hwρ_loc
        have hzρ : z ∈ ball (0 : ℂ) ρloc \ {0} := ⟨hz, hz0⟩
        have hzρ₀ : z ∈ ball (0 : ℂ) ρ₀ \ {0} :=
          ⟨Metric.ball_subset_ball (min_le_left ρ₀ s) hz, hz0⟩
        have h := hEq₀ z hzρ₀ (w - w₀) hwρ₀
        have hw_eq : w₀ + (w - w₀) = w := by ring
        change f (z, w₀ + (w - w₀)) = z ^ (⌈q⌉ : ℤ) * g₀ (z, w - w₀) at h
        rw [hw_eq] at h
        simpa [gloc] using h }
  have hsub : Uloc ⊆ Ω := by
    intro w hw
    apply (hs_sub ?_).1
    rw [Metric.mem_ball]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right ρ₀ s)
  exact ⟨⟨ρloc, Uloc, hloc, Metric.mem_ball_self hρloc, hsub⟩⟩

/-- **Global compact-parameter removable theorem.**  For a function holomorphic
on the punctured z-disc times an open parameter region `Ω ⊆ ℂ` with
locally-uniform strong all-epsilon growth, every compact `K ⊆ Ω` admits a
positive radius `ρ`, an open `V ⊇ K`, and a joint holomorphic factor on
`ball 0 ρ × V`. -/
theorem exists_uniform_factor_on_compact
    {f : ℂ × ℂ → ℂ} {r q : ℝ} {Ω K : Set ℂ}
    (hr : 0 < r) (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hf : DifferentiableOn ℂ f ((ball (0 : ℂ) r \ {0}) ×ˢ Ω))
    (hG : GrowthLocallyUniformStrong (fun z w => f (z, w)) Ω q) :
    ∃ ρ > 0, ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧
      ∃ g : ℂ × ℂ → ℂ,
        DifferentiableOn ℂ g (Mochizuki.MultiVariableRemovable.zDiscProd ρ V) ∧
        ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → ∀ w ∈ V,
          f (z, w) = z ^ (⌈q⌉ : ℤ) * g (z, w) := by
  have hlocal : ∀ w ∈ Ω,
      Nonempty (Mochizuki.MultiVariableRemovable.LocalFactorAt f (⌈q⌉ : ℤ) Ω w) :=
    fun w hw => exists_localFactorAt_of_growthLocallyUniformStrong hr hΩ hf hG hw
  exact Mochizuki.MultiVariableRemovable.exists_uniform_glue_on_compact
    (f := f) (N := (⌈q⌉ : ℤ)) hK hKΩ hlocal

end Mochizuki
