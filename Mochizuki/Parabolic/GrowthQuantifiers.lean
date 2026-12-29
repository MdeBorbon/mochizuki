module

public import Mochizuki.Parabolic.Removable
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Quantifier normal forms for the parameterized punctured-disc growth condition

For a function `f : ℂ → W → ℂ` (complex variable `z` and parameter `w`) on a
parameter domain `Ω : Set W`, this module fixes precise Lean definitions of the
all-`ε` growth condition in several quantifier forms:

* `GrowthFiberAt f w q`: one fixed parameter value, existential `C, δ` per `ε`.
* `GrowthFiberwise f Ω q`: pointwise in `w ∈ Ω`.
* `GrowthGlobalUniform f Ω q`: one `C, δ` uniform over all `w ∈ Ω`.
* `GrowthCompactUniform f Ω q`: uniform over every compact `K ⊆ Ω`.
* `GrowthLocallyUniform f Ω q`: for each `w₀ ∈ Ω` and each `ε`, a neighbourhood
  of `w₀` on which the bound is uniform.
* `GrowthLocallyUniformStrong f Ω q`: for each `w₀ ∈ Ω`, one neighbourhood works
  for every `ε`.

We prove the equivalences and implications between these forms, their
compatibility with exponent monotonicity, parameter-domain restriction and
division by `z ^ n`, and the elementary real-exponent norm estimates which
justify those moves. We also connect the local forms to the scalar
`Mochizuki.GrowthBoundAtZero` used in `Mochizuki.Parabolic.Removable`.
-/

@[expose] public section

open Filter Topology Metric Set
open scoped Topology

namespace Mochizuki

noncomputable section

/-! ## Definitions -/

/-- Fiberwise growth at one fixed parameter `w`: for every `ε > 0` there are
`C ≥ 0` and `δ > 0` such that `‖f z w‖ ≤ C * ‖z‖ ^ (q - ε)` for
`0 < ‖z‖ < δ`. -/
def GrowthFiberAt {W : Type*} (f : ℂ → W → ℂ) (w : W) (q : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < δ → ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε)

/-- Pointwise-in-parameter growth on `Ω`. -/
def GrowthFiberwise {W : Type*} (f : ℂ → W → ℂ) (Ω : Set W) (q : ℝ) : Prop :=
  ∀ w ∈ Ω, GrowthFiberAt f w q

/-- One growth estimate uniform over the whole parameter domain `Ω`. -/
def GrowthGlobalUniform {W : Type*} (f : ℂ → W → ℂ) (Ω : Set W) (q : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ z : ℂ, ∀ w ∈ Ω, 0 < ‖z‖ → ‖z‖ < δ → ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε)

/-- Growth estimate uniform on every compact subset of `Ω`. -/
def GrowthCompactUniform {W : Type*} [TopologicalSpace W]
    (f : ℂ → W → ℂ) (Ω : Set W) (q : ℝ) : Prop :=
  ∀ K : Set W, K ⊆ Ω → IsCompact K → ∀ ε > 0,
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℂ, ∀ w ∈ K, 0 < ‖z‖ → ‖z‖ < δ →
        ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε)

/-- Growth estimate locally uniform near every parameter point: for each
`w₀ ∈ Ω` and each `ε > 0` there is an open neighbourhood `U` of `w₀` on which
the constants `C, δ` are uniform over `w ∈ Ω ∩ U`. -/
def GrowthLocallyUniform {W : Type*} [TopologicalSpace W]
    (f : ℂ → W → ℂ) (Ω : Set W) (q : ℝ) : Prop :=
  ∀ w₀ ∈ Ω, ∀ ε > 0,
    ∃ U : Set W, IsOpen U ∧ w₀ ∈ U ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ z : ℂ, ∀ w ∈ Ω ∩ U, 0 < ‖z‖ → ‖z‖ < δ →
          ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε)

/-- Strong local uniformity: for each `w₀ ∈ Ω` there is one open neighbourhood
`U` of `w₀` which works for every `ε > 0` (with `C, δ` depending on `ε`). -/
def GrowthLocallyUniformStrong {W : Type*} [TopologicalSpace W]
    (f : ℂ → W → ℂ) (Ω : Set W) (q : ℝ) : Prop :=
  ∀ w₀ ∈ Ω,
    ∃ U : Set W, IsOpen U ∧ w₀ ∈ U ∧
      ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ z : ℂ, ∀ w ∈ Ω ∩ U, 0 < ‖z‖ → ‖z‖ < δ →
          ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε)

/-! ## Basic implications between the quantifier forms -/

theorem GrowthGlobalUniform.to_compactUniform {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ}
    (h : GrowthGlobalUniform f Ω q) : GrowthCompactUniform f Ω q := by
  intro K hKΩ hKc ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
  exact ⟨C, hC, δ, hδ, fun z w hw hzpos hzlt => hb z w (hKΩ hw) hzpos hzlt⟩

theorem GrowthGlobalUniform.to_fiberwise {W : Type*} {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ}
    (h : GrowthGlobalUniform f Ω q) : GrowthFiberwise f Ω q := by
  intro w hw ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
  exact ⟨C, hC, δ, hδ, fun z hzpos hzlt => hb z w hw hzpos hzlt⟩

theorem GrowthCompactUniform.to_fiberwise {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ}
    (h : GrowthCompactUniform f Ω q) : GrowthFiberwise f Ω q := by
  intro w hw ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ :=
    h {w} (by simpa using hw) isCompact_singleton ε hε
  exact ⟨C, hC, δ, hδ, fun z hzpos hzlt => hb z w (by simp) hzpos hzlt⟩

theorem GrowthLocallyUniformStrong.to_locallyUniform {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ}
    (h : GrowthLocallyUniformStrong f Ω q) : GrowthLocallyUniform f Ω q := by
  intro w₀ hw₀ ε hε
  obtain ⟨U, hUo, hwU, hUbound⟩ := h w₀ hw₀
  obtain ⟨C, hC, δ, hδ, hb⟩ := hUbound ε hε
  exact ⟨U, hUo, hwU, C, hC, δ, hδ, hb⟩

theorem GrowthLocallyUniform.to_fiberwise {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ}
    (h : GrowthLocallyUniform f Ω q) : GrowthFiberwise f Ω q := by
  intro w₀ hw₀ ε hε
  obtain ⟨U, _hUo, hwU, C, hC, δ, hδ, hb⟩ := h w₀ hw₀ ε hε
  refine ⟨C, hC, δ, hδ, fun z hzpos hzlt => ?_⟩
  exact hb z w₀ ⟨hw₀, hwU⟩ hzpos hzlt

/-! ## Compact-uniform versus neighbourhood-local forms -/

/-- Neighbourhood-local uniformity for each `ε` implies compact-uniform
uniformity, with no local compactness assumption on the parameter space. -/
theorem growthCompactUniform_of_locallyUniform {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ}
    (h : GrowthLocallyUniform f Ω q) : GrowthCompactUniform f Ω q := by
  intro K hKΩ hKc ε hε
  by_cases hKne : K.Nonempty
  · have hloc : ∀ w : K,
        ∃ U : Set W, IsOpen U ∧ (w : W) ∈ U ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
            ∀ z : ℂ, ∀ x ∈ Ω ∩ U, 0 < ‖z‖ → ‖z‖ < δ →
              ‖f z x‖ ≤ C * ‖z‖ ^ (q - ε) := by
      intro w
      exact h w.val (hKΩ w.property) ε hε
    choose U hUo hwU C hC0 δ hδ hbd using hloc
    have hcover : K ⊆ ⋃ w : K, U w := by
      intro x hx
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hwU ⟨x, hx⟩⟩
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hUo hcover
    have htne : t.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      obtain ⟨x, hxK⟩ := hKne
      have hxmem := ht hxK
      simp at hxmem
    refine ⟨t.sup' htne C, ?_, t.inf' htne δ, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := htne
      exact le_trans (hC0 i) (Finset.le_sup' C hi)
    · exact (Finset.lt_inf'_iff htne).2 (fun i _ => hδ i)
    · intro z w hwK hzpos hzlt
      have hwcover : w ∈ ⋃ i ∈ t, U i := ht hwK
      obtain ⟨i, hit, hwi⟩ := Set.mem_iUnion₂.mp hwcover
      have hCw : C i ≤ t.sup' htne C := Finset.le_sup' C hit
      have hδw : t.inf' htne δ ≤ δ i := Finset.inf'_le δ hit
      have hzlti : ‖z‖ < δ i := lt_of_lt_of_le hzlt hδw
      have hb := hbd i z w ⟨hKΩ hwK, hwi⟩ hzpos hzlti
      have hrpow : 0 ≤ ‖z‖ ^ (q - ε) := Real.rpow_nonneg (norm_nonneg z) _
      calc
        ‖f z w‖ ≤ C i * ‖z‖ ^ (q - ε) := hb
        _ ≤ t.sup' htne C * ‖z‖ ^ (q - ε) :=
          mul_le_mul_of_nonneg_right hCw hrpow
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst hKempty
    refine ⟨0, le_refl 0, 1, zero_lt_one, ?_⟩
    intro z w hw
    simp at hw

/-- On a locally compact parameter space and an open parameter domain,
compact-uniform growth gives strong neighbourhood-local uniformity. -/
theorem growthLocallyUniformStrong_of_compactUniform {W : Type*} [TopologicalSpace W]
    [LocallyCompactSpace W] {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ}
    (hΩ : IsOpen Ω) (h : GrowthCompactUniform f Ω q) :
    GrowthLocallyUniformStrong f Ω q := by
  intro w₀ hw₀
  obtain ⟨K, hKcompact, hw₀int, hKΩ⟩ := exists_compact_subset hΩ hw₀
  refine ⟨interior K, isOpen_interior, hw₀int, ?_⟩
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := h K hKΩ hKcompact ε hε
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro z w hw hzpos hzlt
  exact hb z w (interior_subset hw.2) hzpos hzlt

theorem growthCompactUniform_iff_locallyUniformStrong {W : Type*} [TopologicalSpace W]
    [LocallyCompactSpace W] {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ}
    (hΩ : IsOpen Ω) :
    GrowthCompactUniform f Ω q ↔ GrowthLocallyUniformStrong f Ω q := by
  constructor
  · exact growthLocallyUniformStrong_of_compactUniform hΩ
  · exact fun h => growthCompactUniform_of_locallyUniform h.to_locallyUniform

theorem growthCompactUniform_iff_locallyUniform {W : Type*} [TopologicalSpace W]
    [LocallyCompactSpace W] {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ}
    (hΩ : IsOpen Ω) :
    GrowthCompactUniform f Ω q ↔ GrowthLocallyUniform f Ω q := by
  constructor
  · exact fun h => (growthLocallyUniformStrong_of_compactUniform hΩ h).to_locallyUniform
  · exact growthCompactUniform_of_locallyUniform

/-- If the parameter domain is compact, global uniformity and compact
uniformity coincide. -/
theorem growthGlobalUniform_iff_compactUniform_of_isCompact {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ} (hΩc : IsCompact Ω) :
    GrowthGlobalUniform f Ω q ↔ GrowthCompactUniform f Ω q := by
  constructor
  · exact GrowthGlobalUniform.to_compactUniform
  · intro h ε hε
    obtain ⟨C, hC, δ, hδ, hb⟩ := h Ω (subset_refl Ω) hΩc ε hε
    exact ⟨C, hC, δ, hδ, fun z w hw hzpos hzlt => hb z w hw hzpos hzlt⟩

/-! ## Connection with `Mochizuki.GrowthBoundAtZero` -/

/-- The fiberwise `δ`-form is equivalent to the filter form
`Mochizuki.GrowthBoundAtZero` from `Mochizuki.Parabolic.Removable`. -/
theorem growthFiberAt_iff_growthBoundAtZero {W : Type*} (f : ℂ → W → ℂ) (w : W) (q : ℝ) :
    GrowthFiberAt f w q ↔ GrowthBoundAtZero (fun z : ℂ => f z w) q := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
    refine ⟨C, hC, ?_⟩
    have hball : ball (0 : ℂ) δ ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)
    filter_upwards [hball, self_mem_nhdsWithin] with z hzball hzne
    have hzne' : z ≠ 0 := by simpa using hzne
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne'
    have hzlt : ‖z‖ < δ := by
      rw [Metric.mem_ball, dist_zero_right] at hzball
      exact hzball
    exact hb z hzpos hzlt
  · intro h ε hε
    obtain ⟨C, hC, hEv⟩ := h ε hε
    rw [eventually_nhdsWithin_iff] at hEv
    rw [Metric.eventually_nhds_iff] at hEv
    obtain ⟨δ, hδ, hδb⟩ := hEv
    refine ⟨C, hC, δ, hδ, ?_⟩
    intro z hzpos hzlt
    have hzne : z ≠ 0 := by rwa [← norm_pos_iff]
    have hdist : dist z 0 < δ := by
      rw [dist_zero_right]
      exact hzlt
    exact hδb hdist (by simpa using hzne)

theorem growthFiberwise_iff_forall_growthBoundAtZero {W : Type*}
    (f : ℂ → W → ℂ) (Ω : Set W) (q : ℝ) :
    GrowthFiberwise f Ω q ↔ ∀ w ∈ Ω, GrowthBoundAtZero (fun z : ℂ => f z w) q := by
  constructor
  · intro h w hw
    exact (growthFiberAt_iff_growthBoundAtZero f w q).mp (h w hw)
  · intro h w hw
    exact (growthFiberAt_iff_growthBoundAtZero f w q).mpr (h w hw)

/-! ## Exponent monotonicity -/

/-- Helper: on `0 < r ≤ 1`, a larger exponent gives a smaller real power. -/
lemma rpow_le_rpow_of_exponent_ge_of_le_one {r a b : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hab : a ≤ b) : r ^ b ≤ r ^ a :=
  Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hab

theorem GrowthFiberAt.mono_exp {W : Type*} {f : ℂ → W → ℂ} {w : W} {q q' : ℝ}
    (hq : q' ≤ q) (h : GrowthFiberAt f w q) : GrowthFiberAt f w q' := by
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
  refine ⟨C, hC, min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro z hzpos hzlt
  have hzδ : ‖z‖ < δ := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzlt (min_le_right _ _))
  have hpow : ‖z‖ ^ (q - ε) ≤ ‖z‖ ^ (q' - ε) :=
    rpow_le_rpow_of_exponent_ge_of_le_one hzpos hz1 (by linarith)
  calc
    ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε) := hb z hzpos hzδ
    _ ≤ C * ‖z‖ ^ (q' - ε) := mul_le_mul_of_nonneg_left hpow hC

theorem GrowthFiberwise.mono_exp {W : Type*} {f : ℂ → W → ℂ} {Ω : Set W} {q q' : ℝ}
    (hq : q' ≤ q) (h : GrowthFiberwise f Ω q) : GrowthFiberwise f Ω q' :=
  fun w hw => (h w hw).mono_exp hq

theorem GrowthGlobalUniform.mono_exp {W : Type*} {f : ℂ → W → ℂ} {Ω : Set W} {q q' : ℝ}
    (hq : q' ≤ q) (h : GrowthGlobalUniform f Ω q) : GrowthGlobalUniform f Ω q' := by
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
  refine ⟨C, hC, min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro z w hw hzpos hzlt
  have hzδ : ‖z‖ < δ := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzlt (min_le_right _ _))
  have hpow : ‖z‖ ^ (q - ε) ≤ ‖z‖ ^ (q' - ε) :=
    rpow_le_rpow_of_exponent_ge_of_le_one hzpos hz1 (by linarith)
  calc
    ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε) := hb z w hw hzpos hzδ
    _ ≤ C * ‖z‖ ^ (q' - ε) := mul_le_mul_of_nonneg_left hpow hC

theorem GrowthCompactUniform.mono_exp {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q q' : ℝ}
    (hq : q' ≤ q) (h : GrowthCompactUniform f Ω q) : GrowthCompactUniform f Ω q' := by
  intro K hKΩ hKc ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := h K hKΩ hKc ε hε
  refine ⟨C, hC, min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro z w hw hzpos hzlt
  have hzδ : ‖z‖ < δ := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzlt (min_le_right _ _))
  have hpow : ‖z‖ ^ (q - ε) ≤ ‖z‖ ^ (q' - ε) :=
    rpow_le_rpow_of_exponent_ge_of_le_one hzpos hz1 (by linarith)
  calc
    ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε) := hb z w hw hzpos hzδ
    _ ≤ C * ‖z‖ ^ (q' - ε) := mul_le_mul_of_nonneg_left hpow hC

theorem GrowthLocallyUniform.mono_exp {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q q' : ℝ}
    (hq : q' ≤ q) (h : GrowthLocallyUniform f Ω q) : GrowthLocallyUniform f Ω q' := by
  intro w₀ hw₀ ε hε
  obtain ⟨U, hUo, hwU, C, hC, δ, hδ, hb⟩ := h w₀ hw₀ ε hε
  refine ⟨U, hUo, hwU, C, hC, min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro z w hw hzpos hzlt
  have hzδ : ‖z‖ < δ := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzlt (min_le_right _ _))
  have hpow : ‖z‖ ^ (q - ε) ≤ ‖z‖ ^ (q' - ε) :=
    rpow_le_rpow_of_exponent_ge_of_le_one hzpos hz1 (by linarith)
  calc
    ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε) := hb z w hw hzpos hzδ
    _ ≤ C * ‖z‖ ^ (q' - ε) := mul_le_mul_of_nonneg_left hpow hC

theorem GrowthLocallyUniformStrong.mono_exp {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q q' : ℝ}
    (hq : q' ≤ q) (h : GrowthLocallyUniformStrong f Ω q) :
    GrowthLocallyUniformStrong f Ω q' := by
  intro w₀ hw₀
  obtain ⟨U, hUo, hwU, hUbound⟩ := h w₀ hw₀
  refine ⟨U, hUo, hwU, ?_⟩
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := hUbound ε hε
  refine ⟨C, hC, min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro z w hw hzpos hzlt
  have hzδ : ‖z‖ < δ := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzlt (min_le_right _ _))
  have hpow : ‖z‖ ^ (q - ε) ≤ ‖z‖ ^ (q' - ε) :=
    rpow_le_rpow_of_exponent_ge_of_le_one hzpos hz1 (by linarith)
  calc
    ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε) := hb z w hw hzpos hzδ
    _ ≤ C * ‖z‖ ^ (q' - ε) := mul_le_mul_of_nonneg_left hpow hC

/-! ## Parameter-domain restriction -/

theorem GrowthFiberwise.mono_domain {W : Type*} {f : ℂ → W → ℂ} {Ω Ω' : Set W} {q : ℝ}
    (hΩ : Ω' ⊆ Ω) (h : GrowthFiberwise f Ω q) : GrowthFiberwise f Ω' q :=
  fun w hw => h w (hΩ hw)

theorem GrowthGlobalUniform.mono_domain {W : Type*} {f : ℂ → W → ℂ} {Ω Ω' : Set W} {q : ℝ}
    (hΩ : Ω' ⊆ Ω) (h : GrowthGlobalUniform f Ω q) : GrowthGlobalUniform f Ω' q := by
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
  exact ⟨C, hC, δ, hδ, fun z w hw hzpos hzlt => hb z w (hΩ hw) hzpos hzlt⟩

theorem GrowthCompactUniform.mono_domain {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω Ω' : Set W} {q : ℝ}
    (hΩ : Ω' ⊆ Ω) (h : GrowthCompactUniform f Ω q) : GrowthCompactUniform f Ω' q := by
  intro K hKΩ' hKc
  exact h K (fun w hw => hΩ (hKΩ' hw)) hKc

theorem GrowthLocallyUniform.mono_domain {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω Ω' : Set W} {q : ℝ}
    (hΩ : Ω' ⊆ Ω) (h : GrowthLocallyUniform f Ω q) : GrowthLocallyUniform f Ω' q := by
  intro w₀ hw₀ ε hε
  obtain ⟨U, hUo, hwU, C, hC, δ, hδ, hb⟩ := h w₀ (hΩ hw₀) ε hε
  refine ⟨U, hUo, hwU, C, hC, δ, hδ, ?_⟩
  intro z w hw hzpos hzlt
  exact hb z w ⟨hΩ hw.1, hw.2⟩ hzpos hzlt

theorem GrowthLocallyUniformStrong.mono_domain {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω Ω' : Set W} {q : ℝ}
    (hΩ : Ω' ⊆ Ω) (h : GrowthLocallyUniformStrong f Ω q) :
    GrowthLocallyUniformStrong f Ω' q := by
  intro w₀ hw₀
  obtain ⟨U, hUo, hwU, hUbound⟩ := h w₀ (hΩ hw₀)
  refine ⟨U, hUo, hwU, ?_⟩
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := hUbound ε hε
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro z w hw hzpos hzlt
  exact hb z w ⟨hΩ hw.1, hw.2⟩ hzpos hzlt

/-! ## Real-exponent norm estimates and division by `z ^ n` -/

/-- Norm estimate for dividing by an integral power of `z`. -/
lemma norm_zpow_inv_mul_le_norm {n : ℤ} {z : ℂ} (hz : z ≠ 0) {C a : ℝ} {x : ℂ}
    (hx : ‖x‖ ≤ C * ‖z‖ ^ a) :
    ‖(z ^ n)⁻¹ * x‖ ≤ C * ‖z‖ ^ (a - (n : ℝ)) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_inv : ‖(z ^ n)⁻¹‖ = ‖z‖ ^ (-(n : ℝ)) := by
    rw [norm_inv, Complex.norm_zpow, ← Real.rpow_intCast,
      ← Real.rpow_neg (le_of_lt hzpos)]
  calc
    ‖(z ^ n)⁻¹ * x‖ = ‖(z ^ n)⁻¹‖ * ‖x‖ := norm_mul _ _
    _ = ‖z‖ ^ (-(n : ℝ)) * ‖x‖ := by rw [hnorm_inv]
    _ ≤ ‖z‖ ^ (-(n : ℝ)) * (C * ‖z‖ ^ a) := by
      exact mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg (le_of_lt hzpos) _)
    _ = C * (‖z‖ ^ (-(n : ℝ)) * ‖z‖ ^ a) := by ring
    _ = C * ‖z‖ ^ (-(n : ℝ) + a) := by rw [← Real.rpow_add hzpos]
    _ = C * ‖z‖ ^ (a - (n : ℝ)) := by
      have hexp : -(n : ℝ) + a = a - (n : ℝ) := by ring
      rw [hexp]

/-- If `C * ‖z‖ ^ a → 0` as `z → 0` (which holds for `a > 0`), extract a
punctured-ball threshold. -/
lemma exists_delta_mul_rpow_lt {C a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < δ → C * ‖z‖ ^ a < η := by
  have hlim : Tendsto (fun z : ℂ => C * ‖z‖ ^ a) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (tendsto_norm_rpow_nhdsNE_zero ha).const_mul C
  have hEvWithin : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), C * ‖z‖ ^ a < η :=
    hlim.eventually (Iio_mem_nhds hη)
  rw [eventually_nhdsWithin_iff] at hEvWithin
  rw [Metric.eventually_nhds_iff] at hEvWithin
  obtain ⟨δ, hδ, hb⟩ := hEvWithin
  refine ⟨δ, hδ, ?_⟩
  intro z hzpos hzlt
  have hdist : dist z 0 < δ := by rwa [dist_zero_right]
  have hzne : z ≠ 0 := by rwa [← norm_pos_iff]
  exact hb hdist (by simpa using hzne)

theorem GrowthFiberAt.inv_zpow_mul {W : Type*} {f : ℂ → W → ℂ} {w : W} {q : ℝ} (n : ℤ)
    (h : GrowthFiberAt f w q) :
    GrowthFiberAt (fun z w => (z ^ n)⁻¹ * f z w) w (q - (n : ℝ)) := by
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro z hzpos hzlt
  have hzne : z ≠ 0 := by rwa [← norm_pos_iff]
  have hb' := hb z hzpos hzlt
  have hnorm := norm_zpow_inv_mul_le_norm (n := n) hzne hb'
  have hexp : q - ε - (n : ℝ) = (q - (n : ℝ)) - ε := by ring
  rwa [hexp] at hnorm

theorem GrowthFiberwise.inv_zpow_mul {W : Type*} {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ} (n : ℤ)
    (h : GrowthFiberwise f Ω q) :
    GrowthFiberwise (fun z w => (z ^ n)⁻¹ * f z w) Ω (q - (n : ℝ)) :=
  fun w hw => (h w hw).inv_zpow_mul n

theorem GrowthGlobalUniform.inv_zpow_mul {W : Type*} {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ}
    (n : ℤ) (h : GrowthGlobalUniform f Ω q) :
    GrowthGlobalUniform (fun z w => (z ^ n)⁻¹ * f z w) Ω (q - (n : ℝ)) := by
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := h ε hε
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro z w hw hzpos hzlt
  have hzne : z ≠ 0 := by rwa [← norm_pos_iff]
  have hb' := hb z w hw hzpos hzlt
  have hnorm := norm_zpow_inv_mul_le_norm (n := n) hzne hb'
  have hexp : q - ε - (n : ℝ) = (q - (n : ℝ)) - ε := by ring
  rwa [hexp] at hnorm

theorem GrowthCompactUniform.inv_zpow_mul {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ} (n : ℤ)
    (h : GrowthCompactUniform f Ω q) :
    GrowthCompactUniform (fun z w => (z ^ n)⁻¹ * f z w) Ω (q - (n : ℝ)) := by
  intro K hKΩ hKc ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := h K hKΩ hKc ε hε
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro z w hw hzpos hzlt
  have hzne : z ≠ 0 := by rwa [← norm_pos_iff]
  have hb' := hb z w hw hzpos hzlt
  have hnorm := norm_zpow_inv_mul_le_norm (n := n) hzne hb'
  have hexp : q - ε - (n : ℝ) = (q - (n : ℝ)) - ε := by ring
  rwa [hexp] at hnorm

theorem GrowthLocallyUniform.inv_zpow_mul {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ} (n : ℤ)
    (h : GrowthLocallyUniform f Ω q) :
    GrowthLocallyUniform (fun z w => (z ^ n)⁻¹ * f z w) Ω (q - (n : ℝ)) := by
  intro w₀ hw₀ ε hε
  obtain ⟨U, hUo, hwU, C, hC, δ, hδ, hb⟩ := h w₀ hw₀ ε hε
  refine ⟨U, hUo, hwU, C, hC, δ, hδ, ?_⟩
  intro z w hw hzpos hzlt
  have hzne : z ≠ 0 := by rwa [← norm_pos_iff]
  have hb' := hb z w hw hzpos hzlt
  have hnorm := norm_zpow_inv_mul_le_norm (n := n) hzne hb'
  have hexp : q - ε - (n : ℝ) = (q - (n : ℝ)) - ε := by ring
  rwa [hexp] at hnorm

theorem GrowthLocallyUniformStrong.inv_zpow_mul {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ} (n : ℤ)
    (h : GrowthLocallyUniformStrong f Ω q) :
    GrowthLocallyUniformStrong (fun z w => (z ^ n)⁻¹ * f z w) Ω (q - (n : ℝ)) := by
  intro w₀ hw₀
  obtain ⟨U, hUo, hwU, hUbound⟩ := h w₀ hw₀
  refine ⟨U, hUo, hwU, ?_⟩
  intro ε hε
  obtain ⟨C, hC, δ, hδ, hb⟩ := hUbound ε hε
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro z w hw hzpos hzlt
  have hzne : z ≠ 0 := by rwa [← norm_pos_iff]
  have hb' := hb z w hw hzpos hzlt
  have hnorm := norm_zpow_inv_mul_le_norm (n := n) hzne hb'
  have hexp : q - ε - (n : ℝ) = (q - (n : ℝ)) - ε := by ring
  rwa [hexp] at hnorm

/-! ## Vanishing of the divided function at the puncture -/

/-- If `n < q`, then `(z ^ n)⁻¹ * f z w → 0` as `z → 0` for each fixed
parameter `w`. -/
theorem GrowthFiberAt.inv_zpow_tendsto_zero {W : Type*} {f : ℂ → W → ℂ} {w : W} {q : ℝ}
    {n : ℤ} (hn : (n : ℝ) < q) (h : GrowthFiberAt f w q) :
    Tendsto (fun z : ℂ => (z ^ n)⁻¹ * f z w) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  let ε₀ : ℝ := (q - (n : ℝ)) / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  obtain ⟨C, _hC0, δ, hδ, hb⟩ := h ε₀ hε₀
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun z : ℂ => C * ‖z‖ ^ ε₀) ?_ ?_ ?_
  · exact Eventually.of_forall fun z => norm_nonneg _
  · have hball : ball (0 : ℂ) δ ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)
    filter_upwards [hball, self_mem_nhdsWithin] with z hzball hzne
    have hzne' : z ≠ 0 := by simpa using hzne
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne'
    have hzlt : ‖z‖ < δ := by
      rw [Metric.mem_ball, dist_zero_right] at hzball
      exact hzball
    have hb' := hb z hzpos hzlt
    have hnorm := norm_zpow_inv_mul_le_norm (n := n) hzne' hb'
    have hexp : q - ε₀ - (n : ℝ) = ε₀ := by dsimp [ε₀]; ring
    rw [hexp] at hnorm
    exact hnorm
  · have hlim : Tendsto (fun z : ℂ => C * ‖z‖ ^ ε₀) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa using (tendsto_norm_rpow_nhdsNE_zero hε₀).const_mul C
    exact hlim

/-- Uniform version on a compact parameter set: if `n < q`, then the divided
function is uniformly small on `K` near `z = 0`. -/
theorem GrowthCompactUniform.inv_zpow_eventually_lt {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ} {n : ℤ} (hn : (n : ℝ) < q)
    (h : GrowthCompactUniform f Ω q) :
    ∀ K : Set W, K ⊆ Ω → IsCompact K → ∀ η > 0, ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℂ, ∀ w ∈ K, 0 < ‖z‖ → ‖z‖ < δ →
        ‖(z ^ n)⁻¹ * f z w‖ < η := by
  intro K hKΩ hKc η hη
  let ε₀ : ℝ := (q - (n : ℝ)) / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  obtain ⟨C, _hC0, δ, hδ, hb⟩ := h K hKΩ hKc ε₀ hε₀
  obtain ⟨δ₂, hδ₂, hb₂⟩ := exists_delta_mul_rpow_lt hε₀ hη (C := C)
  refine ⟨min δ δ₂, lt_min hδ hδ₂, ?_⟩
  intro z w hw hzpos hzlt
  have hzδ : ‖z‖ < δ := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hzδ₂ : ‖z‖ < δ₂ := lt_of_lt_of_le hzlt (min_le_right _ _)
  have hzne : z ≠ 0 := by rwa [← norm_pos_iff]
  have hb' := hb z w hw hzpos hzδ
  have hnorm := norm_zpow_inv_mul_le_norm (n := n) hzne hb'
  have hexp : q - ε₀ - (n : ℝ) = ε₀ := by dsimp [ε₀]; ring
  rw [hexp] at hnorm
  exact lt_of_le_of_lt hnorm (hb₂ z hzpos hzδ₂)

/-- Local-uniform version near each parameter point. -/
theorem GrowthLocallyUniform.inv_zpow_eventually_lt {W : Type*} [TopologicalSpace W]
    {f : ℂ → W → ℂ} {Ω : Set W} {q : ℝ} {n : ℤ} (hn : (n : ℝ) < q)
    (h : GrowthLocallyUniform f Ω q) :
    ∀ w₀ ∈ Ω, ∀ η > 0, ∃ U : Set W, IsOpen U ∧ w₀ ∈ U ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℂ, ∀ w ∈ Ω ∩ U, 0 < ‖z‖ → ‖z‖ < δ →
        ‖(z ^ n)⁻¹ * f z w‖ < η := by
  intro w₀ hw₀ η hη
  let ε₀ : ℝ := (q - (n : ℝ)) / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  obtain ⟨U, hUo, hwU, C, _hC0, δ, hδ, hb⟩ := h w₀ hw₀ ε₀ hε₀
  obtain ⟨δ₂, hδ₂, hb₂⟩ := exists_delta_mul_rpow_lt hε₀ hη (C := C)
  refine ⟨U, hUo, hwU, min δ δ₂, lt_min hδ hδ₂, ?_⟩
  intro z w hw hzpos hzlt
  have hzδ : ‖z‖ < δ := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hzδ₂ : ‖z‖ < δ₂ := lt_of_lt_of_le hzlt (min_le_right _ _)
  have hzne : z ≠ 0 := by rwa [← norm_pos_iff]
  have hb' := hb z w hw hzpos hzδ
  have hnorm := norm_zpow_inv_mul_le_norm (n := n) hzne hb'
  have hexp : q - ε₀ - (n : ℝ) = ε₀ := by dsimp [ε₀]; ring
  rw [hexp] at hnorm
  exact lt_of_le_of_lt hnorm (hb₂ z hzpos hzδ₂)

/-! ## Multiplicativity of growth with respect to products -/

private lemma norm_mul_le_mul_rpow_add {z : ℂ} (hzpos : 0 < ‖z‖) {C₁ C₂ q₁ q₂ ε : ℝ}
    (hC₁ : 0 ≤ C₁) {a b : ℂ} (ha : ‖a‖ ≤ C₁ * ‖z‖ ^ (q₁ - ε / 2))
    (hb : ‖b‖ ≤ C₂ * ‖z‖ ^ (q₂ - ε / 2)) :
    ‖a * b‖ ≤ (C₁ * C₂) * ‖z‖ ^ (q₁ + q₂ - ε) := by
  calc
    ‖a * b‖ = ‖a‖ * ‖b‖ := norm_mul _ _
    _ ≤ (C₁ * ‖z‖ ^ (q₁ - ε / 2)) * (C₂ * ‖z‖ ^ (q₂ - ε / 2)) := by
      exact mul_le_mul ha hb (norm_nonneg _)
        (mul_nonneg hC₁ (Real.rpow_nonneg hzpos.le _))
    _ = (C₁ * C₂) * (‖z‖ ^ (q₁ - ε / 2) * ‖z‖ ^ (q₂ - ε / 2)) := by ring
    _ = (C₁ * C₂) * ‖z‖ ^ (q₁ + q₂ - ε) := by
      rw [← Real.rpow_add hzpos]
      have hexp : q₁ - ε / 2 + (q₂ - ε / 2) = q₁ + q₂ - ε := by ring
      rw [hexp]

theorem GrowthFiberAt.mul {W : Type*} {f g : ℂ → W → ℂ} {w : W} {q₁ q₂ : ℝ}
    (hf : GrowthFiberAt f w q₁) (hg : GrowthFiberAt g w q₂) :
    GrowthFiberAt (fun z w => f z w * g z w) w (q₁ + q₂) := by
  intro ε hε
  obtain ⟨Cf, hCf, δf, hδf, hbf⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨Cg, hCg, δg, hδg, hbg⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨Cf * Cg, mul_nonneg hCf hCg, min δf δg, lt_min hδf hδg, ?_⟩
  intro z hzpos hzlt
  have hzf : ‖z‖ < δf := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hzg : ‖z‖ < δg := lt_of_lt_of_le hzlt (min_le_right _ _)
  exact norm_mul_le_mul_rpow_add hzpos hCf (hbf z hzpos hzf) (hbg z hzpos hzg)

theorem GrowthFiberwise.mul {W : Type*} {f g : ℂ → W → ℂ} {Ω : Set W} {q₁ q₂ : ℝ}
    (hf : GrowthFiberwise f Ω q₁) (hg : GrowthFiberwise g Ω q₂) :
    GrowthFiberwise (fun z w => f z w * g z w) Ω (q₁ + q₂) :=
  fun w hw => (hf w hw).mul (hg w hw)

theorem GrowthGlobalUniform.mul {W : Type*} {f g : ℂ → W → ℂ} {Ω : Set W} {q₁ q₂ : ℝ}
    (hf : GrowthGlobalUniform f Ω q₁) (hg : GrowthGlobalUniform g Ω q₂) :
    GrowthGlobalUniform (fun z w => f z w * g z w) Ω (q₁ + q₂) := by
  intro ε hε
  obtain ⟨Cf, hCf, δf, hδf, hbf⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨Cg, hCg, δg, hδg, hbg⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨Cf * Cg, mul_nonneg hCf hCg, min δf δg, lt_min hδf hδg, ?_⟩
  intro z w hw hzpos hzlt
  have hzf : ‖z‖ < δf := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hzg : ‖z‖ < δg := lt_of_lt_of_le hzlt (min_le_right _ _)
  exact norm_mul_le_mul_rpow_add hzpos hCf (hbf z w hw hzpos hzf) (hbg z w hw hzpos hzg)

theorem GrowthCompactUniform.mul {W : Type*} [TopologicalSpace W]
    {f g : ℂ → W → ℂ} {Ω : Set W} {q₁ q₂ : ℝ}
    (hf : GrowthCompactUniform f Ω q₁) (hg : GrowthCompactUniform g Ω q₂) :
    GrowthCompactUniform (fun z w => f z w * g z w) Ω (q₁ + q₂) := by
  intro K hKΩ hKc ε hε
  obtain ⟨Cf, hCf, δf, hδf, hbf⟩ := hf K hKΩ hKc (ε / 2) (half_pos hε)
  obtain ⟨Cg, hCg, δg, hδg, hbg⟩ := hg K hKΩ hKc (ε / 2) (half_pos hε)
  refine ⟨Cf * Cg, mul_nonneg hCf hCg, min δf δg, lt_min hδf hδg, ?_⟩
  intro z w hw hzpos hzlt
  have hzf : ‖z‖ < δf := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hzg : ‖z‖ < δg := lt_of_lt_of_le hzlt (min_le_right _ _)
  exact norm_mul_le_mul_rpow_add hzpos hCf (hbf z w hw hzpos hzf) (hbg z w hw hzpos hzg)

theorem GrowthLocallyUniform.mul {W : Type*} [TopologicalSpace W]
    {f g : ℂ → W → ℂ} {Ω : Set W} {q₁ q₂ : ℝ}
    (hf : GrowthLocallyUniform f Ω q₁) (hg : GrowthLocallyUniform g Ω q₂) :
    GrowthLocallyUniform (fun z w => f z w * g z w) Ω (q₁ + q₂) := by
  intro w₀ hw₀ ε hε
  obtain ⟨Uf, hUfo, hwUf, Cf, hCf, δf, hδf, hbf⟩ := hf w₀ hw₀ (ε / 2) (half_pos hε)
  obtain ⟨Ug, hUgo, hwUg, Cg, hCg, δg, hδg, hbg⟩ := hg w₀ hw₀ (ε / 2) (half_pos hε)
  refine ⟨Uf ∩ Ug, hUfo.inter hUgo, ⟨hwUf, hwUg⟩, Cf * Cg, mul_nonneg hCf hCg,
    min δf δg, lt_min hδf hδg, ?_⟩
  intro z w hw hzpos hzlt
  have hwf : w ∈ Ω ∩ Uf := ⟨hw.1, hw.2.1⟩
  have hwg : w ∈ Ω ∩ Ug := ⟨hw.1, hw.2.2⟩
  have hzf : ‖z‖ < δf := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hzg : ‖z‖ < δg := lt_of_lt_of_le hzlt (min_le_right _ _)
  exact norm_mul_le_mul_rpow_add hzpos hCf (hbf z w hwf hzpos hzf) (hbg z w hwg hzpos hzg)

theorem GrowthLocallyUniformStrong.mul {W : Type*} [TopologicalSpace W]
    {f g : ℂ → W → ℂ} {Ω : Set W} {q₁ q₂ : ℝ}
    (hf : GrowthLocallyUniformStrong f Ω q₁) (hg : GrowthLocallyUniformStrong g Ω q₂) :
    GrowthLocallyUniformStrong (fun z w => f z w * g z w) Ω (q₁ + q₂) := by
  intro w₀ hw₀
  obtain ⟨Uf, hUfo, hwUf, hUf⟩ := hf w₀ hw₀
  obtain ⟨Ug, hUgo, hwUg, hUg⟩ := hg w₀ hw₀
  refine ⟨Uf ∩ Ug, hUfo.inter hUgo, ⟨hwUf, hwUg⟩, ?_⟩
  intro ε hε
  obtain ⟨Cf, hCf, δf, hδf, hbf⟩ := hUf (ε / 2) (half_pos hε)
  obtain ⟨Cg, hCg, δg, hδg, hbg⟩ := hUg (ε / 2) (half_pos hε)
  refine ⟨Cf * Cg, mul_nonneg hCf hCg, min δf δg, lt_min hδf hδg, ?_⟩
  intro z w hw hzpos hzlt
  have hwf : w ∈ Ω ∩ Uf := ⟨hw.1, hw.2.1⟩
  have hwg : w ∈ Ω ∩ Ug := ⟨hw.1, hw.2.2⟩
  have hzf : ‖z‖ < δf := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hzg : ‖z‖ < δg := lt_of_lt_of_le hzlt (min_le_right _ _)
  exact norm_mul_le_mul_rpow_add hzpos hCf (hbf z w hwf hzpos hzf) (hbg z w hwg hzpos hzg)

/-! ## Little-o formulations and additional norm facts -/

/-- `Complex.norm_zpow` restated using real power notation. -/
theorem norm_zpow_eq_rpow (z : ℂ) (n : ℤ) :
    ‖z ^ n‖ = ‖z‖ ^ (n : ℝ) := by
  rw [Complex.norm_zpow, Real.rpow_intCast]

/-- Fiberwise big-O for every `ε` is equivalent to fiberwise little-o for
every `ε`, by transport from `Mochizuki.Parabolic.Removable`. -/
theorem growthFiberAt_iff_littleO {W : Type*} (f : ℂ → W → ℂ) (w : W) (q : ℝ) :
    GrowthFiberAt f w q ↔
      ∀ ε > 0, Tendsto (fun z : ℂ => ‖f z w‖ / ‖z‖ ^ (q - ε))
        (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
  (growthFiberAt_iff_growthBoundAtZero f w q).trans
    (growthBoundAtZero_iff_littleOGrowthBoundAtZero (fun z : ℂ => f z w) q)

/-- Pointwise-in-parameter version of the little-o equivalence. -/
theorem growthFiberwise_iff_forall_littleO {W : Type*}
    (f : ℂ → W → ℂ) (Ω : Set W) (q : ℝ) :
    GrowthFiberwise f Ω q ↔
      ∀ w ∈ Ω, ∀ ε > 0,
        Tendsto (fun z : ℂ => ‖f z w‖ / ‖z‖ ^ (q - ε)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  constructor
  · intro h w hw
    exact (growthFiberAt_iff_littleO f w q).mp (h w hw)
  · intro h w hw
    exact (growthFiberAt_iff_littleO f w q).mpr (h w hw)

/-! ## Nonvacuous tests -/

/-- Monomials in `z` with a fixed (unit) parameter satisfy the global uniform
growth bound at every exponent `q ≤ n`. -/
theorem growthGlobalUniform_zpow_const {n : ℤ} {q : ℝ} (hq : q ≤ (n : ℝ)) :
    GrowthGlobalUniform (fun z : ℂ => fun _ : Unit => z ^ n) Set.univ q := by
  intro ε hε
  refine ⟨1, zero_le_one, 1, zero_lt_one, ?_⟩
  intro z w _hw hzpos hzlt
  have hz1 : ‖z‖ ≤ 1 := le_of_lt hzlt
  have hpow : ‖z‖ ^ ((n : ℝ)) ≤ ‖z‖ ^ (q - ε) :=
    rpow_le_rpow_of_exponent_ge_of_le_one hzpos hz1 (by linarith)
  calc
    ‖(fun _ : Unit => z ^ n) w‖ = ‖z ^ n‖ := rfl
    _ = ‖z‖ ^ ((n : ℤ) : ℝ) := norm_zpow_eq_rpow z n
    _ ≤ ‖z‖ ^ (q - ε) := hpow
    _ = 1 * ‖z‖ ^ (q - ε) := by rw [one_mul]

/-- Fractional exponent test: `z ↦ z` satisfies the bound with `q = 1/2`. -/
theorem growthGlobalUniform_test_fractional :
    GrowthGlobalUniform (fun z : ℂ => fun _ : Unit => z) Set.univ (1 / 2 : ℝ) := by
  simpa using growthGlobalUniform_zpow_const (n := 1) (q := (1 / 2 : ℝ)) (by norm_num)

/-- Negative exponent test: `z ↦ z⁻²` satisfies the bound with `q = -2`. -/
theorem growthGlobalUniform_test_negative :
    GrowthGlobalUniform (fun z : ℂ => fun _ : Unit => z ^ (-2 : ℤ)) Set.univ (-2 : ℝ) := by
  simpa using growthGlobalUniform_zpow_const (n := -2) (q := (-2 : ℝ)) (by norm_num)

/-- Constant function test at exponent `q = 0`. -/
theorem growthGlobalUniform_test_constant :
    GrowthGlobalUniform (fun _ : ℂ => fun _ : Unit => (1 : ℂ)) Set.univ 0 := by
  simpa using growthGlobalUniform_zpow_const (n := 0) (q := (0 : ℝ)) (by norm_num)

/-- The fiberwise `δ`-form and the filter form of the scalar theorem agree on
the monomial `z ^ 2` at exponent `q = 1`. -/
example : GrowthFiberAt (fun z : ℂ => fun _ : Unit => z ^ 2) () (1 : ℝ) :=
  (growthFiberAt_iff_growthBoundAtZero (fun z : ℂ => fun _ : Unit => z ^ 2) () (1 : ℝ)).mpr
    (growthBoundAtZero_zpow_of_le (n := 2) (q := (1 : ℝ)) (by norm_num))

/-- On `W = ℂ` with `Ω = univ`, compact-uniform and locally-uniform forms are
equivalent. -/
example {f : ℂ → ℂ → ℂ} {q : ℝ} :
    GrowthCompactUniform f Set.univ q ↔ GrowthLocallyUniform f Set.univ q :=
  growthCompactUniform_iff_locallyUniform isOpen_univ

/-- Domain restriction test. -/
example {f : ℂ → ℂ → ℂ} {q : ℝ}
    (h : GrowthGlobalUniform f Set.univ q) : GrowthCompactUniform f (ball (0 : ℂ) 1) q :=
  h.to_compactUniform.mono_domain (by intro w _; trivial)

/-- Division by `z ^ 1` lowers the growth exponent by one. -/
example {f : ℂ → ℂ → ℂ} {q : ℝ} (h : GrowthGlobalUniform f Set.univ q) :
    GrowthGlobalUniform (fun z w => (z ^ (1 : ℤ))⁻¹ * f z w) Set.univ (q - 1) := by
  simpa using h.inv_zpow_mul (1 : ℤ)

/-- The fiberwise growth predicate is equivalent to the existence of a
holomorphic factor at `0` on each fiber, by the scalar theorem in
`Mochizuki.Parabolic.Removable`. -/
theorem growthFiberAt_iff_hasAnalyticFactorAtZero {W : Type*}
    (f : ℂ → W → ℂ) (w : W) (q : ℝ)
    (hf : HolomorphicOnPuncturedAtZero (fun z : ℂ => f z w)) :
    GrowthFiberAt f w q ↔ HasAnalyticFactorAtZero (fun z : ℂ => f z w) q :=
  (growthFiberAt_iff_growthBoundAtZero f w q).trans
    (growthBound_iff_hasAnalyticFactor hf)

/-- Explicit-ball form of the same fiberwise bridge. -/
theorem growthFiberAt_iff_hasHolomorphicFactorAtZero {W : Type*}
    (f : ℂ → W → ℂ) (w : W) (q : ℝ)
    (hf : HolomorphicOnPuncturedAtZero (fun z : ℂ => f z w)) :
    GrowthFiberAt f w q ↔ HasHolomorphicFactorAtZero (fun z : ℂ => f z w) q :=
  (growthFiberAt_iff_growthBoundAtZero f w q).trans
    (growthBound_iff_hasHolomorphicFactor hf)

/-- Parameter-dependent product test: `(z, w) ↦ z * w` satisfies compact-uniform
growth with `q = 1` on the unit parameter disc. -/
theorem growthCompactUniform_test_param_mul :
    GrowthCompactUniform (fun z w : ℂ => z * w) (ball (0 : ℂ) 1) (1 : ℝ) := by
  intro K hKΩ _hKc ε hε
  refine ⟨1, zero_le_one, 1, zero_lt_one, ?_⟩
  intro z w hw hzpos hzlt
  have hwlt : ‖w‖ < 1 := by
    have hmem : w ∈ ball (0 : ℂ) 1 := hKΩ hw
    rw [Metric.mem_ball, dist_zero_right] at hmem
    exact hmem
  have hz1 : ‖z‖ ≤ 1 := le_of_lt hzlt
  have hzpow : ‖z‖ ≤ ‖z‖ ^ ((1 : ℝ) - ε) := by
    have hle : ‖z‖ ^ ((1 : ℝ)) ≤ ‖z‖ ^ ((1 : ℝ) - ε) :=
      rpow_le_rpow_of_exponent_ge_of_le_one hzpos hz1 (by linarith)
    simpa using hle
  calc
    ‖(fun z w : ℂ => z * w) z w‖ = ‖z‖ * ‖w‖ := norm_mul z w
    _ ≤ ‖z‖ * 1 := by
      exact mul_le_mul_of_nonneg_left (le_of_lt hwlt) (norm_nonneg z)
    _ = ‖z‖ := by rw [mul_one]
    _ ≤ ‖z‖ ^ ((1 : ℝ) - ε) := hzpow
    _ = 1 * ‖z‖ ^ ((1 : ℝ) - ε) := by rw [one_mul]


/-! ## Strictness of the quantifier forms (non-holomorphic test) -/

/-- A function whose fiberwise growth at `q = 0` holds but which is not
compact-uniform on `Ω = Set.univ`: every fiber is constant in `z`, so the
fiberwise predicate does not see the pole in the parameter at `w = 0`. -/
def growthQuantifierBadFunction (_z w : ℂ) : ℂ := if w = 0 then 0 else w⁻¹

theorem growthFiberwise_badFunction :
    GrowthFiberwise growthQuantifierBadFunction Set.univ 0 := by
  intro w _hw ε hε
  by_cases hw : w = 0
  · refine ⟨0, le_refl 0, 1, zero_lt_one, ?_⟩
    intro z _hzpos _hzlt
    simp [growthQuantifierBadFunction, hw]
  · refine ⟨‖w‖⁻¹, inv_nonneg.mpr (norm_nonneg w), 1, zero_lt_one, ?_⟩
    intro z hzpos hzlt
    have hz1 : ‖z‖ ≤ 1 := le_of_lt hzlt
    have hzpow : (1 : ℝ) ≤ ‖z‖ ^ (0 - ε) := by
      have h := Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (show -ε ≤ 0 by linarith)
      simpa using h
    have hf : ‖growthQuantifierBadFunction z w‖ = ‖w‖⁻¹ := by
      simp [growthQuantifierBadFunction, hw, norm_inv]
    rw [hf]
    calc
      ‖w‖⁻¹ = ‖w‖⁻¹ * 1 := by rw [mul_one]
      _ ≤ ‖w‖⁻¹ * ‖z‖ ^ (0 - ε) := by
        exact mul_le_mul_of_nonneg_left hzpow (inv_nonneg.mpr (norm_nonneg w))

theorem not_growthCompactUniform_badFunction :
    ¬ GrowthCompactUniform growthQuantifierBadFunction Set.univ 0 := by
  intro h
  obtain ⟨C, hC, δ, hδ, hb⟩ := h (Metric.closedBall (0 : ℂ) 1) (subset_univ _)
    (ProperSpace.isCompact_closedBall (0 : ℂ) 1) 1 zero_lt_one
  let z : ℂ := ((δ / 2 : ℝ) : ℂ)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hz_norm : ‖z‖ = δ / 2 := by
    dsimp [z]
    rw [Complex.norm_real, Real.norm_of_nonneg hδ2.le]
  have hzpos : 0 < ‖z‖ := by rw [hz_norm]; exact hδ2
  have hzlt : ‖z‖ < δ := by rw [hz_norm]; linarith
  let M : ℝ := C * ‖z‖ ^ (-1 : ℝ)
  have hMnonneg : 0 ≤ M := mul_nonneg hC (Real.rpow_nonneg (norm_nonneg z) _)
  have hM2pos : 0 < M + 2 := by linarith
  let w : ℂ := (((M + 2 : ℝ) : ℂ))⁻¹
  have hbase_ne : ((M + 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  have hwne : w ≠ 0 := by
    dsimp [w]
    exact inv_ne_zero hbase_ne
  have hwnorm : ‖w‖ = (M + 2)⁻¹ := by
    dsimp [w]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hM2pos.le]
  have hwball : w ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hwnorm]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hwbound := hb z w hwball hzpos hzlt
  have hfval : ‖growthQuantifierBadFunction z w‖ = M + 2 := by
    have h1 : growthQuantifierBadFunction z w = w⁻¹ := by
      simp [growthQuantifierBadFunction, hwne]
    rw [h1, norm_inv, hwnorm, inv_inv]
  have hrpow : ‖z‖ ^ (-1 : ℝ) = (‖z‖)⁻¹ := Real.rpow_neg_one _
  have hrpow2 : ‖z‖ ^ (0 - (1 : ℝ)) = (‖z‖)⁻¹ := by
    rw [show (0 : ℝ) - 1 = -1 by ring, hrpow]
  rw [hfval, hrpow2] at hwbound
  have hMvalue : M = C * (‖z‖)⁻¹ := by
    simp [M, hrpow]
  rw [← hMvalue] at hwbound
  linarith


/-! ## Fixed-`ε` form and monotonicity in `ε` -/

/-- The fixed-`ε` estimate at one parameter value. -/
def GrowthBoundAtEps {W : Type*} (f : ℂ → W → ℂ) (w : W) (q ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < δ → ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε)

theorem growthFiberAt_iff_forall_growthBoundAtEps {W : Type*}
    (f : ℂ → W → ℂ) (w : W) (q : ℝ) :
    GrowthFiberAt f w q ↔ ∀ ε > 0, GrowthBoundAtEps f w q ε :=
  Iff.rfl

/-- Fixed-`ε` monotonicity: increasing `ε` makes the estimate weaker. -/
theorem GrowthBoundAtEps.mono_eps {W : Type*} {f : ℂ → W → ℂ} {w : W} {q ε ε' : ℝ}
    (hεε' : ε ≤ ε') (h : GrowthBoundAtEps f w q ε) : GrowthBoundAtEps f w q ε' := by
  obtain ⟨C, hC, δ, hδ, hb⟩ := h
  refine ⟨C, hC, min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro z hzpos hzlt
  have hzδ : ‖z‖ < δ := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzlt (min_le_right _ _))
  have hpow : ‖z‖ ^ (q - ε) ≤ ‖z‖ ^ (q - ε') :=
    rpow_le_rpow_of_exponent_ge_of_le_one hzpos hz1 (by linarith)
  calc
    ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε) := hb z hzpos hzδ
    _ ≤ C * ‖z‖ ^ (q - ε') := mul_le_mul_of_nonneg_left hpow hC

/-- Fixed-`ε` monotonicity in the exponent `q`. -/
theorem GrowthBoundAtEps.mono_q {W : Type*} {f : ℂ → W → ℂ} {w : W} {q q' ε : ℝ}
    (hq : q' ≤ q) (h : GrowthBoundAtEps f w q ε) : GrowthBoundAtEps f w q' ε := by
  obtain ⟨C, hC, δ, hδ, hb⟩ := h
  refine ⟨C, hC, min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro z hzpos hzlt
  have hzδ : ‖z‖ < δ := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzlt (min_le_right _ _))
  have hpow : ‖z‖ ^ (q - ε) ≤ ‖z‖ ^ (q' - ε) :=
    rpow_le_rpow_of_exponent_ge_of_le_one hzpos hz1 (by linarith)
  calc
    ‖f z w‖ ≤ C * ‖z‖ ^ (q - ε) := hb z hzpos hzδ
    _ ≤ C * ‖z‖ ^ (q' - ε) := mul_le_mul_of_nonneg_left hpow hC

end

end Mochizuki
