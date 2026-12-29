module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Tactic.Linarith

/-!
# Local-to-global gluing for holomorphic z-factorizations

Let `E` be a complex normed space of parameters, `U ⊆ E` an open parameter
set, `ρ > 0` a radius, and `f : ℂ × E → ℂ`.  A `LocalFactor f N ρ U` is a
holomorphic function `g` on the full product `ball 0 ρ × U` such that
`f (z,w) = z^N * g (z,w)` for `z` in the punctured ball and `w ∈ U`.

The file proves:

* compatibility of two local factors on the overlap of their parameter
  neighbourhoods (using the identity theorem in the `z`-variable, or more
  precisely continuity at `z = 0` because both factors already extend across
  `z = 0`);
* existence of a global glued factor on `ball 0 ρ × ⋃ i, U i` for a family
  of local factors having a common radius `ρ`, with differentiability in the
  product variable;
* uniqueness of the glued factor among holomorphic `f`-factorizations on the
  same product domain;
* compactness patching: from a family of local factors with possibly varying
  radii whose parameter sets cover a compact `K`, one extracts a finite
  subcover, a uniform positive radius `ρ` on it, and a holomorphic factor on
  `ball 0 ρ × V` for an open `V ⊇ K`.

No growth estimate or removable-singularity argument is used here: this is
the independent gluing layer that can be fed by any local existence proof.
-/

@[expose] public section

namespace Mochizuki.MultiVariableRemovable

open Set Metric Filter Topology
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable section

/-- The full product of the `z`-disc of radius `ρ` with a parameter set `U`. -/
def zDiscProd (ρ : ℝ) (U : Set E) : Set (ℂ × E) :=
  Metric.ball (0 : ℂ) ρ ×ˢ U

/-- The punctured product of the `z`-disc of radius `ρ` with `U`. -/
def puncturedZDiscProd (ρ : ℝ) (U : Set E) : Set (ℂ × E) :=
  (Metric.ball (0 : ℂ) ρ \ {0}) ×ˢ U

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
lemma mem_zDiscProd {ρ : ℝ} {U : Set E} {p : ℂ × E} :
    p ∈ zDiscProd ρ U ↔ p.1 ∈ Metric.ball (0 : ℂ) ρ ∧ p.2 ∈ U :=
  Set.mem_prod

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
lemma mem_puncturedZDiscProd {ρ : ℝ} {U : Set E} {p : ℂ × E} :
    p ∈ puncturedZDiscProd ρ U ↔
      p.1 ∈ Metric.ball (0 : ℂ) ρ ∧ p.1 ≠ 0 ∧ p.2 ∈ U := by
  simp [puncturedZDiscProd, Set.mem_prod, and_assoc]

/-- A local holomorphic factorization of `f` by `z ^ N` on `ball 0 ρ × U`.
The parameter set `U` is open and `ρ > 0`. -/
structure LocalFactor (f : ℂ × E → ℂ) (N : ℤ) (ρ : ℝ) (U : Set E) where
  g : ℂ × E → ℂ
  pos_radius : 0 < ρ
  isOpen_param : IsOpen U
  holo : DifferentiableOn ℂ g (zDiscProd ρ U)
  eq_on_punctured : ∀ z w, z ∈ Metric.ball (0 : ℂ) ρ → z ≠ 0 → w ∈ U →
    f (z, w) = z ^ N * g (z, w)

namespace LocalFactor

variable {f : ℂ × E → ℂ} {N : ℤ} {ρ ρ₁ ρ₂ : ℝ} {U U₁ U₂ : Set E}

/-- Restriction of a local factor to a smaller radius and smaller open
parameter set. -/
def restrict (d : LocalFactor f N ρ U) {ρ' : ℝ} {U' : Set E}
    (hρ' : 0 < ρ') (hρ : ρ' ≤ ρ) (hU : U' ⊆ U) (hUopen : IsOpen U') :
    LocalFactor f N ρ' U' where
  g := d.g
  pos_radius := hρ'
  isOpen_param := hUopen
  holo := d.holo.mono (fun _p hp => ⟨Metric.ball_subset_ball hρ hp.1, hU hp.2⟩)
  eq_on_punctured := fun z w hz hz0 hw =>
    d.eq_on_punctured z w (Metric.ball_subset_ball hρ hz) hz0 (hU hw)

/-- Each slice in `z` of a local factor is holomorphic on the full disc. -/
lemma differentiableOn_slice (d : LocalFactor f N ρ U) {w : E} (hw : w ∈ U) :
    DifferentiableOn ℂ (fun z : ℂ => d.g (z, w)) (Metric.ball (0 : ℂ) ρ) := by
  intro z hz
  have hmem : (z, w) ∈ zDiscProd ρ U := ⟨hz, hw⟩
  have hopen : IsOpen (zDiscProd ρ U) := Metric.isOpen_ball.prod d.isOpen_param
  have hAt : DifferentiableAt ℂ d.g (z, w) :=
    d.holo.differentiableAt (hopen.mem_nhds hmem)
  have hpath : DifferentiableAt ℂ (fun t : ℂ => (t, w)) z :=
    (differentiableAt_id : DifferentiableAt ℂ (fun t : ℂ => t) z).prodMk
      (differentiableAt_const w)
  exact (hAt.comp z hpath).differentiableWithinAt

/-- The `z`-slice at a fixed parameter is continuous at `z = 0`. -/
lemma continuousAt_slice_zero (d : LocalFactor f N ρ U) {w : E} (hw : w ∈ U) :
    ContinuousAt (fun z : ℂ => d.g (z, w)) 0 := by
  have hz0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ :=
    Metric.mem_ball_self d.pos_radius
  have hAt : DifferentiableAt ℂ (fun z : ℂ => d.g (z, w)) 0 :=
    (d.differentiableOn_slice hw).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz0)
  exact hAt.continuousAt

/-- Compatibility away from `z = 0`: two local factors with the same `f` and
`N` agree wherever both are defined and `z ≠ 0`. -/
lemma compat_of_ne (d₁ : LocalFactor f N ρ₁ U₁) (d₂ : LocalFactor f N ρ₂ U₂)
    {z : ℂ} {w : E} (hz₁ : z ∈ Metric.ball (0 : ℂ) ρ₁)
    (hz₂ : z ∈ Metric.ball (0 : ℂ) ρ₂) (hz : z ≠ 0)
    (hw₁ : w ∈ U₁) (hw₂ : w ∈ U₂) :
    d₁.g (z, w) = d₂.g (z, w) := by
  have h1 := d₁.eq_on_punctured z w hz₁ hz hw₁
  have h2 := d₂.eq_on_punctured z w hz₂ hz hw₂
  have hprod : z ^ N * d₁.g (z, w) = z ^ N * d₂.g (z, w) := by
    calc
      z ^ N * d₁.g (z, w) = f (z, w) := h1.symm
      _ = z ^ N * d₂.g (z, w) := h2
  exact mul_left_cancel₀ (zpow_ne_zero N hz) hprod

/-- Compatibility of two local factors on the common full `z`-disc times the
intersection of their parameter sets.  At `z = 0` equality follows by
continuity of the two holomorphic extensions; no removable-singularity
theorem is needed here. -/
theorem compat (d₁ : LocalFactor f N ρ₁ U₁) (d₂ : LocalFactor f N ρ₂ U₂)
    {z : ℂ} {w : E} (hz₁ : z ∈ Metric.ball (0 : ℂ) ρ₁)
    (hz₂ : z ∈ Metric.ball (0 : ℂ) ρ₂) (hw₁ : w ∈ U₁) (hw₂ : w ∈ U₂) :
    d₁.g (z, w) = d₂.g (z, w) := by
  by_cases hz : z = 0
  · subst hz
    have hδ : 0 < min ρ₁ ρ₂ := lt_min d₁.pos_radius d₂.pos_radius
    have hballmem : Metric.ball (0 : ℂ) (min ρ₁ ρ₂) ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)
    have hev : (fun t : ℂ => d₁.g (t, w)) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun t : ℂ => d₂.g (t, w)) := by
      filter_upwards [hballmem, self_mem_nhdsWithin] with t htball htne
      have htne' : t ≠ 0 := by simpa using htne
      have ht₁ : t ∈ Metric.ball (0 : ℂ) ρ₁ :=
        Metric.ball_subset_ball (min_le_left _ _) htball
      have ht₂ : t ∈ Metric.ball (0 : ℂ) ρ₂ :=
        Metric.ball_subset_ball (min_le_right _ _) htball
      exact d₁.compat_of_ne d₂ ht₁ ht₂ htne' hw₁ hw₂
    have hlim₁ : Tendsto (fun t : ℂ => d₁.g (t, w)) (𝓝[≠] (0 : ℂ))
        (𝓝 (d₁.g (0, w))) :=
      (d₁.continuousAt_slice_zero hw₁).tendsto.mono_left nhdsWithin_le_nhds
    have hlim₂ : Tendsto (fun t : ℂ => d₂.g (t, w)) (𝓝[≠] (0 : ℂ))
        (𝓝 (d₂.g (0, w))) :=
      (d₂.continuousAt_slice_zero hw₂).tendsto.mono_left nhdsWithin_le_nhds
    have hlim₂' : Tendsto (fun t : ℂ => d₂.g (t, w)) (𝓝[≠] (0 : ℂ))
        (𝓝 (d₁.g (0, w))) :=
      hlim₁.congr' hev
    exact (tendsto_nhds_unique hlim₂ hlim₂').symm
  · exact d₁.compat_of_ne d₂ hz₁ hz₂ hz hw₁ hw₂

/-- Uniqueness of a local factor with fixed `f`, `N`, `ρ` and `U` on the full
product domain. -/
lemma g_eq (d₁ d₂ : LocalFactor f N ρ U) :
    ∀ p ∈ zDiscProd ρ U, d₁.g p = d₂.g p := by
  intro p hp
  rcases p with ⟨z, w⟩
  exact d₁.compat d₂ hp.1 hp.1 hp.2 hp.2

end LocalFactor

section Gluing

variable {f : ℂ × E → ℂ} {N : ℤ} {ρ : ℝ} {ι : Type*}

/-- Glue a family of local factors having a common radius `ρ`.  At a point
whose parameter belongs to some `U i`, the value is that of the chosen local
factor; outside `⋃ i, U i` the value is set to `0` and is irrelevant. -/
noncomputable def glueFamily {U : ι → Set E}
    (d : ∀ i, LocalFactor f N ρ (U i)) : ℂ × E → ℂ :=
  fun p => by
    classical
    exact if h : ∃ i, p.2 ∈ U i then
      (d (Classical.choose h)).g p
    else 0

lemma glueFamily_eq_of_mem {U : ι → Set E}
    (d : ∀ i, LocalFactor f N ρ (U i)) {i : ι} {p : ℂ × E}
    (hpz : p.1 ∈ Metric.ball (0 : ℂ) ρ) (hpU : p.2 ∈ U i) :
    glueFamily d p = (d i).g p := by
  have hex : ∃ j, p.2 ∈ U j := ⟨i, hpU⟩
  have hdef : glueFamily d p = (d (Classical.choose hex)).g p := by
    unfold glueFamily
    simp [hex]
  rw [hdef]
  have hj : p.2 ∈ U (Classical.choose hex) := Classical.choose_spec hex
  exact (d (Classical.choose hex)).compat (d i) hpz hpz hj hpU

/-- The glued family is holomorphic on the full `z`-disc times the union of
all parameter neighbourhoods. -/
theorem glueFamily_differentiableOn {U : ι → Set E}
    (d : ∀ i, LocalFactor f N ρ (U i)) :
    DifferentiableOn ℂ (glueFamily d) (zDiscProd ρ (⋃ i, U i)) := by
  intro p hp
  rcases hp with ⟨hpz, hpUunion⟩
  rcases Set.mem_iUnion.mp hpUunion with ⟨i, hiU⟩
  have hopen_i : IsOpen (zDiscProd ρ (U i)) :=
    Metric.isOpen_ball.prod (d i).isOpen_param
  have hp_i : p ∈ zDiscProd ρ (U i) := ⟨hpz, hiU⟩
  have hEq : glueFamily d =ᶠ[𝓝 p] (d i).g := by
    filter_upwards [hopen_i.mem_nhds hp_i] with q hq
    exact glueFamily_eq_of_mem d hq.1 hq.2
  have hgAt : DifferentiableAt ℂ (d i).g p :=
    (d i).holo.differentiableAt (hopen_i.mem_nhds hp_i)
  exact (hgAt.congr_of_eventuallyEq hEq).differentiableWithinAt

/-- The glued family factors `f` on the punctured `z`-disc times the union. -/
theorem glueFamily_eq_factor {U : ι → Set E}
    (d : ∀ i, LocalFactor f N ρ (U i)) {i : ι} {z : ℂ} {w : E}
    (hz : z ∈ Metric.ball (0 : ℂ) ρ) (hz0 : z ≠ 0) (hw : w ∈ U i) :
    f (z, w) = z ^ N * glueFamily d (z, w) := by
  rw [glueFamily_eq_of_mem d hz hw]
  exact (d i).eq_on_punctured z w hz hz0 hw

/-- The glued function viewed as a `LocalFactor` on the union of the parameter
neighbourhoods (assuming the index type is nonempty so that a positive radius
is available). -/
noncomputable def glueFamilyLocalFactor [Nonempty ι] {U : ι → Set E}
    (d : ∀ i, LocalFactor f N ρ (U i)) :
    LocalFactor f N ρ (⋃ i, U i) where
  g := glueFamily d
  pos_radius := (d (Classical.choice (inferInstance : Nonempty ι))).pos_radius
  isOpen_param := isOpen_iUnion (fun i => (d i).isOpen_param)
  holo := glueFamily_differentiableOn d
  eq_on_punctured := by
    intro z w hz hz0 hw
    rcases Set.mem_iUnion.mp hw with ⟨i, hi⟩
    exact glueFamily_eq_factor d hz hz0 hi

/-- Any local factor on the union with the same radius agrees with the glued
factor on the full product domain. -/
theorem eq_glueFamily_on_domain [Nonempty ι] {U : ι → Set E}
    (d : ∀ i, LocalFactor f N ρ (U i))
    (dh : LocalFactor f N ρ (⋃ i, U i)) {p : ℂ × E}
    (hp : p ∈ zDiscProd ρ (⋃ i, U i)) :
    dh.g p = glueFamily d p :=
  dh.compat (glueFamilyLocalFactor d) hp.1 hp.1 hp.2 hp.2


/-- Global gluing over an arbitrary parameter region when a common positive
radius `ρ` is available locally at every point.  If every `w ∈ Ω` has an open
neighbourhood `U ⊆ Ω` carrying a local factor on `ball 0 ρ × U`, then there is
a single holomorphic factor on the full product `ball 0 ρ × Ω`. -/
theorem exists_global_glue_of_local_common_radius
    {f : ℂ × E → ℂ} {N : ℤ} {Ω : Set E} {ρ : ℝ}
    (hlocal : ∀ w ∈ Ω, ∃ U : Set E, IsOpen U ∧ w ∈ U ∧ U ⊆ Ω ∧
      Nonempty (LocalFactor f N ρ U)) :
    ∃ g : ℂ × E → ℂ, DifferentiableOn ℂ g (zDiscProd ρ Ω) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ρ, z ≠ 0 → ∀ w ∈ Ω,
        f (z, w) = z ^ N * g (z, w) := by
  classical
  let U : Ω → Set E := fun w => Classical.choose (hlocal w.1 w.2)
  have hspec : ∀ w : Ω,
      IsOpen (U w) ∧ w.1 ∈ U w ∧ U w ⊆ Ω ∧
        Nonempty (LocalFactor f N ρ (U w)) :=
    fun w => Classical.choose_spec (hlocal w.1 w.2)
  let d : ∀ w : Ω, LocalFactor f N ρ (U w) := fun w =>
    Classical.choice (hspec w).2.2.2
  have hUnion : (⋃ w : Ω, U w) = Ω := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨w, hw⟩
      exact (hspec w).2.2.1 hw
    · intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hspec ⟨x, hx⟩).2.1⟩
  refine ⟨glueFamily d, ?_, ?_⟩
  · have hg := glueFamily_differentiableOn d
    rw [hUnion] at hg
    exact hg
  · intro z hz hz0 w hw
    exact glueFamily_eq_factor d (i := ⟨w, hw⟩) hz hz0 (hspec ⟨w, hw⟩).2.1

end Gluing

section CompactPatching

variable {f : ℂ × E → ℂ} {N : ℤ} {ι : Type*}

/-- Compactness patching.  Suppose `(U i)` is an open cover of a compact set
`K`, and on each `ball 0 (ρ i) × U i` we have a local holomorphic factor
`d i`.  Then there is a uniform positive radius `ρ > 0`, an open set
`V ⊇ K` inside `⋃ i, U i`, and a holomorphic function `g` on
`ball 0 ρ × V` satisfying `f (z,w) = z^N * g (z,w)` on the punctured part.

The proof extracts a finite subcover, takes the minimum of the corresponding
positive radii, restricts all local factors to that common radius, and glues
them using `glueFamily`. -/
theorem exists_uniform_glue_of_compact
    {U : ι → Set E} {ρs : ι → ℝ}
    (d : ∀ i, LocalFactor f N (ρs i) (U i))
    {K : Set E} (hK : IsCompact K) (hcoverK : K ⊆ ⋃ i, U i) :
    ∃ ρ > 0, ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ V ⊆ ⋃ i, U i ∧
      ∃ g : ℂ × E → ℂ,
        DifferentiableOn ℂ g (zDiscProd ρ V) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) ρ, z ≠ 0 → ∀ w ∈ V,
          f (z, w) = z ^ N * g (z, w) := by
  classical
  obtain ⟨t, htcover⟩ :=
    hK.elim_finite_subcover U (fun i => (d i).isOpen_param) hcoverK
  let r : ℝ := if h : t.Nonempty then t.inf' h (fun i => ρs i) else 1
  have hrpos : 0 < r := by
    dsimp only [r]
    split_ifs with h
    · rw [Finset.lt_inf'_iff h]
      intro i _
      exact (d i).pos_radius
    · norm_num
  have hrle : ∀ i ∈ t, r ≤ ρs i := by
    intro i hi
    dsimp only [r]
    have h : t.Nonempty := ⟨i, hi⟩
    simp only [dite_eq_left h]
    exact Finset.inf'_le (fun j => ρs j) hi
  let U' : t → Set E := fun i => U i.1
  let d' : ∀ i : t, LocalFactor f N r (U' i) := fun i =>
    (d i.1).restrict hrpos (hrle i.1 i.2) (by intro x hx; exact hx)
      (d i.1).isOpen_param
  let V : Set E := ⋃ i : t, U' i
  have hVopen : IsOpen V := isOpen_iUnion (fun i : t => (d i.1).isOpen_param)
  have hKV : K ⊆ V := by
    intro w hw
    have hmem := htcover hw
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨hit, hwi⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, hit⟩, hwi⟩
  have hVsub : V ⊆ ⋃ i, U i := by
    intro w hw
    rcases Set.mem_iUnion.mp hw with ⟨i, hwi⟩
    exact Set.mem_iUnion.mpr ⟨i.1, hwi⟩
  refine ⟨r, hrpos, V, hVopen, hKV, hVsub, glueFamily d', ?_, ?_⟩
  · simpa [V, U'] using glueFamily_differentiableOn d'
  · intro z hz hz0 w hw
    rcases Set.mem_iUnion.mp hw with ⟨i, hwi⟩
    exact glueFamily_eq_factor d' (i := i) hz hz0 hwi


/-- Local factorization data centered at one parameter point `w` inside an
open parameter region `Ω`.  This is just convenient packaging for applying
compactness patching to a pointwise local-existence hypothesis. -/
structure LocalFactorAt (f : ℂ × E → ℂ) (N : ℤ) (Ω : Set E) (w : E) where
  ρ : ℝ
  U : Set E
  data : LocalFactor f N ρ U
  mem_U : w ∈ U
  subset_Ω : U ⊆ Ω

/-- Pointwise local factorizations on an open parameter region imply, on
every compact subset `K` of the region, a factorization on a full z-disc of
uniform positive radius times an open neighbourhood `V ⊇ K` of `K`.

This is the pointwise-input form of `exists_uniform_glue_of_compact`. -/
theorem exists_uniform_glue_on_compact
    {f : ℂ × E → ℂ} {N : ℤ} {Ω K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hlocal : ∀ w ∈ Ω, Nonempty (LocalFactorAt f N Ω w)) :
    ∃ ρ > 0, ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧
      ∃ g : ℂ × E → ℂ,
        DifferentiableOn ℂ g (zDiscProd ρ V) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) ρ, z ≠ 0 → ∀ w ∈ V,
          f (z, w) = z ^ N * g (z, w) := by
  classical
  let dataAt : ∀ w : Ω, LocalFactorAt f N Ω w.1 := fun w =>
    Classical.choice (hlocal w.1 w.2)
  let U : Ω → Set E := fun w => (dataAt w).U
  let ρs : Ω → ℝ := fun w => (dataAt w).ρ
  let d : ∀ w : Ω, LocalFactor f N (ρs w) (U w) := fun w => (dataAt w).data
  have hcoverK : K ⊆ ⋃ w : Ω, U w := by
    intro x hx
    have hxΩ : x ∈ Ω := hKΩ hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hxΩ⟩, (dataAt ⟨x, hxΩ⟩).mem_U⟩
  obtain ⟨ρ, hρ, V, hVopen, hKV, hVsub, g, hgdiff, hgeq⟩ :=
    exists_uniform_glue_of_compact (f := f) (N := N) (U := U) (ρs := ρs) d
      hK hcoverK
  have hVΩ : V ⊆ Ω := by
    intro x hx
    rcases Set.mem_iUnion.mp (hVsub hx) with ⟨w, hw⟩
    exact (dataAt w).subset_Ω hw
  exact ⟨ρ, hρ, V, hVopen, hKV, hVΩ, g, hgdiff, hgeq⟩

end CompactPatching

end

end Mochizuki.MultiVariableRemovable
