module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
The fibrewise linear algebra behind de Borbon–Panov, *Polyhedral Kähler
metrics on CPⁿ*, Definition 5.1 and Lemma 5.14. We take the coefficient
of Ω in ∇ = d − Ω. No splitting or diagonalizability is assumed.
-/

@[expose] public section

namespace Mochizuki

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The two graded actions for a flag 0 ≤ T ≤ V with weights 0 and a.
This only describes the residue on one fibre, not logarithmic extension. -/
structure TwoStepResidue (T : Submodule K V) (a : K) (A : V →ₗ[K] V) : Prop where
  zero_on_initial : T ≤ LinearMap.ker A
  scalar_mod_initial : ∀ x : V, A x - a • x ∈ T

namespace TwoStepResidue

variable {T : Submodule K V} {a : K} {A : V →ₗ[K] V}
variable (h : TwoStepResidue T a A)
include h

theorem quotient_action (x : V) : T.mkQ (A x) = a • T.mkQ x := by
  have hz : A x - a • x ∈ LinearMap.ker T.mkQ := by
    rw [Submodule.ker_mkQ]
    exact h.scalar_mod_initial x
  rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hz
  exact hz

theorem kernel_eq (ha : a ≠ 0) : LinearMap.ker A = T := by
  refine le_antisymm (fun x hx => ?_) h.zero_on_initial
  have he := h.quotient_action x
  rw [LinearMap.mem_ker.mp hx, map_zero, eq_comm, smul_eq_zero] at he
  have hx' : x ∈ LinearMap.ker T.mkQ := LinearMap.mem_ker.mpr (he.resolve_left ha)
  rwa [Submodule.ker_mkQ] at hx'

theorem quadratic (x : V) : A (A x) = a • A x := by
  have hz := LinearMap.mem_ker.mp (h.zero_on_initial (h.scalar_mod_initial x))
  rwa [map_sub, map_smul, sub_eq_zero] at hz

/-- Factor A through V/T and swap the two factors under the trace. -/
theorem trace_eq [FiniteDimensional K V] :
    LinearMap.trace K V A = a * (Module.finrank K (V ⧸ T) : K) := by
  let B : (V ⧸ T) →ₗ[K] V := T.liftQ A h.zero_on_initial
  have hBA : B.comp T.mkQ = A := T.liftQ_mkQ A h.zero_on_initial
  have hAB : T.mkQ.comp B = a • (LinearMap.id : (V ⧸ T) →ₗ[K] (V ⧸ T)) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := T.mkQ_surjective y
    change T.mkQ ((B.comp T.mkQ) x) = a • T.mkQ x
    rw [hBA]
    exact h.quotient_action x
  calc
    _ = LinearMap.trace K V (B.comp T.mkQ) := by rw [hBA]
    _ = LinearMap.trace K (V ⧸ T) (T.mkQ.comp B) := LinearMap.trace_comp_comm' T.mkQ B
    _ = _ := by rw [hAB, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- The two fibre identities used along a generic strict transform of a hyperplane. -/
theorem hyperplane [FiniteDimensional K V] (ha : a ≠ 0)
    (hc : Module.finrank K (V ⧸ T) = 1) :
    LinearMap.ker A = T ∧ LinearMap.trace K V A = a := by
  exact ⟨h.kernel_eq ha, by rw [h.trace_eq, hc, Nat.cast_one, mul_one]⟩

end TwoStepResidue
end Mochizuki
