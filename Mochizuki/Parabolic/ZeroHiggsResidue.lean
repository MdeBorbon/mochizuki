module

public import Mochizuki.Parabolic.GradedMap
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
Zero Higgs field: automatic vanishing and diagonalizability of graded residues.

In Mochizuki's zero-Higgs specialization every graded Higgs residue is the
zero endomorphism.  This module records that elementary finite-dimensional
fact: the graded map induced by the zero endomorphism vanishes, and every
zero endomorphism on a finite-dimensional complex space has a diagonal
(eigen)basis.  It isolates the linear-algebraic part of the M06
Definition 3.25 semisimplicity hypothesis, not the analytic existence theorem.
-/

@[expose] public section

namespace Mochizuki

section ZeroEndo

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A finite-dimensional complex endomorphism is semisimple in the
eigenbasis sense used for zero Higgs residues. -/
def HasEigenbasis [FiniteDimensional ℂ M] (A : M →ₗ[ℂ] M) : Prop :=
  ∃ (b : Module.Basis (Fin (Module.finrank ℂ M)) ℂ M)
    (μ : Fin (Module.finrank ℂ M) → ℂ),
    ∀ i, A (b i) = μ i • b i

/-- The zero endomorphism is diagonal in any basis, with all eigenvalues zero. -/
theorem hasEigenbasis_zero [FiniteDimensional ℂ M] :
    HasEigenbasis (0 : M →ₗ[ℂ] M) := by
  classical
  refine ⟨Module.finBasis ℂ M, fun _ => 0, ?_⟩
  intro i
  simp

end ZeroEndo

namespace Flag

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The zero endomorphism preserves every flag. -/
theorem preserves_zero (F : Flag V) : F.Preserves (0 : V →ₗ[ℂ] V) := by
  intro t x hx
  simp

/-- The graded map induced by the zero endomorphism is zero at every level. -/
theorem gradedMap_zero (F : Flag V) (t : ℝ) :
    F.gradedMap (0 : V →ₗ[ℂ] V) F.preserves_zero t = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ :=
    Submodule.mkQ_surjective ((F.lower t).comap (F.step t).subtype) y
  change F.gradedMap (0 : V →ₗ[ℂ] V) F.preserves_zero t (F.grMk t x) =
    (0 : F.Gr t)
  rw [F.gradedMap_mk]
  simp

/-- Every graded residue of the zero Higgs field is semisimple (indeed
vanishes and has a zero eigenbasis). -/
theorem zeroHiggs_gradedResidue_hasEigenbasis [FiniteDimensional ℂ V]
    (F : Flag V) (t : ℝ) :
    HasEigenbasis (F.gradedMap (0 : V →ₗ[ℂ] V) F.preserves_zero t) := by
  rw [F.gradedMap_zero t]
  exact hasEigenbasis_zero

end Flag

end Mochizuki
