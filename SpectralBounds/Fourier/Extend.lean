module
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic

/-- Extend the automorphism coefficientwise over a transcendence basis,
then extend across the algebraic closure. -/
theorem extend_complex (L : Type) [Field L] [Algebra L ℂ] (σ : L ≃+* L) :
    ∃ τ : ℂ ≃+* ℂ, ∀ x : L, τ (algebraMap L ℂ x) = algebraMap L ℂ (σ x) := by
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' L ℂ
  let A := Algebra.adjoin L (Set.range v)
  let e : MvPolynomial ι L ≃ₐ[L] A := hv.1.aevalEquiv
  let f := e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv ι σ).trans e.toRingEquiv)
  let : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ f, fun x => ?_⟩
  have hf : f (algebraMap L A x) = algebraMap L A (σ x) := by
    change e (MvPolynomial.map σ (e.symm (algebraMap L A x))) = _
    rw [e.symm.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      ← MvPolynomial.algebraMap_eq, e.commutes]
    rfl
  rw [IsScalarTower.algebraMap_apply L A ℂ x, IsAlgClosure.equivOfEquiv_algebraMap, hf,
    ← IsScalarTower.algebraMap_apply]

end SpectralBounds.Arithmetic
