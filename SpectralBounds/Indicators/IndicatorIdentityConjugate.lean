module
public import SpectralBounds.Indicators.TwistOrder
public import SpectralBounds.Indicators.IndicatorIdentity
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Separable

/-! Finite-order rotation and twist have conjugate traces on inversion. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.IndicatorIdentity
open CategoryTheory CategoryTheory.Center MonoidalCategory TauCeti Finset
open scoped Classical ComplexConjugate Polynomial

theorem trace_inv_conj {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (f : M ≃ₗ[ℂ] M) {n : ℕ} (hn : 0 < n) (hf : f.toLinearMap ^ n = 1) :
    LinearMap.trace ℂ M f.symm.toLinearMap = conj (LinearMap.trace ℂ M f.toLinearMap) := by
  let L : Module.End ℂ M := f.toLinearMap
  let p := (Polynomial.X ^ n - 1 : ℂ[X])
  have hp : p.Separable :=
    Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hn.ne')
  have hs : L.IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree (by simp [p,L,hf])
  let S : Set M := {v | ∃ a : ℂ, L v = a • v}
  have hsp : ⊤ ≤ Submodule.span ℂ S := by
    rw [← hs.iSup_eigenspace_eq_top]
    exact iSup_le fun a v hv => Submodule.subset_span ⟨a, Module.End.mem_eigenspace_iff.mp hv⟩
  let b := Module.Basis.ofSpan hsp
  let := FiniteDimensional.fintypeBasisIndex b
  have he (i : _) : ∃ a : ℂ, L (b i) = a • b i :=
    Module.Basis.ofSpan_subset hsp ⟨i,rfl⟩
  choose a ha using he
  rw [LinearMap.trace_eq_matrix_trace _ b, LinearMap.trace_eq_matrix_trace _ b, Matrix.trace,
    Matrix.trace, map_sum]
  apply sum_congr rfl
  intro i _
  have hne : b i ≠ 0 := b.ne_zero i
  have hnth : (a i)^n = 1 := by
    have ht : b i ∈ L.eigenspace (a i) := Module.End.mem_eigenspace_iff.mpr (ha i)
    have hv : L.HasEigenvector (a i) (b i) := ⟨ht,hne⟩
    have htp := hv.pow_apply n
    rw [show L ^ n = 1 from hf, one_apply_eq_self] at htp
    exact (smul_left_injective ℂ hne) (htp.symm.trans (one_smul _ _).symm)
  have hnz : a i ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hnth
    exact zero_ne_one hnth
  have he' : f.symm (b i) = (a i)⁻¹ • b i := by
    apply f.injective
    rw [f.apply_symm_apply, map_smul]
    change b i = _ • L (b i)
    rw [ha, smul_smul, inv_mul_cancel₀ hnz, one_smul]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap]
  change b.repr (f.symm (b i)) i = conj (b.repr (L (b i)) i)
  rw [he', ha, map_smul, map_smul, smul_apply, smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hnth hn.ne')

end SpectralBounds.Arithmetic.IndicatorIdentity
