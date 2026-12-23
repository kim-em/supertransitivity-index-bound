module
public import SpectralBounds.Indicators.CenterWeights
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! At a common period of the central twists the indicator equals
the full mass. The rotation at that period has cyclotomic trace. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open IntermediateField Real TauCeti
variable {m : ℕ} [NeZero m] {I : ℝ} {G : Generator I}

def periodField (m : ℕ) : IntermediateField ℚ ℂ :=
  ℚ⟮Complex.exp (2 * π * Complex.I / m)⟯

instance periodField_cyclotomic : IsCyclotomicExtension {m} ℚ (periodField m) :=
  (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ ℂ _
    (Complex.isPrimitiveRoot_exp m (NeZero.ne _))).mpr rfl

theorem periodic_trace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (hf : f ^ m = 1) :
    LinearMap.trace ℂ V f ∈ periodField m := by
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply IntermediateField.multiset_sum_mem
  intro z hz
  have h := (Module.End.hasEigenvalue_iff_isRoot_charpoly f z).mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic f).ne_zero).mp hz)
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  have e : z ^ m = 1 := by
    apply smul_left_injective ℂ hv.2
    change z ^ m • v = (1 : ℂ) • v
    rw [← hv.pow_apply,hf,one_apply_eq_self,one_smul]
  obtain ⟨j,_,rfl⟩ := (Complex.isPrimitiveRoot_exp m (NeZero.ne _)).eq_pow_of_pow_eq_one e
  exact pow_mem (mem_adjoin_simple_self _ _) j

theorem CenterData.cyclotomic (C : CenterData G m)
    (h : moment G m = frobeniusSchurIndicator ℂ G.X.repr ⟨m,NeZero.pos _⟩) :
    (I : ℂ) ∈ periodField m := by
  have mass : moment G m = ((I-1 : ℝ) : ℂ) := by
    simp only [moment,C _,mul_one,← Complex.ofReal_sum,total]
  have t : frobeniusSchurIndicator ℂ G.X.repr ⟨m,NeZero.pos _⟩ ∈ periodField m := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      change frobeniusSchurIndicator ℂ G.X.repr n.succPNat ∈ periodField (n+1)
      rw [frobeniusSchurIndicator_succPNat]
      exact periodic_trace _ (frobeniusSchurEnd_pow_eq_one ℂ G.X.repr n)
  rw [← h,mass] at t
  simpa using (periodField m).add_mem t ((periodField m).one_mem)

end SpectralBounds.Arithmetic
