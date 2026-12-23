module
public import SpectralBounds.Index.Index
public import SpectralBounds.Index.Asymptotic
import Mathlib.Tactic.Linarith

/-! Finite-depth conclusions with the subfactor inputs separated out. -/
@[expose] public section
namespace SpectralBounds.Arithmetic
open Real Filter Spectral IntermediateField

/-- Inputs for a finite first discrepancy at level k+1. The small-index
classification excludes long strings below 21/4. The remaining data are
needed only for a long string. -/
structure FiniteDepth (I : ℝ) (k : ℕ) : Prop where
  classification : 29 ≤ k → 21/4 ≤ I
  data : 29 ≤ k →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra L ℂ)
      (N : ℕ) (_ : NeZero N) (_ : IsCyclotomicExtension {N} ℚ L)
      (ι J : Type) (_ : Fintype ι) (u : ℝ) (x : L) (D : TwistData ι N k (I-1)),
      (if I ≤ 60 then 2 * primorial 96 else primorial ⌈164/100*I⌉₊) ∣ N ∧
      IsIntegral ℤ x ∧ algebraMap L ℂ x = I ∧
      (∀ i, ∃ w : L, w ∈ ℚ⟮x⟯ ∧ algebraMap L ℂ w = (D.w i : ℂ)) ∧
      0 ≤ u ∧ 2*cosh u = √I ∧
      ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x → ∃ t : ℝ,
        algebraMap L ℂ (τ x) = (↑(t^2) : ℂ) ∧
        (2 < |t| → ∃ v, 0 ≤ v ∧ v < u ∧ |t| = 2*cosh v ∧ Nonempty (ProductState J u v k))

theorem FiniteDepth.uniform {I : ℝ} {k : ℕ} (h : FiniteDepth I k) (hi : 4 < I) :
    (k:ℝ)+1 < exp (6*I) := by
  by_cases hk : 29 ≤ k
  · obtain ⟨L,_,_,_,N,_,_,ι,J,_,u,x,D,hd,hx,hI,field,hu,eq,spectrum⟩ := h.data hk
    exact index_bound D hd (h.classification hk) hx hI field hu eq spectrum
  · have hk' : (k:ℝ) < 29 := by exact_mod_cast (lt_of_not_ge hk)
    have ht := Table.exp_bound 4
    norm_num at ht
    exact lt_of_lt_of_le (by linarith : (k:ℝ)+1 < exp 4) (exp_le_exp.mpr (by linarith))

/-- One threshold works for every field, graph, and length. -/
theorem FiniteDepth.asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I : ℝ in atTop, ∀ k : ℕ, FiniteDepth I k → log ((k:ℝ)+1) ≤ (1+ε)*I := by
  filter_upwards [sharp_eventually hε, eventually_ge_atTop (10^8:ℝ)] with I he hi
  intro k h
  apply he _ (by positivity)
  intro hk
  have hs : 29 ≤ k := by
    exact_mod_cast (show (29:ℝ) ≤ k by linarith [sharp_length hi hk])
  obtain ⟨L,_,_,_,N,_,_,ι,J,_,u,x,D,hd,hx,hI,field,hu,eq,spectrum⟩ := h.data hs
  rw [ite_eq_right (by linarith : ¬ I ≤ 60)] at hd
  exact sharp_index_bound D hd hi hx hI field hu eq spectrum hk
