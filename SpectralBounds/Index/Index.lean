module
public import SpectralBounds.Index.LargeIndex
public import SpectralBounds.Index.CompactIndex
import Mathlib.Tactic.Linarith

@[expose] public section
namespace SpectralBounds.Arithmetic
open Real Spectral IntermediateField

/-- The index theorem above the small-index classification range with the categorical data and the realization
of the other conjugates as squared spectral values made explicit. -/
theorem index_bound {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {N k : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ L]
    {ι J : Type*} [Fintype ι] {I u : ℝ} {x : L}
    (D : TwistData ι N k (I-1))
    (hd : (if I ≤ 60 then 2 * primorial 96 else primorial ⌈164/100*I⌉₊) ∣ N)
    (hi : 21/4 ≤ I)
    (hx : IsIntegral ℤ x) (hI : algebraMap L ℂ x = I)
    (field : ∀ i, ∃ w : L, w ∈ ℚ⟮x⟯ ∧ algebraMap L ℂ w = (D.w i : ℂ))
    (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    (spectrum : ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x → ∃ t : ℝ,
      algebraMap L ℂ (τ x) = (↑(t^2) : ℂ) ∧
      (2 < |t| → ∃ v, 0 ≤ v ∧ v < u ∧ |t| = 2*cosh v ∧ Nonempty (ProductState J u v k))) :
    (k:ℝ) + 1 < Real.exp (6*I) := by
  split at hd
  · rename_i h
    apply compact_index D hd hi h hx hI field
    intro hk τ ht
    obtain ⟨t,hz,hstate⟩ := spectrum τ ht
    have hs : 29 ≤ k := by
      have h := large_length (by linarith : 5 ≤ I) hk
      exact_mod_cast (show (29:ℝ) ≤ k by linarith)
    have hq := lower_parameter hi hu eq
    refine ⟨t^2, ⟨sq_nonneg _, (squared_bound hs hq hstate).trans ?_⟩, hz⟩
    exact add_le_add_right (scaled_interval hi hu eq hk) _
  · rename_i h
    exact large_index_bound D hd (by linarith) hx hI field hu eq spectrum

end SpectralBounds.Arithmetic
