module
public import SpectralBounds.Spectrum.Interval
public import SpectralBounds.Degree.Exceptional
import Mathlib.Tactic.Linarith

@[expose] public section
namespace SpectralBounds.Arithmetic
open Real Spectral IntermediateField

/-- The large-index theorem with the categorical data and the realization
of the other conjugates as squared spectral values made explicit. -/
theorem large_index_bound {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {N k : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ L]
    {ι J : Type*} [Fintype ι] {I u : ℝ} {x : L}
    (D : TwistData ι N k (I-1))
    (hd : primorial ⌈164/100*I⌉₊ ∣ N) (hi : 60 ≤ I)
    (hx : IsIntegral ℤ x) (hI : algebraMap L ℂ x = I)
    (field : ∀ i, ∃ w : L, w ∈ ℚ⟮x⟯ ∧ algebraMap L ℂ w = (D.w i : ℂ))
    (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    (spectrum : ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x → ∃ t : ℝ,
      algebraMap L ℂ (τ x) = (↑(t^2) : ℂ) ∧
      (2 < |t| → ∃ v, 0 ≤ v ∧ v < u ∧ |t| = 2*cosh v ∧ Nonempty (ProductState J u v k))) :
    (k:ℝ) + 1 < Real.exp (6*I) := by
  apply exceptional_index D hd hi hx hI field
  intro hk τ ht
  obtain ⟨t,hz,hstate⟩ := spectrum τ ht
  have hs : 29 ≤ k := by
    have h := large_length (by linarith : 5 ≤ I) hk
    exact_mod_cast (show (29:ℝ) ≤ k by linarith)
  have hq := lower_parameter (by linarith : 21/4 ≤ I) hu eq
  refine ⟨t^2, ⟨sq_nonneg _, (squared_bound hs hq hstate).trans ?_⟩, hz⟩
  exact add_le_add_right (scaled_interval (by linarith) hu eq hk) _

end SpectralBounds.Arithmetic
