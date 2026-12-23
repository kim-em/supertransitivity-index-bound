module
public import SpectralBounds.Spectrum.SharpWidth
public import SpectralBounds.Degree.Exceptional
import Mathlib.Tactic.Linarith

@[expose] public section
namespace SpectralBounds.Arithmetic
open Real Spectral IntermediateField

/-- The polynomial loss in the primorial estimate is negligible on the log scale. -/
theorem sharp_index_bound {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {N k : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ L]
    {ι J : Type*} [Fintype ι] {I u : ℝ} {x : L}
    (D : TwistData ι N k (I-1))
    (hd : primorial ⌈164/100*I⌉₊ ∣ N) (hi : 10^8 ≤ I)
    (hx : IsIntegral ℤ x) (hI : algebraMap L ℂ x = I)
    (field : ∀ i, ∃ w : L, w ∈ ℚ⟮x⟯ ∧ algebraMap L ℂ w = (D.w i : ℂ))
    (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    (spectrum : ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x → ∃ t : ℝ,
      algebraMap L ℂ (τ x) = (↑(t^2) : ℂ) ∧
      (2 < |t| → ∃ v, 0 ≤ v ∧ v < u ∧ |t| = 2*cosh v ∧ Nonempty (ProductState J u v k))) :
    exp I ≤ (k:ℝ)+1 → (k:ℝ)+1 ≤ I^8 * primorial (sharpCut I) := by
  intro hk
  have hl : 60 ≤ I := by linarith
  have hs : 29 ≤ k := by
    have h := sharp_length hi hk
    exact_mod_cast (show (29:ℝ) ≤ k by linarith)
  have hq := lower_parameter (by linarith : 21/4 ≤ I) hu eq
  have other (τ : L ≃ₐ[ℚ] L) (ht : τ x ≠ x) :
      ∃ y : ℝ, y ∈ Set.Icc 0 (3+√I) ∧ algebraMap L ℂ (τ x) = y := by
    obtain ⟨t,hz,hstate⟩ := spectrum τ ht
    refine ⟨t^2, ⟨sq_nonneg _, (squared_bound hs hq hstate).trans ?_⟩, hz⟩
    linarith [sharp_interval hi hu eq hk]
  obtain ⟨hw,hcut,hp,hp'⟩ := sharp_scale hi
  have hcut' : 4*((3+√I)^2/4+1/40000+1/4) ≤ sharpCut I := by linarith
  have htest := exceptional_primorial ((primorial_dvd_primorial hp).trans hd)
    hcut' hl hx hI (by positivity) hw other
  have hfour := D.degree L ℚ⟮x⟯ field (by linarith) (by omega)
  have he : 1 ≤ Module.finrank ℚ ℚ⟮x⟯ := by
    by_contra! hzero
    rw [show Module.finrank ℚ ℚ⟮x⟯ = 0 by omega] at hfour
    simp at hfour
    omega
  apply sharp_fourier hi (by exact_mod_cast he : (1:ℝ) ≤ Module.finrank ℚ ℚ⟮x⟯) _ _
    (add_le_add hfour le_rfl)
  · exact htest.elim (small_degree hl) (fun h => degree_large hl h le_rfl hp')
  · rcases htest with h|h
    · exact h.trans (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast (show 1 ≤ primorial (sharpCut I) from primorial_pos _)))
    · exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
