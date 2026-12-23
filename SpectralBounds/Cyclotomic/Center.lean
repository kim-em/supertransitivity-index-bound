module
public import SpectralBounds.Cyclotomic.MeanSquare
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset
open scoped Classical

variable {L : Type*} [Field L] [NumberField L]

def centroid (x : L) : ℝ :=
  (∑ σ : L →ₐ[ℚ] ℂ, (σ x).re) / Fintype.card (L →ₐ[ℚ] ℂ)

def variance (x : L) : ℝ :=
  (∑ σ : L →ₐ[ℚ] ℂ, ‖σ x - centroid x‖^2) / Fintype.card (L →ₐ[ℚ] ℂ)

theorem translate_variance (x : L) (r : ℝ) :
    (∑ σ : L →ₐ[ℚ] ℂ, ‖σ x - r‖^2) / Fintype.card (L →ₐ[ℚ] ℂ) =
      variance x + (centroid x - r)^2 := by
  have h (z : ℂ) : ‖z - r‖^2 = ‖z - centroid x‖^2 + (centroid x - r)^2 +
      (z.re - centroid x) * (2*(centroid x - r)) := by
    simp [Complex.sq_norm, Complex.normSq_sub]
    ring
  have : Nonempty (L →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  have hn : (Fintype.card (L →ₐ[ℚ] ℂ) : ℝ) ≠ 0 := by positivity
  have he : ∑ σ : L →ₐ[ℚ] ℂ, ((σ x).re - centroid x) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, centroid, mul_div_cancel₀ _ hn,
      sub_self]
  simp_rw [h, sum_add_distrib, ← sum_mul, he, zero_mul, add_zero]
  rw [sum_const, card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn]
  rfl

theorem round_bound (x : L) :
    meanSq (x - round (centroid x)) ≤ variance x + 1/4 := by
  have e := translate_variance x (round (centroid x))
  simp only [meanSq, map_sub, map_intCast]
  rw [Complex.ofReal_intCast] at e
  rw [e]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round (centroid x)) 2
  rw [sq_abs] at h
  linarith

end SpectralBounds.Arithmetic
