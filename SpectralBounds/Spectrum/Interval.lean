module
public import SpectralBounds.Spectrum.Simples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace SpectralBounds.Spectral
open Real

variable {I u : ℝ} {k : ℕ}

theorem lower_parameter (hi : 21/4 ≤ I) (hu : 0 ≤ u) (eq : 2*cosh u = √I) :
    17/10 ≤ exp u := by
  have h1 : 1 ≤ exp u := one_le_exp_iff.mpr hu
  by_contra! h
  rw [cosh_eq, exp_neg] at eq
  have h' : √I ≤ 17/10 + 10/17 := by
    rw [← eq]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h.le)]
  nlinarith [sq_sqrt (show 0 ≤ I by linarith), sqrt_nonneg I]

theorem large_length (hi : 5 ≤ I) (hk : exp (6*I) ≤ (k:ℝ)+1) :
    160000*I ≤ k := by
  have e : 2*I ≤ exp I := by
    have h := add_one_le_exp (I/2)
    rw [show I = I/2 + I/2 by ring, exp_add]
    nlinarith [sq_nonneg (I/2-1)]
  have a := pow_le_pow_left₀ (by linarith : 0 ≤ 2*I) e 6
  rw [← exp_natCast_mul] at a
  norm_num at a
  have b := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) hi 5) (by linarith : 0 ≤ I)
  linarith only [b,a,hk,hi]

theorem scaled_interval (hi : 21/4 ≤ I) (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    (hk : exp (6*I) ≤ (k:ℝ)+1) :
    2*cosh ((1+28/(k:ℝ))*u) ≤ 1.0001*√I := by
  have len := large_length (by linarith : 5 ≤ I) hk
  have hk' : 0 < (k:ℝ) := by linarith
  have hq : exp u ≤ √I := by
    rw [← eq,cosh_eq]
    linarith [exp_pos (-u)]
  have h2 := pow_le_pow_left₀ (exp_pos u).le hq 2
  rw [sq_sqrt (by linarith), ← exp_natCast_mul] at h2
  norm_num at h2
  let δ := 28/(k:ℝ)*u
  have hd : δ ≤ 1/11000 := by
    unfold δ
    rw [div_mul_eq_mul_div, div_le_iff₀ hk']
    linarith [add_one_le_exp (2*u)]
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hb : exp δ ≤ 1.0001 := by
    rw [show exp δ = 1 / exp (-δ) by rw [exp_neg, one_div, inv_inv]]
    rw [div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (-δ)]
  have h := exp_le_exp.mpr (show -(u+δ) ≤ -u+δ by linarith)
  rw [exp_add] at h
  calc
    _ = 2*cosh (u+δ) := by unfold δ; ring_nf
    _ ≤ 2*cosh u * exp δ := by rw [cosh_eq, cosh_eq, exp_add]; linarith
    _ ≤ _ := by rw [eq, mul_comm]; exact mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)

end SpectralBounds.Spectral
