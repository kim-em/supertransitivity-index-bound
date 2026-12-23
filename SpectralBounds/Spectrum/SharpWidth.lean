module
public import SpectralBounds.Spectrum.Interval
public import SpectralBounds.Index.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A shrinking relative error in the spectral interval for long strings. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Real

def sharpCut (I : ℝ) := ⌈I + 7 * √I⌉₊

variable {I u : ℝ} {k : ℕ}

theorem sharp_length (hi : 10^8 ≤ I) (hk : exp I ≤ (k:ℝ)+1) : 160000*I ≤ k := by
  have h := exp_half (by linarith : 60 ≤ I)
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 40*I) h.le 2
  rw [← exp_natCast_mul, show (↑(2:ℕ):ℝ)*(I/2) = I by norm_num; ring] at hp
  nlinarith

theorem sharp_interval (hi : 10^8 ≤ I) (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    (hk : exp I ≤ (k:ℝ)+1) :
    2*cosh ((1+28/(k:ℝ))*u) ≤ 1+√I := by
  have len := sharp_length hi hk
  have hk' : 0 < (k:ℝ) := by linarith
  have hq : exp u ≤ √I := by
    rw [← eq,cosh_eq]
    linarith [exp_pos (-u)]
  have hs := sq_sqrt (by linarith : 0 ≤ I)
  have hu' := (add_one_le_exp u).trans hq
  let δ := 28/(k:ℝ)*u
  have hd : δ * (1+√I) ≤ 1 := by
    unfold δ
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hk']
    nlinarith [mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ 1+√I)]
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have h := exp_le_exp.mpr (show -(u+δ) ≤ -u+δ by linarith)
  rw [exp_add] at h
  calc
    _ = 2*cosh (u+δ) := by unfold δ; ring_nf
    _ ≤ 2*cosh u * exp δ := by rw [cosh_eq,cosh_eq,exp_add]; linarith
    _ ≤ _ := by
      rw [eq, ← neg_neg δ, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-δ)) (by positivity : 0 ≤ 1+√I)]

theorem sharp_scale (hi : 10^8 ≤ I) :
    3+√I ≤ 2+1.0001*√I ∧ (3+√I)^2 + 2 ≤ sharpCut I ∧
    sharpCut I ≤ ⌈164/100*I⌉₊ ∧ (sharpCut I:ℝ) ≤ 1+164/100*I := by
  have hs := sq_sqrt (by linarith : 0 ≤ I)
  have h : 10000 ≤ √I := by nlinarith [sqrt_nonneg I]
  have h' : I + 7 * √I ≤ 164/100*I := by nlinarith
  refine ⟨by linarith, ?_, Nat.ceil_mono h', ?_⟩
  · unfold sharpCut
    nlinarith [Nat.le_ceil (I + 7*√I)]
  · unfold sharpCut
    linarith [Nat.ceil_lt_add_one (show 0 ≤ I + 7*√I by linarith)]

theorem sharp_fourier {E n : ℝ} (hi : 10^8 ≤ I) (he : 1 ≤ E) (upper : E ≤ exp (3*I))
    (sharp : E ≤ 40000 * I^2 * primorial (sharpCut I))
    (fourier : n ≤ 576*E*(I-1)^2*log (32*E*(I-1))^2 + 1) :
    n ≤ I^8 * primorial (sharpCut I) := by
  have hi' : 0 < I := by linarith
  have hh := exp_half (by linarith : 60 ≤ I)
  have h0 : 1 ≤ 32*E*(I-1) := by nlinarith
  have h1 : log (32*E*(I-1)) ≤ 4*I := by
    apply (log_le_iff_le_exp (by linarith : 0 < 32*E*(I-1))).mpr
    calc
      _ = E * (32*(I-1)) := by ring
      _ ≤ exp (3*I) * exp (I/2) := mul_le_mul upper (by linarith) (by linarith) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  let B : ℝ := primorial (sharpCut I)
  have hb : 1 ≤ B := by unfold B; exact_mod_cast (show 1 ≤ primorial (sharpCut I) from primorial_pos _)
  have hb' : 1 ≤ I^6*B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hb
  have h2 := log_nonneg h0
  have h3 : 0 ≤ I-1 := by linarith
  have h4 : 0 ≤ E := by linarith
  calc
    _ ≤ _ := fourier
    _ ≤ 576 * (40000 * I^2 * B) * I^2 * (4*I)^2 + I^6*B := by
      have hs : E ≤ 40000 * I^2 * B := sharp
      gcongr; linarith
    _ = 368640001 * (I^6 * B) := by ring
    _ ≤ I^2 * (I^6 * B) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    _ = I^8 * B := by ring
