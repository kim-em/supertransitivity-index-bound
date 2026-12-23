module
public import SpectralBounds.Cyclotomic.Gram
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The large-index endgame. The slack in the exponent allows the use
of the weaker estimate E ≤ exp (3 I). -/
@[expose] public section
namespace SpectralBounds.Arithmetic
open Real
variable {I E b N P Y n : ℝ}

theorem orbit_size (hi : 0 < I) (hb : 0 < b) (hn : 0 < N) (hp : 2*N ≤ P)
    (hN : N ≤ 82/100*I) (hy : 2*I ≤ Y^2)
    (test : (1-(N-1)/P)/N - 1/Y^2 ≤ 1/b) : b < 10*I := by
  have hp' : 0 < P := by linarith
  have t : 1/2 ≤ 1-(N-1)/P := by
    have : (N-1)/P ≤ 1/2 := (div_le_iff₀ hp').mpr (by linarith)
    linarith
  have u : (60/100)/I < (1-(N-1)/P)/N := by
    rw [div_lt_div_iff₀ hi hn]
    linarith only [hN,hi,mul_le_mul_of_nonneg_right t hi.le]
  have v : 1/Y^2 ≤ (50/100)/I := by
    rw [div_le_div_iff₀ (by linarith : 0 < Y^2) hi]
    linarith
  have w : (1/10)/I < 1/b := by
    rw [div_eq_mul_inv (60/100)] at u
    rw [div_eq_mul_inv (50/100)] at v
    rw [div_eq_mul_inv (1/10)]
    linarith only [u,v,test]
  rw [div_lt_div_iff₀ hi hb] at w
  linarith

theorem exp_half (hi : 60 ≤ I) : 40*I < exp (I/2) := by
  have hi' : 0 < I := by linarith
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hi 3) hi'.le
  have h : I/8 ≤ exp (I/8) := by linarith [add_one_le_exp (I/8)]
  calc
    _ < (I/8)^4 := by linarith only [a,hi']
    _ ≤ exp (I/8)^4 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by rw [← exp_natCast_mul]; norm_num; ring_nf

theorem degree_large {p : ℕ} (hi : 60 ≤ I) (hE : E ≤ b * primorial p)
    (hb : b ≤ 10*I) (hp : (p:ℝ) ≤ 1 + 164/100*I) : E ≤ exp (3*I) := by
  have hi' : 0 < I := by linarith
  have h4 : log 4 ≤ 14/10 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have a : (primorial p:ℝ) ≤ (4:ℝ)^p := by exact_mod_cast primorial_le_four_pow p
  calc
    _ ≤ b * primorial p := hE
    _ ≤ exp (I/2) * (4:ℝ)^p := mul_le_mul (by linarith [exp_half hi]) a
        (by positivity) (exp_pos _).le
    _ = exp (I/2+p*log 4) := by rw [exp_add,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<4)]
    _ ≤ _ := exp_le_exp.mpr (by
      linarith only [hi,hp,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) p)])

theorem index_large (hi : 60 ≤ I) (he : 1 ≤ E) (upper : E ≤ exp (3*I))
    (fourier : n ≤ 1 + 576*E*(I-1)^2*log (32*E*(I-1))^2) :
    n < exp (6*I) := by
  have hi' : 0 < I := by linarith
  have hh := exp_half hi
  have h0 : 1 ≤ 32*E*(I-1) := by nlinarith
  have h1 : log (32*E*(I-1)) ≤ 4*I := by
    apply (log_le_iff_le_exp (by linarith : 0 < 32*E*(I-1))).mpr
    calc
      _ = E * (32*(I-1)) := by ring
      _ ≤ exp (3*I) * exp (I/2) := mul_le_mul upper (by linarith) (by linarith) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have h2 : 1+576*I^2*(4*I)^2 < exp (3*I) := by
    have a := pow_le_pow_left₀ (by norm_num) hi 4
    calc
      _ < (40*I)^4 := by linarith only [a]
      _ ≤ exp (I/2)^4 := pow_le_pow_left₀ (by positivity) hh.le _
      _ ≤ _ := by rw [← exp_natCast_mul]; apply exp_le_exp.mpr; norm_num; linarith
  have h3 := log_nonneg h0
  calc
    _ ≤ _ := fourier
    _ ≤ exp (3*I) + 576*exp (3*I)*I^2*(4*I)^2 := by
      have h4 : 1 ≤ exp (3*I) := he.trans upper
      have h5 : 0 ≤ I-1 := by linarith
      have h6 : 0 ≤ E := by linarith
      gcongr; linarith
    _ = exp (3*I) * (1+576*I^2*(4*I)^2) := by ring
    _ < exp (3*I) * exp (3*I) := mul_lt_mul_of_pos_left h2 (exp_pos _)
    _ = _ := by rw [← exp_add]; ring_nf

end SpectralBounds.Arithmetic
