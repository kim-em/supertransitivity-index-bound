module
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Regularized logarithmic energy on an interval. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.LogKernel
open Real Finset
variable {z W : ℝ}

def chord (z t : ℝ) := ‖1 - (z : ℂ) * Complex.exp (t * Complex.I)‖

def energy (z a b : ℝ) := -log (chord z (a+b)) + -log (chord z (a-b))

theorem series (hz : 0 < z) (hz' : z < 1) (t : ℝ) :
    HasSum (fun n : ℕ => z ^ n * cos (n*t) / n) (-log (chord z t)) := by
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log
    (show ‖(z : ℂ) * Complex.exp (t * Complex.I)‖ < 1 by
      simpa [Complex.norm_real, abs_of_pos hz] using hz'))
  simp only [Complex.div_natCast_re] at h
  simpa only [chord, Complex.neg_re, Complex.log_re,
    mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Complex.exp_natCast_mul,
    ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re] using h

theorem pair_series (hz : 0 < z) (hz' : z < 1) (a b : ℝ) :
    HasSum (fun n : ℕ => 2*z^n/n * cos (n*a) * cos (n*b)) (energy z a b) := by
  unfold energy
  convert (series hz hz' (a+b)).add (series hz hz' (a-b)) using 1
  ext n
  simp only [mul_add, mul_sub, cos_add, cos_sub]
  ring

theorem second_mode {ι : Type*} (S : Finset ι) (θ : ι → ℝ)
    (hz : 0 < z) (hz' : z < 1) :
    z^2 * (∑ i ∈ S, cos (2*θ i))^2 ≤ ∑ i ∈ S, ∑ j ∈ S, energy z (θ i) (θ j) := by
  have h : HasSum (fun n : ℕ => 2*z^n/n * (∑ i ∈ S, cos (n*θ i))^2)
      (∑ i ∈ S, ∑ j ∈ S, energy z (θ i) (θ j)) := by
    have e (i : ι) : HasSum (fun n : ℕ => ∑ j ∈ S, 2*z^n/n * cos (n*θ i) * cos (n*θ j))
        (∑ j ∈ S, energy z (θ i) (θ j)) :=
      hasSum_sum (fun j _ => pair_series hz hz' (θ i) (θ j))
    have f := hasSum_sum (s := S) (fun i _ => e i)
    simpa only [← mul_sum, ← sum_mul, mul_assoc, sq] using f
  rw [← h.tsum_eq]
  simpa using h.summable.le_tsum 2 (fun _ _ => by positivity)

theorem chord_sq (z t : ℝ) :
    chord z t ^ 2 = (1-z)^2 + 2*z*(1-cos t) := by
  unfold chord
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, one_mul, Complex.conj_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

theorem chord_lower (hz : 0 < z) (hz' : z < 1) (t : ℝ) : 1-z ≤ chord z t := by
  have h := mul_nonneg (show 0 ≤ 2*z by positivity) (sub_nonneg.mpr (cos_le_one t))
  have hc : 0 ≤ chord z t := norm_nonneg _
  nlinarith [chord_sq z t]

theorem chord_pair (hz : 0 < z) (a b : ℝ) :
    2*z*|cos a - cos b| ≤ chord z (a+b) * chord z (a-b) := by
  have hn (t : ℝ) : 0 ≤ chord z t := norm_nonneg _
  apply (sq_le_sq₀ (by positivity) (mul_nonneg (hn _) (hn _))).mp
  rw [mul_pow, sq_abs, mul_pow (chord _ _), chord_sq, chord_sq]
  apply le_trans _ (mul_le_mul (le_add_of_nonneg_left (sq_nonneg _))
    (le_add_of_nonneg_left (sq_nonneg _)) (mul_nonneg (by positivity)
      (sub_nonneg.mpr (cos_le_one _))) (by nlinarith [chord_sq z (a+b)]))
  rw [cos_add, cos_sub]
  have h (t : ℝ) : sin t ^ 2 = 1 - cos t ^ 2 := by linarith [sin_sq_add_cos_sq t]
  apply le_of_eq
  ring_nf
  rw [h a, h b]
  ring

theorem energy_le {a b x y : ℝ} (hz : 0 < z) (hz' : z < 1) (hw : 4 ≤ W)
    (hx : x = W/2 * (1 + cos a)) (hy : y = W/2 * (1 + cos b)) :
    energy z a b ≤ log (W/4) - log z - log |x-y| +
      (if x = y then -2 * log (1-z) else 0) := by
  have hp : 0 < 1-z := by linarith
  have hc (t : ℝ) := hp.trans_le (chord_lower hz hz' t)
  have hw' : 0 < W/4 := by linarith
  unfold energy
  by_cases he : x = y
  · rw [ite_eq_left he, he, sub_self, abs_zero, log_zero]
    have h (t : ℝ) := log_le_log hp (chord_lower hz hz' t)
    linarith [h (a+b), h (a-b), log_nonpos hz.le hz'.le, log_nonneg (show 1 ≤ W/4 by linarith)]
  rw [ite_eq_right he, add_zero]
  have h : z * |x-y| ≤ W/4 * (chord z (a+b) * chord z (a-b)) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (chord_pair hz a b) hw'.le)
    rw [hx, hy, show W/2*(1+cos a) - W/2*(1+cos b) = W/2*(cos a - cos b) by ring,
      abs_mul, abs_of_pos (by linarith : 0 < W/2)]
    ring
  have hn := abs_pos.mpr (sub_ne_zero.mpr he)
  have hl := log_le_log (mul_pos hz hn) h
  rw [log_mul hz.ne' hn.ne', log_mul hw'.ne' (mul_pos (hc _) (hc _)).ne',
    log_mul (hc _).ne' (hc _).ne'] at hl
  linarith

variable {ι : Type*} {S : Finset ι} {x θ : ι → ℝ} {I : ℝ}

theorem energy_sum (hz : 0 < z) (hz' : z < 1) (hw : 4 ≤ W)
    (hx : ∀ i ∈ S, x i = W/2 * (1 + cos (θ i))) (inj : Set.InjOn x S)
    (discr : -2*S.card*log I ≤ ∑ i ∈ S, ∑ j ∈ S, log |x i - x j|) :
    z^2 * (∑ i ∈ S, cos (2*θ i))^2 ≤
      (S.card:ℝ)^2 * (log (W/4) - log z) + 2*S.card*(log I - log (1-z)) := by
  have row (i) (hi : i ∈ S) :
      ∑ j ∈ S, energy z (θ i) (θ j) ≤
        S.card * (log (W/4) - log z) - (∑ j ∈ S, log |x i - x j|) + -2*log (1-z) := by
    have h := sum_le_sum (s := S) fun j hj => energy_le hz hz' hw (hx i hi) (hx j hj)
    have hd : (∑ j ∈ S, if x i = x j then -2*log (1-z) else 0) = -2*log (1-z) := by
      rw [sum_eq_single_of_mem i hi (fun j hj hji =>
        ite_eq_right (fun he => hji (inj hj hi he.symm))), ite_eq_left rfl]
    rwa [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hd] at h
  have h := sum_le_sum row
  rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  linarith only [h, second_mode S θ hz hz', discr]

end SpectralBounds.Arithmetic.LogKernel
