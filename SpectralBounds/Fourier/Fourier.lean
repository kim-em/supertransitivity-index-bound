module
public import SpectralBounds.Index.Large
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Last step of the orbit argument. A is the modulus of the orbit average
on atoms left after deleting the identity, the near arc and the high orders. -/
@[expose] public section
namespace SpectralBounds.Arithmetic
open Real
variable {ι : Type*} {k d E : ℝ}

theorem fourier_bound (hd : 1 ≤ d) (he : 1 ≤ E) (hk : 0 < k)
    (S : Finset ι) (w A : ι → ℝ) (pos : ∀ i ∈ S, 0 ≤ w i)
    (total : ∑ i ∈ S, w i ≤ d)
    (atom : ∀ i ∈ S, w i ≤ 6*d/k)
    (cancel : 1/2 ≤ ∑ i ∈ S, w i * A i)
    (f3 : ∑ i ∈ S, A i^2 ≤ 3/2*E*(2+log ((16*E*d)^4))^2) :
    k ≤ 576*E*d^2*log (32*E*d)^2 := by
  have hd' : 0 < d := by linarith
  have he' : 0 < E := by linarith
  have mass : ∑ i ∈ S, w i^2 ≤ (6*d/k)*d := by
    calc
      _ ≤ ∑ i ∈ S, (6*d/k)*w i := Finset.sum_le_sum fun i hi => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (atom i hi) (pos i hi)
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  have h1 : 1 ≤ 16*E*d := by nlinarith
  have h2 : 2+log ((16*E*d)^4) ≤ 4*log (32*E*d) := by
    rw [log_pow, show 32*E*d = 2*(16*E*d) by ring, log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : 16*E*d ≠ 0)]
    norm_num
    linarith only [log_two_gt_d9]
  have h3 : 0 ≤ 2+log ((16*E*d)^4) := by
    linarith [log_nonneg (one_le_pow₀ (n := 4) h1)]
  have t : (1/2:ℝ)^2 ≤ (6*d/k)*d * (3/2*E*(4*log (32*E*d))^2) := by
    apply le_trans (pow_le_pow_left₀ (by norm_num) cancel 2)
    apply le_trans (Finset.sum_mul_sq_le_sq_mul_sq S w A)
    exact mul_le_mul mass (f3.trans (by gcongr))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  generalize log (32*E*d) = x at t ⊢
  field_simp at t
  linarith only [t]

theorem small_k (hd : 1 ≤ d) (he : 1 ≤ E)
    (h : k ≤ 256*E*d*log (256*E*d)) : k ≤ 576*E*d^2*log (32*E*d)^2 := by
  have hd' : 0 < d := by linarith
  have he' : 0 < E := by linarith
  have a : 1 ≤ log (32*E*d) := by
    have b := log_le_log (by norm_num : (0:ℝ) < 2^5) (show (2:ℝ)^5 ≤ 32*E*d by nlinarith)
    rw [log_pow] at b
    norm_num at b
    linarith [log_two_gt_d9]
  have b : log (256*E*d) ≤ 2*log (32*E*d) := by
    rw [show 256*E*d = 2^3*(32*E*d) by ring,log_mul (by norm_num : (2:ℝ)^3 ≠ 0) (by positivity : 32*E*d ≠ 0),log_pow]
    norm_num
    have t := log_le_log (by norm_num : (0:ℝ) < 2^3) (show (2:ℝ)^3 ≤ 32*E*d by nlinarith)
    rw [log_pow] at t
    norm_num at t
    linarith only [t]
  have c : d ≤ d^2 := by nlinarith
  have l : 0 ≤ log (32*E*d) := by linarith
  have u : log (32*E*d) ≤ log (32*E*d)^2 := by nlinarith
  calc
    _ ≤ _ := h
    _ ≤ 256*E*d*(2*log (32*E*d)) := by gcongr
    _ = 512*E*d*log (32*E*d) := by ring
    _ ≤ _ := by gcongr; norm_num

end SpectralBounds.Arithmetic
