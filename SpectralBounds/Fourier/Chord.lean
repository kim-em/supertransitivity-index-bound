module
public import SpectralBounds.Fourier.Shells
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Real

def turns (z : ℂ) : ℝ := |z.arg| / (2*π)

theorem chord {z : ℂ} (hz : ‖z‖ = 1) : 4*turns z ≤ ‖z-1‖ := by
  have e : Complex.exp (Complex.I * z.arg) = z := by
    rw [mul_comm]
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  have h : |z.arg/2| ≤ π/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [Complex.abs_arg_le_pi z]
  have b := mul_abs_le_abs_sin h
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at b
  conv_rhs => rw [← e,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold turns
  convert mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2) using 1
  ring

end SpectralBounds.Arithmetic
