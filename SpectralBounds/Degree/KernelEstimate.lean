module
public import SpectralBounds.Degree.LogKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.LogKernel
open Real Finset

private theorem cutoff {m A B C : ℝ} (hm : 1000000 ≤ m) (ha : A ≤ 60) (hb : B ≤ 60)
    (h : (0.999999:ℝ)^2 * C^2 ≤ m^2 * (A - log 0.999999) +
      2*m*(B - log (1-0.999999))) : C^2 ≤ m^2 * (A + 0.001) := by
  have h1 : -log 0.999999 ≤ 0.000002 := by
    rw [← log_inv]
    exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h2 : -log (1-0.999999) ≤ 54 := by
    rw [← log_inv, show (1-(0.999999:ℝ))⁻¹ = 10^6 by norm_num, log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have hm' : 0 ≤ m := by linarith
  have h3 : 1000000*m ≤ m^2 := by nlinarith
  linarith only [h,h3,mul_le_mul_of_nonneg_left h1 (sq_nonneg m),
    mul_le_mul_of_nonneg_left (show B - log (1-0.999999) ≤ 114 by linarith) hm',
    mul_le_mul_of_nonneg_left ha (sq_nonneg m),sq_nonneg m]

/-- Bound the second moment about the midpoint using the discriminant
and the second cosine coefficient. -/
theorem midpoint {ι : Type*} (S : Finset ι) (x : ι → ℝ) {I W : ℝ}
    (hw : 4 ≤ W) (hwi : W ≤ I) (hi : I ≤ 60) (hm : 1000000 ≤ S.card)
    (hx : ∀ i ∈ S, x i ∈ Set.Icc 0 W) (inj : Set.InjOn x S)
    (discr : -2*S.card*log I ≤ ∑ i ∈ S, ∑ j ∈ S, log |x i - x j|) :
    ∑ i ∈ S, (x i - W/2)^2 ≤ S.card * (W^2/8 * (1+√(log (W/4) + 0.001))) := by
  let θ := fun i => Real.arccos (2*x i / W - 1)
  have wp : 0 < W := by linarith
  have ht (i) (hi : i ∈ S) : x i = W/2 * (1 + cos (θ i)) := by
    obtain ⟨hl,hu⟩ := hx i hi
    have he : 2*x i/W ≤ 2 := (div_le_iff₀ wp).mpr (by linarith)
    unfold θ
    rw [cos_arccos (by linarith [show 0 ≤ 2*x i/W by positivity]) (by linarith)]
    field_simp
    ring
  have h := cutoff (by exact_mod_cast hm : (1000000:ℝ) ≤ S.card)
    (show log (W/4) ≤ 60 by linarith [log_le_sub_one_of_pos (by positivity : 0 < W/4)])
    (show log I ≤ 60 by linarith [log_le_sub_one_of_pos (by linarith : 0 < I)])
    (energy_sum (by norm_num : 0 < (0.999999:ℝ)) (by norm_num) hw ht inj discr)
  have hl : 0 ≤ log (W/4) := log_nonneg (by linarith)
  have hc : ∑ i ∈ S, cos (2*θ i) ≤ S.card * √(log (W/4) + 0.001) := by
    apply le_trans (le_abs_self _)
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, sq_sqrt (by positivity)]
    exact h
  have eq (i) (hi : i ∈ S) : (x i - W/2)^2 = W^2/8 * (1+cos (2*θ i)) := by
    rw [ht i hi, cos_two_mul]
    ring
  rw [sum_congr rfl eq, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg W)]

end SpectralBounds.Arithmetic.LogKernel
