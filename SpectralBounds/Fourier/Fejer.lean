module
public import SpectralBounds.Fourier.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! The constant test polynomial gives concentration. Projecting a
geometric sum away from its mean bounds individual atoms. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Complex
open scoped ComplexConjugate

namespace Indicator
variable {k : ℕ} {d : ℝ} (μ : Indicator k d)

theorem kernel_lower (hd : 3 ≤ d) :
    (k:ℝ)^2 ≤ ∑ z ∈ μ.S, μ.w z * ‖kernel k z‖^2 := by
  let c := fun _ : ℕ => (1:ℂ)
  have h (z : ℂ) : kernel k z = eval k c z := by simp [kernel,eval,c]
  simp_rw [h]
  rw [μ.square_sum]
  calc
    _ = ∑ _i ∈ range k, (k:ℝ) := by simp [sq]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      rw [μ.row_formula c (mem_range.mp hi)]
      have b := (Complex.re_le_norm _).trans (neighbours_bound (k := k) c i
        (show (0:ℝ) ≤ 1 by norm_num) (fun _ => by simp [c]))
      simp [c] at b ⊢
      have : ((neighbours k i).card:ℝ) ≤ 2 := by exact_mod_cast b
      linarith

theorem projected_upper (hd : 3 ≤ d) (c : ℕ → ℂ)
    (zero : ∑ i ∈ range k, c i = 0) (small : ∀ i, ‖c i‖ ≤ 3/2) :
    (∑ z ∈ μ.S, μ.w z * ‖eval k c z‖^2) ≤ k * (9/4 * (d+1)) := by
  rw [μ.square_sum]
  have h0 : 0 ≤ d - 1 := by linarith
  have m : ‖(d:ℂ)-1‖ = d-1 := by
    rw [← Complex.ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
  calc
    _ ≤ ∑ _i ∈ range k, 9/4 * (d+1) := by
      refine sum_le_sum fun i hi => ?_
      apply (Complex.re_le_norm _).trans
      rw [norm_mul,norm_conj,μ.row_formula c (mem_range.mp hi),zero,zero_add]
      apply le_trans (mul_le_mul (small i) (norm_sub_le _ _) (norm_nonneg _) (by norm_num))
      rw [norm_mul,m]
      linarith only [neighbours_bound (k := k) c i (by norm_num) small,
        mul_le_mul_of_nonneg_right (small i) h0]
    _ = _ := by simp

def project (k : ℕ) (z : ℂ) (i : ℕ) := conj (z^i) - conj (kernel k z) / k

theorem project_zero (hk : 0 < k) (z : ℂ) : ∑ i ∈ range k, project k z i = 0 := by
  unfold project kernel
  rw [sum_sub_distrib,← map_sum,sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
  exact sub_self _

theorem project_small {z : ℂ} (hk : 0 < k) (hz : ‖z‖ = 1)
    (far : ‖kernel k z‖ ≤ k/2) (i : ℕ) : ‖project k z i‖ ≤ 3/2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_conj,norm_pow,hz,one_pow,norm_div,norm_conj,Complex.norm_natCast]
  have := (div_le_iff₀ (by positivity : 0 < (k:ℝ))).mpr
    (show ‖kernel k z‖ ≤ 1/2 * k by linarith)
  linarith

theorem project_peak {z : ℂ} (hk : 0 < k) (hz : ‖z‖ = 1)
    (far : ‖kernel k z‖ ≤ k/2) : 3/4*k ≤ ‖eval k (project k z) z‖ := by
  have a : eval k (project k z) z = (k:ℂ) - conj (kernel k z)/k * kernel k z := by
    unfold eval project
    simp_rw [sub_mul,Complex.conj_mul',norm_pow,hz,one_pow]
    rw [sum_sub_distrib,← Finset.mul_sum]
    simp [kernel]
  rw [a]
  have b := norm_sub_norm_le (k:ℂ) (conj (kernel k z)/k * kernel k z)
  rw [norm_mul,norm_div,norm_conj,Complex.norm_natCast] at b
  have c : ‖kernel k z‖ / k * ‖kernel k z‖ ≤ (1/2) * (k/2) := by
    apply mul_le_mul _ far (norm_nonneg _) (by norm_num)
    rw [div_le_iff₀ (by positivity : 0 < (k:ℝ))]
    linarith
  linarith

theorem atom_bound (hd : 3 ≤ d) (hk : 0 < k) {z : ℂ} (hz : z ∈ μ.S)
    (far : ‖kernel k z‖ ≤ k/2) : μ.w z ≤ 6*d/k := by
  have a := μ.projected_upper hd _ (project_zero hk z) (project_small hk (μ.unit z hz) far)
  have b := single_le_sum (f := fun x => μ.w x * ‖eval k (project k z) x‖^2)
    (fun x hx => mul_nonneg (μ.pos x hx) (sq_nonneg _)) hz
  have c := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 3/4*k) (project_peak hk (μ.unit z hz) far) 2)
    (μ.pos z hz)
  rw [le_div_iff₀ (by positivity : 0 < (k:ℝ))]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ))
  linarith only [a,b,c,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) k)]

end Indicator
end SpectralBounds.Arithmetic
