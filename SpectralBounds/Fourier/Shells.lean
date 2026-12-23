module
public import SpectralBounds.Fourier.Fejer
public import SpectralBounds.Fourier.Fourier
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! A finite dyadic estimate for the Fejér kernel. The distance t is in
turns, so the chord has length at least 4t. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Real

variable {k : ℕ} {z : ℂ} {d E : ℝ}

theorem kernel_le (hz : ‖z‖ = 1) (k : ℕ) : ‖kernel k z‖ ≤ k := by
  apply (norm_sum_le _ _).trans
  simp [norm_pow,hz]

theorem kernel_decay (hz : ‖z‖ = 1) {t : ℝ} (chord : 4*t ≤ ‖z-1‖) (k : ℕ) :
    ‖kernel k z‖ * (2*t) ≤ 1 := by
  have h := norm_sub_le (z^k) 1
  rw [norm_pow,hz,one_pow,norm_one,← geom_sum_mul z k,norm_mul] at h
  change ‖kernel k z‖ * ‖z-1‖ ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_left chord (norm_nonneg (kernel k z))]

theorem dyadic {t : ℝ} (hz : ‖z‖ = 1) (chord : 4*t ≤ ‖z-1‖)
    (r : ℕ) (cover : t*k ≤ 2^r) :
    ‖kernel k z‖^2 ≤ ∑ l ∈ range (r+1), if t*k ≤ 2^l then ((k:ℝ)/2^l)^2 else 0 := by
  induction r with
  | zero => simpa [show t*k ≤ 1 by simpa using cover] using
      pow_le_pow_left₀ (norm_nonneg _) (kernel_le hz k) 2
  | succ r ih =>
    rw [sum_range_succ,ite_eq_left cover]
    by_cases h : t*k ≤ 2^r
    · exact (ih h).trans (le_add_of_nonneg_right (sq_nonneg _))
    apply le_add_of_nonneg_of_le (sum_nonneg fun i _ => by split <;> positivity)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [le_div_iff₀ (by positivity),pow_succ]
    linarith only [mul_le_mul_of_nonneg_right (kernel_decay hz chord k)
      (Nat.cast_nonneg (α := ℝ) k),mul_le_mul_of_nonneg_left (le_of_not_ge h)
      (norm_nonneg (kernel k z))]

theorem shell_sum (S : Finset ℂ) (w t : ℂ → ℝ)
    (pos : ∀ z ∈ S, 0 ≤ w z) (unit : ∀ z ∈ S, ‖z‖ = 1)
    (chord : ∀ z ∈ S, 4*t z ≤ ‖z-1‖)
    (bound : ∀ l : ℕ, ∑ z ∈ S with t z*k ≤ 2^l, w z ≤ (2:ℝ)^l/8) :
    ∑ z ∈ S, w z * ‖kernel k z‖^2 ≤ (k:ℝ)^2/4 := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (k:ℝ) (by norm_num : (1:ℝ) < 2)
  have cover (z) (hz : z ∈ S) : t z*k ≤ 2^r := by
    have h : t z ≤ 1 := by linarith [chord z hz,norm_sub_le z 1,unit z hz,norm_one (α := ℂ)]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) h).trans hr.le
  calc
    _ ≤ ∑ z ∈ S, ∑ l ∈ range (r+1),
        if t z*k ≤ 2^l then w z * ((k:ℝ)/2^l)^2 else 0 := by
      refine sum_le_sum fun z hz => ?_
      have h := mul_le_mul_of_nonneg_left (dyadic (unit z hz) (chord z hz) r (cover z hz)) (pos z hz)
      simpa only [Finset.mul_sum,mul_ite,mul_zero] using h
    _ ≤ ∑ l ∈ range (r+1), (1/2:ℝ)^l * ((k:ℝ)^2/8) := by
      rw [sum_comm]
      refine sum_le_sum fun l _ => ?_
      rw [← sum_filter,← Finset.sum_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (bound l) (sq_nonneg _))
      rw [div_pow,div_pow,one_pow]
      exact le_of_eq (by field_simp)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have a := geom_sum_mul (1/2:ℝ) (r+1)
      have b : (∑ l ∈ range (r+1), (1/2:ℝ)^l) ≤ 2 := by
        linarith [show 0 ≤ (1/2:ℝ)^(r+1) by positivity]
      linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (k:ℝ))]

/-- A single logarithm inequality suffices over the entire large-k range. -/
theorem budget (hd : 3 ≤ d) (he : 1 ≤ E) (hk : 0 < k)
    (large : 256*E*d*log (256*E*d) ≤ k) :
    14*E*d*(1+log k) ≤ (k:ℝ)/8 := by
  let x := 256*E*d
  have hx : 0 < x := by unfold x; nlinarith
  have hp : 0 < (k:ℝ) := by positivity
  have a := log_le_sub_one_of_pos (div_pos hp hx)
  rw [log_div hp.ne' hx.ne'] at a
  have b := mul_le_mul_of_nonneg_left a hx.le
  rw [mul_sub x ((k:ℝ)/x),mul_div_cancel₀ _ hx.ne'] at b
  unfold x at b
  linarith only [hp,b,large]

namespace Indicator
variable (μ : Indicator k d)

def off := μ.S.filter (fun z => z ≠ 1)

/-- Weighted form of (F1), after summing over the nontrivial orbits. -/
def ArcBound (t : ℂ → ℝ) (E : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ 1 →
    (∑ z ∈ μ.off with t z ≤ y, μ.w z) ≤ 14*E*d*y*(1-log y)

theorem shell_budget {t : ℂ → ℝ} (arc : μ.ArcBound t E)
    (hd : 3 ≤ d) (he : 1 ≤ E) (hk : 0 < k) (large : 256*E*d*log (256*E*d) ≤ k)
    (l : ℕ) : (∑ z ∈ μ.off with t z*k ≤ 2^l, μ.w z) ≤ (2:ℝ)^l/8 := by
  have hp : 0 < (k:ℝ) := by positivity
  have b := budget hd he hk large
  have hd' : 0 < d := by linarith
  have he' : 0 < E := by linarith
  have h1 : (1:ℝ) ≤ 2^l := one_le_pow₀ (by norm_num)
  by_cases h : (2:ℝ)^l ≤ k
  · have a := arc (2^l/k) (by positivity) ((div_le_one hp).mpr h)
    simp_rw [le_div_iff₀ hp] at a
    rw [log_div (by positivity) hp.ne'] at a
    apply a.trans
    calc
      _ ≤ 14*E*d*(2^l/k)*(1+log k) := by gcongr; linarith [log_nonneg h1]
      _ = (14*E*d*(1+log k)) * (2^l/k) := by ring
      _ ≤ ((k:ℝ)/8)*(2^l/k) := mul_le_mul_of_nonneg_right b (by positivity)
      _ = _ := by field_simp
  · have total := sum_le_sum_of_subset_of_nonneg
      (show μ.off.filter (fun z => t z*k ≤ 2^l) ⊆ μ.S from
        (filter_subset _ _).trans (filter_subset _ _)) (fun z hz _ => μ.pos z hz)
    apply total.trans
    rw [μ.mass]
    have p : 0 ≤ log k := log_nonneg (by exact_mod_cast hk)
    linarith only [b,le_of_not_ge h,hd',mul_le_mul_of_nonneg_right he hd'.le,
      mul_nonneg (mul_nonneg he'.le hd'.le) p]

end Indicator
end SpectralBounds.Arithmetic
