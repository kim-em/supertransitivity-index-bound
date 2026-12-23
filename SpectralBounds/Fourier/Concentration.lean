module
public import SpectralBounds.Fourier.Shells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The indicator bound from the orbit-counting and orbit-square estimates.
All sums run over distinct points, after combining masses at equal twists. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Indicator
open Finset Real
variable {k : ℕ} {d E : ℝ} (μ : Indicator k d)

theorem concentration (hd : 3 ≤ d) (he : 1 ≤ E) (hk : 0 < k)
    (large : 256*E*d*log (256*E*d) ≤ k) {t : ℂ → ℝ} (arc : μ.ArcBound t E)
    (chord : ∀ z ∈ μ.off, 4*t z ≤ ‖z-1‖) :
    3/4 ≤ ∑ z ∈ μ.S with z = 1, μ.w z ∧
    (∑ z ∈ μ.off with t z*k ≤ 1, μ.w z) ≤ 1/8 := by
  have b := μ.shell_budget arc hd he hk large
  refine ⟨?_,by simpa using b 0⟩
  have upper := shell_sum μ.off μ.w t (fun z hz => μ.pos z (mem_filter.mp hz).1)
    (fun z hz => μ.unit z (mem_filter.mp hz).1) chord b
  have lower := μ.kernel_lower hd
  let F := fun z => μ.w z * ‖kernel k z‖^2
  have split : (∑ z ∈ μ.S with z = 1, F z) + ∑ z ∈ μ.off, F z = ∑ z ∈ μ.S, F z :=
    sum_filter_add_sum_filter_not μ.S (fun z => z = 1) F
  have peak : (∑ z ∈ μ.S with z = 1, F z) =
      (∑ z ∈ μ.S with z = 1, μ.w z) * (k:ℝ)^2 := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [(mem_filter.mp hz).2]
    simp [F,kernel]
  rw [peak] at split
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ)^2)
  unfold F at split
  linarith only [lower,upper,split]

/-- The part of the support left after discarding the near arc and
the high orders. Low is a finite set of points of bounded order. -/
def kept (t : ℂ → ℝ) (low : Finset ℂ) :=
  μ.off.filter (fun z => 1 < t z*k ∧ z ∈ low)

theorem cancellation {A : ℂ → ℂ} (t : ℂ → ℝ) (low : Finset ℂ)
    (hd : 3 ≤ d) (id : A 1 = 1) (avg : ∑ z ∈ μ.S, μ.w z * (A z).re = 0)
    (unit : ∀ z ∈ μ.S, ‖A z‖ ≤ 1) (high : ∀ z ∈ μ.off, z ∉ low → ‖A z‖ ≤ 1/(8*d))
    (peak : 3/4 ≤ ∑ z ∈ μ.S with z = 1, μ.w z)
    (near : (∑ z ∈ μ.off with t z*k ≤ 1, μ.w z) ≤ 1/8) :
    1/2 ≤ ∑ z ∈ μ.kept t low, μ.w z * ‖A z‖ := by
  have hp : 0 < d := by linarith
  have budget : (∑ z ∈ μ.S, μ.w z * (1/(8*d))) = 1/8 := by
    rw [← Finset.sum_mul,μ.mass]
    field_simp
  have b : (∑ z ∈ μ.S with z = 1, μ.w z) ≤
      (∑ z ∈ μ.S, μ.w z * (A z).re) + (∑ z ∈ μ.S, μ.w z * (1/(8*d))) +
      (∑ z ∈ μ.off with t z*k ≤ 1, μ.w z) +
      ∑ z ∈ μ.kept t low, μ.w z * ‖A z‖ := by
    unfold kept off
    rw [filter_filter,filter_filter,sum_filter,sum_filter,sum_filter,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have hw := μ.pos z hz
    have h0 : 0 ≤ μ.w z * (1/(8*d)) := by positivity
    by_cases e : z = 1
    · subst z
      simp [-one_div,id]
      linarith
    have ar := (abs_le.mp (Complex.abs_re_le_norm (A z))).1
    have al := mul_le_mul_of_nonneg_left ar hw
    by_cases a : t z*k ≤ 1
    · simp [-one_div,e,a,not_lt.mpr a]
      linarith only [h0,al,mul_le_mul_of_nonneg_left (unit z hz) hw]
    by_cases l : z ∈ low
    · simp [-one_div,e,a,lt_of_not_ge a,l]
      linarith only [h0,al]
    · simp [-one_div,e,a,l]
      linarith only [al,mul_le_mul_of_nonneg_left (high z (mem_filter.mpr ⟨hz,e⟩) l) hw]
  linarith only [b,budget,avg,peak,near]

theorem degree (hd : 3 ≤ d) (he : 1 ≤ E) (hk : 0 < k)
    (t : ℂ → ℝ) (arc : μ.ArcBound t E) (chord : ∀ z ∈ μ.off, 4*t z ≤ ‖z-1‖)
    (A : ℂ → ℂ) (id : A 1 = 1) (avg : ∑ z ∈ μ.S, μ.w z * (A z).re = 0)
    (unit : ∀ z ∈ μ.S, ‖A z‖ ≤ 1) (low : Finset ℂ)
    (high : ∀ z ∈ μ.off, z ∉ low → ‖A z‖ ≤ 1/(8*d))
    (f3 : ∑ z ∈ low, ‖A z‖^2 ≤ 3/2*E*(2+log ((16*E*d)^4))^2) :
    (k:ℝ) ≤ 576*E*d^2*log (32*E*d)^2 := by
  rcases le_total (k:ℝ) (256*E*d*log (256*E*d)) with h|h
  · exact small_k (by linarith) he h
  obtain ⟨peak,near⟩ := μ.concentration hd he hk h arc chord
  have sub : μ.kept t low ⊆ μ.S := (filter_subset _ _).trans (filter_subset _ _)
  have sub' : μ.kept t low ⊆ low := fun _ hz => (mem_filter.mp hz).2.2
  refine fourier_bound (by linarith) he (by positivity) _ μ.w (fun z => ‖A z‖)
    (fun z hz => μ.pos z (sub hz)) ?_ ?_ (μ.cancellation t low hd id avg unit high peak near) ?_
  · exact (sum_le_sum_of_subset_of_nonneg sub (fun z hz _ => μ.pos z hz)).trans μ.mass.le
  · intro z hz
    apply μ.atom_bound hd hk (sub hz)
    obtain ⟨ho,ht,_⟩ := mem_filter.mp hz
    have b := kernel_decay (μ.unit z (sub hz)) (chord z ho) k
    linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left ht.le (norm_nonneg (kernel k z))]
  · exact (sum_le_sum_of_subset_of_nonneg sub' (fun _ _ _ => sq_nonneg _)).trans f3

end SpectralBounds.Arithmetic.Indicator
