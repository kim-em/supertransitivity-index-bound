module
public import SpectralBounds.Cyclotomic.Cyclotomic
public import SpectralBounds.Index.Large
import Mathlib.Tactic.Linarith

/-! A list of twists may contain repetitions. Sum their weights before
applying the degree theorem. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {k m : ℕ} [NeZero m] {d : ℝ}

structure TwistData (ι : Type*) [Fintype ι] (m k : ℕ) (d : ℝ) where
  θ : ι → ℂ
  root : ∀ i, θ i ^ m = 1
  w : ι → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = d
  first : ∑ i, (w i : ℂ) * θ i = 0
  higher : ∀ j, 2 ≤ j → j ≤ k → ∑ i, (w i : ℂ) * θ i ^ j = 1

namespace TwistData
variable (D : TwistData ι m k d)

def weight (z : ℂ) := ∑ i with D.θ i = z, D.w i

theorem mem (i : ι) : D.θ i ∈ rootsAt m :=
  (Polynomial.mem_nthRootsFinset (NeZero.pos m) 1).mpr (D.root i)

theorem integral (f : ℂ → ℂ) :
    ∑ z ∈ rootsAt m, (D.weight z : ℂ) * f z = ∑ i, (D.w i : ℂ) * f (D.θ i) := by
  simp only [weight, Complex.ofReal_sum, sum_mul]
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [D.mem i]

def measure : Indicator k d where
  S := rootsAt m
  w := D.weight
  pos _ _ := sum_nonneg fun i _ => D.pos i
  unit z hz := Complex.norm_eq_one_of_pow_eq_one
    ((Polynomial.mem_nthRootsFinset (NeZero.pos m) 1).mp hz) (NeZero.ne m)
  mass := by
    simp only [weight, sum_filter]
    rw [sum_comm]
    exact Eq.trans (sum_congr rfl fun i _ => by simp [D.mem i]) D.total
  first := (D.integral id).trans D.first
  higher j hj hk := (D.integral (· ^ j)).trans (D.higher j hj hk)

theorem degree (L : Type) [Field L] [CharZero L] [Algebra L ℂ]
    [IsCyclotomicExtension {m} ℚ L] (K : IntermediateField ℚ L)
    (field : ∀ i, ∃ w : L, w ∈ K ∧ algebraMap L ℂ w = (D.w i : ℂ))
    (hd : 3 ≤ d) (hk : 0 < k) :
    (k:ℝ) ≤ 576 * Module.finrank ℚ K * d^2 * Real.log (32 * Module.finrank ℚ K * d)^2 := by
  apply cyclotomic_degree D.measure L K (m := m) (Subset.refl _) _ hd hk
  intro z _
  choose w hw he using field
  refine ⟨∑ i with D.θ i = z, w i, K.sum_mem (fun i _ => hw i), ?_⟩
  change _ = (D.weight z : ℂ)
  simp only [weight, map_sum, he, Complex.ofReal_sum]

/-- At large index the remaining arithmetic task is to bound the field degree. -/
theorem large_index {I : ℝ} (D : TwistData ι m k (I-1))
    (L : Type) [Field L] [CharZero L] [Algebra L ℂ]
    [IsCyclotomicExtension {m} ℚ L] (K : IntermediateField ℚ L)
    (field : ∀ i, ∃ w : L, w ∈ K ∧ algebraMap L ℂ w = (D.w i : ℂ))
    (hi : 60 ≤ I) (hk : 0 < k) (upper : Module.finrank ℚ K ≤ Real.exp (3*I)) :
    (k:ℝ) + 1 < Real.exp (6*I) := by
  have h := D.degree L K field (by linarith) hk
  have he : 1 ≤ Module.finrank ℚ K := by
    by_contra! hzero
    rw [show Module.finrank ℚ K = 0 by omega] at h
    simp [hk.ne'] at h
  apply index_large hi (by exact_mod_cast he) upper
  rw [add_comm]
  exact add_le_add_right h _

end TwistData
end SpectralBounds.Arithmetic
