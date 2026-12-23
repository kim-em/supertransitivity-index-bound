module
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The moment matrix of the twist measure. Subtracting the all-ones
matrix leaves a tridiagonal matrix with diagonal d-1 and neighbours -1. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Complex
open scoped ComplexConjugate

structure Indicator (k : ℕ) (d : ℝ) where
  S : Finset ℂ
  w : ℂ → ℝ
  pos : ∀ z ∈ S, 0 ≤ w z
  unit : ∀ z ∈ S, ‖z‖ = 1
  mass : ∑ z ∈ S, w z = d
  first : ∑ z ∈ S, (w z : ℂ) * z = 0
  higher : ∀ j, 2 ≤ j → j ≤ k → ∑ z ∈ S, (w z : ℂ) * z^j = 1

def eval (k : ℕ) (c : ℕ → ℂ) (z : ℂ) := ∑ j ∈ range k, c j * z^j

def kernel (k : ℕ) (z : ℂ) := ∑ j ∈ range k, z^j

namespace Indicator
variable {k : ℕ} {d : ℝ} (μ : Indicator k d)

def entry (i j : ℕ) := ∑ z ∈ μ.S, (μ.w z : ℂ) * (z^j * conj (z^i))

theorem diagonal (i : ℕ) : μ.entry i i = d := by
  unfold entry
  refine Eq.trans ?_ (congrArg Complex.ofReal μ.mass)
  rw [ofReal_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [Complex.mul_conj']; simp [norm_pow,μ.unit z hz]

theorem upper (i t : ℕ) : μ.entry i (i+t) = ∑ z ∈ μ.S, (μ.w z : ℂ) * z^t := by
  refine sum_congr rfl fun z hz => ?_
  rw [pow_add,mul_comm (z^i),mul_assoc (z^t),Complex.mul_conj']
  simp [norm_pow,μ.unit z hz]

theorem symmetry (i j : ℕ) : μ.entry i j = conj (μ.entry j i) := by
  unfold entry
  rw [map_sum]
  refine sum_congr rfl fun z _ => ?_
  simp [mul_comm]

theorem entry_of_lt {i j : ℕ} (h : i < j) (hj : j < k) :
    μ.entry i j = if i+1 = j then 0 else 1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [μ.upper]
  split
  · have : t = 1 := by omega
    simpa [this] using μ.first
  · exact μ.higher t (by omega) (by omega)

theorem formula {i j : ℕ} (hi : i < k) (hj : j < k) :
    μ.entry i j = 1 + (if i = j then (d:ℂ)-1 else 0) -
      (if i+1 = j ∨ j+1 = i then 1 else 0) := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [μ.entry_of_lt h hj]
    split_ifs <;> first | omega | ring
  · rw [μ.diagonal]
    simp
  · rw [μ.symmetry,μ.entry_of_lt h hi]
    split_ifs <;> first | omega | simp

def row (c : ℕ → ℂ) (i : ℕ) :=
  ∑ z ∈ μ.S, (μ.w z : ℂ) * (eval k c z * conj (z^i))

def neighbours (k i : ℕ) := (range k).filter (fun j => i+1 = j ∨ j+1 = i)

theorem row_formula (c : ℕ → ℂ) {i : ℕ} (hi : i < k) :
    μ.row c i = (∑ j ∈ range k, c j) + c i * ((d:ℂ)-1) -
      ∑ j ∈ neighbours k i, c j := by
  have a : μ.row c i = ∑ j ∈ range k, c j * μ.entry i j := by
    unfold row eval entry
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by ring
  rw [a,neighbours,sum_filter]
  have eq (j) (hj : j ∈ range k) : c j * μ.entry i j =
      c j + (if i = j then c i * ((d:ℂ)-1) else 0) -
      (if i+1 = j ∨ j+1 = i then c j else 0) := by
    rw [μ.formula hi (mem_range.mp hj)]
    by_cases h : i = j
    · subst j; simp; ring
    · simp [h,mul_sub]
  rw [sum_congr rfl eq,sum_sub_distrib,sum_add_distrib]
  simp [hi]

theorem neighbours_bound (c : ℕ → ℂ) (i : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (hc : ∀ j, ‖c j‖ ≤ B) : ‖∑ j ∈ neighbours k i, c j‖ ≤ 2*B := by
  have sub : neighbours k i ⊆ {i+1,i-1} := by
    intro j hj
    simp only [neighbours,mem_filter,mem_range,mem_insert,mem_singleton] at hj ⊢
    omega
  have size : (neighbours k i).card ≤ 2 :=
    (card_le_card sub).trans (by simpa using card_insert_le (i+1) {i-1})
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hc j)).trans (by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) hb))

theorem square_sum (c : ℕ → ℂ) :
    (∑ z ∈ μ.S, μ.w z * ‖eval k c z‖^2) =
    ∑ i ∈ range k, (conj (c i) * μ.row c i).re := by
  have a : (∑ z ∈ μ.S, (μ.w z : ℂ) * (eval k c z * conj (eval k c z))) =
      ∑ i ∈ range k, conj (c i) * μ.row c i := by
    unfold row
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := range k)]
    refine sum_congr rfl fun z _ => ?_
    rw [show conj (eval k c z) = ∑ i ∈ range k, conj (c i) * conj (z^i) by
      unfold eval; simp [map_sum],Finset.mul_sum,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simpa only [Complex.mul_conj',← ofReal_pow,← ofReal_mul,Complex.re_sum,ofReal_re]
    using congrArg Complex.re a

end Indicator
end SpectralBounds.Arithmetic
