module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The large-prime step in the sparse expansion. The row with
least total distance supplies a majority value. -/
@[expose] public section
namespace SpectralBounds.Arithmetic
open Finset
open scoped Classical

variable {ι R : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup R]
variable (M : R → ℝ) (c : ι → R)

theorem majority_exists (zero : M 0 = 0) (cost : ∀ x ≠ 0, 1 ≤ M x)
    {D : ℝ} (small : 4*D < Fintype.card ι)
    (pairs : ∑ i, ∑ j, M (c i - c j) ≤ 2*((Fintype.card ι : ℝ)-1)*D)
    (pos : 0 ≤ D) :
    ∃ b : R, 2 * ((univ.filter fun i => c i ≠ b).card : ℝ) < Fintype.card ι := by
  by_contra! hn
  have lower (j : ι) : (Fintype.card ι : ℝ) ≤ 2 * ∑ i, M (c i - c j) := by
    apply (hn (c j)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← sum_boole]
    refine sum_le_sum fun i _ => ?_
    split
    · exact cost _ (sub_ne_zero.mpr ‹_›)
    · simp_all
  have h := sum_le_sum (s := univ) (fun j _ => lower j)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_comm] at h
  have hp : 0 < (Fintype.card ι : ℝ) := by positivity
  nlinarith [mul_lt_mul_of_pos_left small hp]

omit [Nonempty ι] in
theorem cross_cost (zero : M 0 = 0) (neg : ∀ x, M (-x) = M x)
    (nonneg : ∀ x, 0 ≤ M x) (b : R) :
    2 * ((univ.filter fun i => c i = b).card : ℝ) * (∑ i, M (c i - b)) ≤
      ∑ i, ∑ j, M (c i - c j) := by
  let f (i j : ι) := if c i = b then M (c j - b) else 0
  have h (i j : ι) : f i j + f j i ≤ M (c i - c j) := by
    unfold f
    by_cases hi : c i = b
    · rw [ite_eq_left hi, hi, ← neg_sub (c j) b, neg]
      simp [zero]
    · rw [ite_eq_right hi, zero_add]
      split
      · simp [*]
      · exact nonneg _
  have he : ∑ i, ∑ j, f i j =
      ((univ.filter fun i => c i = b).card : ℝ) * ∑ i, M (c i - b) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [f, ← sum_filter, sum_const, nsmul_eq_mul]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => f j i), he] at hh
  linarith

/-- Subtracting a majority coefficient leaves each child no more expensive
than its parent. Charging half a unit less per nonzero coefficient makes
the total charge nonincreasing as well. -/
theorem majority_step (zero : M 0 = 0) (neg : ∀ x, M (-x) = M x)
    (cost : ∀ x ≠ 0, 1 ≤ M x) {D : ℝ} (hd : 1 ≤ D)
    (small : 4*D < Fintype.card ι)
    (pairs : ∑ i, ∑ j, M (c i - c j) ≤ 2*((Fintype.card ι : ℝ)-1)*D) :
    ∃ b : R, (∀ i, M (c i - b) ≤ D) ∧
      ∑ i, (if c i = b then 0 else M (c i - b) - 1/2) ≤ D - 1/2 := by
  obtain ⟨b,hb⟩ := majority_exists M c zero cost small pairs (by linarith)
  have nn (x : R) : 0 ≤ M x := by
    by_cases hx : x = 0
    · simp [hx,zero]
    · exact le_trans zero_le_one (cost x hx)
  have h := (cross_cost M c zero neg nn b).trans pairs
  let r := (univ.filter fun i => c i ≠ b).card
  let q := (univ.filter fun i => c i = b).card
  have hqr : (q : ℝ) + r = Fintype.card ι := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ) (fun i => c i = b)).trans card_univ
  change 2 * (q : ℝ) * _ ≤ _ at h
  change 2 * (r : ℝ) < _ at hb
  have bound : ∑ i, (if c i = b then 0 else M (c i - b) - 1/2) ≤ D - 1/2 := by
    by_cases he : ∀ i, c i = b
    · simp [he]; linarith
    have hr : (1:ℝ) ≤ r := by
      push Not at he
      obtain ⟨i,hi⟩ := he
      exact_mod_cast (show 1 ≤ r from card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    have hh (i : ι) : (if c i = b then 0 else M (c i - b) - 1/2) =
        M (c i - b) - (if c i ≠ b then (1:ℝ) else 0)/2 := by
      by_cases e : c i = b <;> simp [e,zero]
    simp_rw [hh]
    simp only [sum_sub_distrib, div_eq_mul_inv, ← sum_mul, sum_boole]
    simp only [← div_eq_mul_inv]
    change _ - (r:ℝ)/2 ≤ _
    apply le_of_mul_le_mul_left _ (show 0 < (q : ℝ) by linarith)
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ (q:ℝ) - 2*D by linarith), congrArg (· * D) hqr]
  refine ⟨b, fun i => ?_, bound⟩
  by_cases hi : c i = b
  · simp [hi,zero]; linarith
  have e := single_le_sum (f := fun j => if c j = b then 0 else M (c j - b) - 1/2)
    (fun j _ => by split <;> [exact le_rfl; linarith [cost _ (sub_ne_zero.mpr ‹c j ≠ b›)]])
    (mem_univ i)
  rw [ite_eq_right hi] at e
  linarith

end SpectralBounds.Arithmetic
