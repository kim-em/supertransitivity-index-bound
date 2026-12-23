module
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The Gram estimates for the sparse cyclotomic expansion. Use the underlying
real inner product on the space of complex columns, incorporating each scalar
coefficient into its column. -/
@[expose] public section
namespace SpectralBounds.Arithmetic
open scoped InnerProductSpace
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gram (S : Finset ι) (z : ι → H) {ε : ℝ} (he : 0 ≤ ε)
    (cross : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → -ε * ‖z i‖ * ‖z j‖ ≤ ⟪z i,z j⟫_ℝ) :
    (1 - ((S.card:ℝ)-1)*ε) * ∑ i ∈ S, ‖z i‖^2 ≤ ‖∑ i ∈ S, z i‖^2 := by
  classical
  let a := fun i => ‖z i‖^2
  have bound (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      (if i = j then (1+ε)*a i else 0) - ε/2*(a i+a j) ≤ ⟪z i,z j⟫_ℝ := by
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl,real_inner_self_eq_norm_sq]
      unfold a
      exact le_of_eq (by ring)
    rw [ite_eq_right e]
    unfold a
    linarith only [cross i hi j hj e,mul_nonneg he (sq_nonneg (‖z i‖ - ‖z j‖))]
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S,
        ((if i = j then (1+ε)*a i else 0) - ε/2*(a i+a j)) := by
      have row (i) (hi : i ∈ S) :
          (∑ j ∈ S, ((if i = j then (1+ε)*a i else 0) - ε/2*(a i+a j))) =
          (1+ε)*a i - ε/2*((S.card:ℝ)*a i + ∑ j ∈ S, a j) := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
        simp [hi]
      rw [Finset.sum_congr rfl row,Finset.sum_sub_distrib,← Finset.mul_sum,
        ← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      unfold a
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [inner_sum]
      exact Finset.sum_le_sum (bound i hi)

/-- The polynomial test (3). The distinguished evaluation has absolute value Y,
and every other evaluation in its orbit has absolute value at most one. -/
theorem polynomial_test (S : Finset ι) (z : ι → H) {P Y b N : ℝ}
    (hp : 0 < P) (hy : 0 < Y) (hb : 0 < b) (hn : 0 < N) (size : S.card ≤ N)
    (cross : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → -(1/P) * ‖z i‖ * ‖z j‖ ≤ ⟪z i,z j⟫_ℝ)
    (at_one : Y ≤ ∑ i ∈ S, ‖z i‖)
    (orbit : ‖∑ i ∈ S, z i‖^2 ≤ Y^2/b + 1) :
    (1-(N-1)/P)/N - 1/Y^2 ≤ 1/b := by
  have g := gram S z (by positivity : 0 ≤ 1/P) cross
  let A := ∑ i ∈ S, ‖z i‖^2
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs : Y^2 ≤ N*A := by
    calc
      _ ≤ (∑ i ∈ S, ‖z i‖)^2 := pow_le_pow_left₀ hy.le at_one _
      _ ≤ S.card * A := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right size ha
  by_cases h : 0 ≤ 1-(N-1)/P
  · have l : (1-(N-1)/P)*A ≤ Y^2/b+1 := by
      apply le_trans _ (g.trans orbit)
      apply mul_le_mul_of_nonneg_right _ ha
      rw [← div_eq_mul_one_div]
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hp.le) _
    have e := mul_le_mul_of_nonneg_left cs h
    have f := mul_le_mul_of_nonneg_left l hn.le
    field_simp at e f ⊢
    linarith only [mul_le_mul_of_nonneg_left e hb.le, mul_le_mul_of_nonneg_left f hn.le]
  · exact (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hn.le).trans
      (by positivity : 0 ≤ 1/Y^2))).trans (by positivity)

/-- Fiberwise estimate used in (2). Subtract the contribution of the constant
column. Its correlations with the individual terms are bounded by ε. -/
theorem projected_gram (S : Finset ι) (z : ι → H) (e : H) {ε : ℝ} (he : 0 ≤ ε)
    (cross : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → -ε * ‖z i‖ * ‖z j‖ ≤ ⟪z i,z j⟫_ℝ)
    (mean : ∀ i ∈ S, |⟪z i,e⟫_ℝ| ≤ ε*‖z i‖) :
    (1 - ((S.card:ℝ)-1)*ε - S.card*ε^2) * ∑ i ∈ S, ‖z i‖^2 ≤
      ‖∑ i ∈ S, z i‖^2 - ⟪∑ i ∈ S, z i,e⟫_ℝ^2 := by
  have b : (∑ i ∈ S, ⟪z i,e⟫_ℝ)^2 ≤ (S.card:ℝ)*(ε^2*∑ i ∈ S, ‖z i‖^2) := by
    apply le_trans sq_sum_le_card_mul_sum_sq
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_pow,← sq_abs ⟪z i,e⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) (mean i hi) _
  rw [sum_inner]
  linarith only [b,gram S z he cross]

end SpectralBounds.Arithmetic
