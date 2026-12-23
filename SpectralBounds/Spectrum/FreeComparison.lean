module
public import SpectralBounds.Spectrum.Comparison
import Mathlib.Tactic.FieldSimp

/-! Comparison without a classification-based lower bound on the index. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Real

theorem free_comparison {u v : ℝ} {s : ℕ} (hs : 29 ≤ s) (hu : 0 < u)
    (hv : u/2 ≤ v) (hlt : v < u) (growth : 2*(↑(s+1:ℕ):ℝ)+1 ≤ exp u ^ (s+1))
    (data : MomentInput u v s) :
    exp ((2*v-u)*s) ≤ 1024 * (2*cosh u)^5 * exp u^4 / (exp u-1)^4 := by
  let A := (exp u+1)/(exp u-1)
  let B := 4*exp u^2/(exp u-1)^2
  let C := (exp u^2-1)/exp u^2
  have hq := one_lt_exp_iff.mpr hu
  have hq' := sub_pos.mpr hq
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : 0 < C := div_pos (by nlinarith) (by positivity)
  have he : exp (u/2)^2 = exp u := by rw [sq,← exp_add,add_halves]
  have hx : 0 < exp (u/2)^2-1 := by rwa [he]
  have ha : cosh (u/2) ≤ A*sinh (u/2) := by
    apply le_of_eq
    unfold A
    rw [← he,cosh_eq,sinh_eq,exp_neg]
    field_simp
  have hb : exp (u/2)^2 ≤ B*sinh (u/2)^2 := by
    apply le_of_eq
    unfold B
    rw [← he,sinh_eq,exp_neg]
    field_simp
    ring
  have hc : C * exp u ≤ 2*sinh u := by
    apply le_of_eq
    unfold C
    rw [sinh_eq,exp_neg]
    field_simp
  have upper := data.upper hs hu hv hlt (mul_nonneg hA hB) (fun j =>
    residual_bound_of hu hA hv hlt j (half_square_of hu ha j) (scale_bound_of hu hB hb hv hlt))
  rw [← exp_natCast_mul] at growth
  have lower := return_lower_of hu hv hlt (return_ratio_of hu hv hlt hs growth)
    (exp_upper_of hc s)
  have hr : 0 < 1-exp (v-u) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  apply le_of_mul_le_mul_left _ hC
  apply le_of_mul_le_mul_right _ (pow_pos hr 2)
  refine (lower.trans (data.returning.trans upper)).trans_eq ?_
  unfold A B C
  field_simp
  ring

end SpectralBounds.Spectral
