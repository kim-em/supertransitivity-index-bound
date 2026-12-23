module
public import SpectralBounds.Cyclotomic.Correlation
import Mathlib.Algebra.Order.Chebyshev
public import SpectralBounds.Cyclotomic.Gram
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Real
open scoped Classical InnerProductSpace ComplexConjugate

theorem gram_offset {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Finset ι) (v : ι → H) (e : H) {ε : ℝ} (he : 0 ≤ ε)
    (cross : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → -ε * ‖v i‖ * ‖v j‖ ≤ ⟪v i,v j⟫_ℝ)
    (offset : ∀ i ∈ S, -ε * ‖v i‖ * ‖e‖ ≤ ⟪v i,e⟫_ℝ) :
    (1 - ((S.card:ℝ)-1)*ε - S.card*ε^2) * ∑ i ∈ S, ‖v i‖^2 ≤
      ‖e + ∑ i ∈ S, v i‖^2 := by
  have b := sum_le_sum offset
  rw [← sum_mul, ← mul_sum, ← sum_inner] at b
  have h := mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := S)
    (f := fun i => ‖v i‖)) (sq_nonneg ε)
  rw [norm_add_sq_real, real_inner_comm]
  linarith only [gram S v he cross, b, h, sq_nonneg (‖e‖ - ε * ∑ i ∈ S, ‖v i‖)]

variable {L : Type*} [Field L] [NumberField L] {N P : ℕ} [NeZero N]

def column (β : L) (σ : L →ₐ[ℚ] ℂ) (a : ℂ) (z : L) : EuclideanSpace ℂ (fixingRoot β) :=
  WithLp.toLp 2 (fun τ => a * σ (τ.val z))

theorem column_norm_sq (β : L) (σ : L →ₐ[ℚ] ℂ) (a : ℂ) {z : L} (hz : z^N = 1) :
    ‖column β σ a z‖^2 = Fintype.card (fixingRoot β) * ‖a‖^2 := by
  have he (τ : fixingRoot β) : ‖σ (τ.val z)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
      (NeZero.ne N)
  rw [EuclideanSpace.norm_sq_eq]
  simp [column, he]

theorem column_inner (β : L) (σ : L →ₐ[ℚ] ℂ) (a b : ℂ) {z w : L} (hz : z^N = 1) :
    ⟪column β σ a z, column β σ b w⟫_ℂ = (b * conj a) * fiberSum β σ (w/z) := by
  rw [PiLp.inner_apply, fiberSum, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  have h : ‖σ (τ.val z)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
      (NeZero.ne N)
  simp [column, RCLike.inner_apply, div_eq_mul_inv, Complex.inv_eq_conj h]
  ring

variable [IsCyclotomicExtension {N} ℚ L]

theorem column_cross {B : ℕ} {β : L} (σ : L →ₐ[ℚ] ℂ) (a b : ℂ) {z w : L}
    (hB : primorial P ∣ B) (hd : B ∣ N) (hp : 0 < P) (hb : β ^ B = 1)
    (hz : z^N = 1) (hw : w^N = 1) (hne : z ^ B ≠ w ^ B) :
    -(1/(P:ℝ)) * ‖column β σ a z‖ * ‖column β σ b w‖ ≤
      ⟪column β σ a z, column β σ b w⟫_ℝ := by
  have hn : z ≠ 0 := fun h => by simp [h, NeZero.ne N] at hz
  have he : (w/z)^B ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ hn)]
    exact hne.symm
  have h := fiber_bound σ hB hd hb (show (w/z)^N = 1 by rw [div_pow, hw, hz, div_one]) he
  have e : ‖column β σ a z‖ * ‖column β σ b w‖ =
      Fintype.card (fixingRoot β) * (‖b‖ * ‖a‖) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, column_norm_sq β σ a hz, column_norm_sq β σ b hw, mul_pow, mul_pow]
    ring
  have re_eq (v u : EuclideanSpace ℂ (fixingRoot β)) : ⟪v,u⟫_ℝ = (⟪v,u⟫_ℂ).re := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact sum_congr rfl fun i _ => rfl
  rw [re_eq, column_inner β σ a b hz, mul_assoc, e]
  refine le_trans ?_ ((abs_le.mp (Complex.abs_re_le_norm _)).1)
  rw [neg_mul, neg_le_neg_iff, norm_mul, norm_mul, Complex.norm_conj,
    one_div, le_inv_mul_iff₀ (by positivity : 0 < (P:ℝ))]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ ‖b‖ * ‖a‖ by positivity)]

end SpectralBounds.Arithmetic
