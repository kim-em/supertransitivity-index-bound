module
public import SpectralBounds.Cyclotomic.RootColumns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Real
open scoped Classical

variable {L : Type*} [Field L] [NumberField L]

def jointFix (β x : L) := (fixingRoot x).comap (fixingRoot β).subtype

def relativeDegree (β x : L) := (jointFix β x).index

theorem orbit_average (β x : L) (T : L → ℂ)
    (bound : ∀ τ : fixingRoot β, τ.val x ≠ x → ‖T (τ.val x)‖ ≤ 1) :
    (∑ τ : fixingRoot β, ‖T (τ.val x)‖^2) / Fintype.card (fixingRoot β) ≤
      ‖T x‖^2 / relativeDegree β x + 1 := by
  let H := jointFix β x
  have h (τ : fixingRoot β) :
      ‖T (τ.val x)‖^2 ≤ (if τ ∈ H then ‖T x‖^2 else 0) + 1 := by
    by_cases he : τ ∈ H
    · rw [ite_eq_left he, show τ.val x = x from he]
      linarith
    · rw [ite_eq_right he, zero_add]
      simpa using pow_le_pow_left₀ (norm_nonneg _) (bound τ he) 2
  have hidx : (relativeDegree β x : ℝ) * Fintype.card H = Fintype.card (fixingRoot β) := by
    exact_mod_cast (show relativeDegree β x * Fintype.card H = Fintype.card (fixingRoot β) by
      simpa [Nat.card_eq_fintype_card, relativeDegree, H] using H.index_mul_card)
  have hc : ((univ : Finset (fixingRoot β)).filter (· ∈ H)).card = Fintype.card H := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => by simp))
  have hs := sum_le_sum (s := univ) fun τ _ => h τ
  rw [sum_add_distrib, ← sum_filter, sum_const, hc, nsmul_eq_mul, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at hs
  have hp : 0 < (relativeDegree β x : ℝ) := by exact_mod_cast H.index_pos
  apply (div_le_iff₀ (by positivity)).mpr
  exact hs.trans (le_of_eq (by rw [← hidx]; field_simp))

variable {N B P : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ L]
    {ι : Type*} [Fintype ι]

theorem orbit_test {β x : L} (σ : L →ₐ[ℚ] ℂ) (T : L → ℂ)
    (hB : primorial P ∣ B) (hd : B ∣ N) (hp : 0 < P) (hb : β^B = 1)
    (a : ι → ℂ) (z : ι → L) (root : ∀ i, z i ^ N = 1)
    (distinct : Function.Injective fun i => z i ^ B)
    (expansion : ∀ τ : fixingRoot β, T (τ.val x) = ∑ i, a i * σ (τ.val (z i)))
    (bound : ∀ τ : fixingRoot β, τ.val x ≠ x → ‖T (τ.val x)‖ ≤ 1)
    (hy : 0 < ‖T x‖) {n : ℝ} (hn : 0 < n) (size : Fintype.card ι ≤ n) :
    (1-(n-1)/P)/n - 1/‖T x‖^2 ≤ 1/(relativeDegree β x : ℝ) := by
  let r := Real.sqrt (Fintype.card (fixingRoot β))
  have hr : r^2 = Fintype.card (fixingRoot β) := sq_sqrt (by positivity)
  have hrp : 0 < r := by unfold r; positivity
  let v := fun i => column β σ (a i / r) (z i)
  have hv (i) : ‖v i‖ = ‖a i‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [show v i = _ from rfl, column_norm_sq β σ _ (root i), norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrp, ← hr]
    field_simp
  have he (τ : fixingRoot β) : (∑ i, v i) τ = T (τ.val x) / r := by
    rw [expansion, sum_div]
    simp [v, column, div_mul_eq_mul_div]
  have hi : 0 < (relativeDegree β x : ℝ) := by
    exact_mod_cast (jointFix β x).index_pos
  apply polynomial_test univ v (by positivity : (0:ℝ) < P) hy hi hn
    (by simpa using size) (fun i _ j _ hij =>
      column_cross σ _ _ hB hd hp hb (root i) (root j) (distinct.ne hij))
  · simp_rw [hv]
    have hx : T x = ∑ i, a i * σ (z i) := expansion 1
    rw [hx]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one
      (show (σ (z i))^N = 1 by rw [← map_pow, root i, map_one]) (NeZero.ne N), mul_one]
  · rw [EuclideanSpace.norm_sq_eq]
    simp_rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrp,
      div_pow, hr, ← sum_div]
    exact orbit_average β x T bound

end SpectralBounds.Arithmetic
