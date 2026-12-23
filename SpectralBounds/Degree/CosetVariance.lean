module
public import SpectralBounds.Cyclotomic.Cosets
public import SpectralBounds.Cyclotomic.RootColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset
open scoped Classical InnerProductSpace

variable {L : Type*} [Field L] [NumberField L] {N P : ℕ} [NeZero N] {β x : L}
    [IsCyclotomicExtension {N} ℚ L]

def gramFactor (l P : ℝ) := 1 - (l-1)*(1/P) - l*(1/P)^2

namespace CosetExpansion
variable (s : CosetExpansion (primorial P) N β x)

theorem energy (σ : L →ₐ[ℚ] ℂ) (r : ℝ)
    (hd : primorial P ∣ N) (hp : 0 < P) (hb : β ^ primorial P = 1) :
    gramFactor (Fintype.card s.ι) P *
      ((Fintype.card (fixingRoot β) : ℝ) * ∑ i, ‖σ (s.c i)‖^2) ≤
      ∑ τ : fixingRoot β, ‖σ (τ.val x) - r‖^2 := by
  let v := fun i => column β σ (σ (s.c i)) (s.z i)
  let e := column β σ (σ s.a - r) 1
  have hc (i : s.ι) : ‖v i‖^2 = Fintype.card (fixingRoot β) * ‖σ (s.c i)‖^2 :=
    column_norm_sq _ _ _ (s.root i)
  have eq (τ : fixingRoot β) : (e + ∑ i, v i) τ = σ (τ.val x) - r := by
    have he : τ.val β = β := τ.property
    have h := congrArg σ (congrArg τ.val s.expansion)
    simp only [map_add, map_sum, map_mul, fixed_digit τ.val he s.constant,
      fun i => fixed_digit τ.val he (s.coeff i)] at h
    rw [h]
    simp [e,v,column]
    ring
  have h := gram_offset univ v e (by positivity : (0:ℝ) ≤ 1/P)
    (fun i _ j _ hij => column_cross σ _ _ (dvd_refl _) hd hp hb (s.root i) (s.root j) (s.distinct.ne hij))
    (fun i _ => column_cross σ _ _ (dvd_refl _) hd hp hb (s.root i) (one_pow N) (by
      rw [one_pow]; exact s.nonconstant i))
  simp_rw [hc, ← mul_sum, card_univ, EuclideanSpace.norm_sq_eq, eq] at h
  exact h

theorem averaged_energy (hd : primorial P ∣ N) (hp : 0 < P) (hb : β ^ primorial P = 1) :
    gramFactor (Fintype.card s.ι) P * (∑ i, meanSq (s.c i)) ≤ variance x := by
  have inv (τ : fixingRoot β) :
      ∑ σ : L →ₐ[ℚ] ℂ, ‖σ (τ.val x) - centroid x‖^2 =
        ∑ σ : L →ₐ[ℚ] ℂ, ‖σ x - centroid x‖^2 := by
    let e : (L →ₐ[ℚ] ℂ) ≃ (L →ₐ[ℚ] ℂ) :=
      ⟨fun σ => σ.comp τ.val.toAlgHom, fun σ => σ.comp τ.val.symm.toAlgHom,
        fun σ => by ext; simp, fun σ => by ext; simp⟩
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have h := sum_le_sum (s := univ) fun σ _ => s.energy σ (centroid x) hd hp hb
  rw [← mul_sum, ← mul_sum, sum_comm, sum_comm (s := (univ : Finset (L →ₐ[ℚ] ℂ)))
    (t := (univ : Finset (fixingRoot β)))] at h
  simp_rw [inv, sum_const, card_univ, nsmul_eq_mul] at h
  rw [mul_left_comm] at h
  have h' := le_of_mul_le_mul_left h (by positivity)
  simp only [meanSq, variance, ← sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)

/-- Inequality (2) on the number of nonconstant cosets. -/
theorem variance_bound (hd : primorial P ∣ N) (hp : 0 < P)
    (hb : IsPrimitiveRoot β (primorial P)) :
    (Fintype.card s.ι : ℝ) * gramFactor (Fintype.card s.ι) P ≤ variance x := by
  have : NeZero (primorial P) := ⟨(primorial_pos _).ne'⟩
  have h : (Fintype.card s.ι : ℝ) ≤ ∑ i, meanSq (s.c i) := by
    simpa using sum_le_sum (s := univ) (fun i _ =>
      meanSq_one_le (rootRing_integral hb (s.coeff i)) (s.nz i))
  rcases le_total 0 (gramFactor (Fintype.card s.ι) P) with hg|hg
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h hg).trans (s.averaged_energy hd hp hb.pow_eq_one)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hg).trans
      (by unfold variance; positivity)

end CosetExpansion
end SpectralBounds.Arithmetic
