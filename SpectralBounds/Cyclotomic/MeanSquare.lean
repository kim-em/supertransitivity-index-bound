module
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import SpectralBounds.Cyclotomic.Majority
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Real
open scoped Classical

variable {L : Type*} [Field L] [NumberField L]

def meanSq (x : L) : ℝ :=
  (∑ σ : L →ₐ[ℚ] ℂ, ‖σ x‖^2) / Fintype.card (L →ₐ[ℚ] ℂ)

@[simp] theorem meanSq_zero : meanSq (0 : L) = 0 := by simp [meanSq]
@[simp] theorem meanSq_neg (x : L) : meanSq (-x) = meanSq x := by simp [meanSq]

theorem meanSq_nonneg (x : L) : 0 ≤ meanSq x := by unfold meanSq; positivity

theorem meanSq_one_le {x : L} (hx : IsIntegral ℤ x) (hn : x ≠ 0) :
    1 ≤ meanSq x := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  have nz : z ≠ 0 := by
    rintro rfl
    exact hn (by simpa using hz.symm)
  have hp : 1 ≤ ∏ σ : L →ₐ[ℚ] ℂ, ‖σ x‖^2 := by
    rw [prod_pow, ← norm_prod, ← Algebra.norm_eq_prod_embeddings, ← hz]
    change 1 ≤ ‖algebraMap ℚ ℂ (z : ℚ)‖ ^ 2
    rw [map_intCast, Complex.norm_intCast]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs nz)
  have hlog := log_nonneg hp
  rw [log_prod (fun σ _ => pow_ne_zero _ (norm_ne_zero_iff.mpr
    ((map_ne_zero_iff σ σ.injective).mpr hn)))] at hlog
  have h := hlog.trans (sum_le_sum fun σ _ => log_le_sub_one_of_pos
    (pow_pos (norm_pos_iff.mpr (map_ne_zero_iff σ σ.injective |>.mpr hn)) 2))
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have : Nonempty (L →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  rw [meanSq, le_div_iff₀ (by positivity), one_mul]
  exact sub_nonneg.mp h


theorem meanSq_aut (x : L) (τ : L ≃ₐ[ℚ] L) : meanSq (τ x) = meanSq x := by
  unfold meanSq
  congr 1
  let e : (L →ₐ[ℚ] ℂ) ≃ (L →ₐ[ℚ] ℂ) :=
    ⟨fun σ => σ.comp τ.toAlgHom, fun σ => σ.comp τ.symm.toAlgHom,
      fun σ => by ext; simp, fun σ => by ext; simp⟩
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end SpectralBounds.Arithmetic
