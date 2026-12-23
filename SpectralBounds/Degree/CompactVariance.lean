module
public import SpectralBounds.Index.Conjugates
public import SpectralBounds.Degree.KernelEstimate
public import SpectralBounds.Degree.Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Real IntermediateField
open scoped Classical

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L] [Algebra L ℂ]
  {x : L} {W I : ℝ}

theorem energy_variance (hx : IsIntegral ℤ x) (hI : algebraMap L ℂ x = I)
    (hw : 4 ≤ W) (hwi : W ≤ I) (hi : I ≤ 60)
    (he : 1000000 < Module.finrank ℚ ℚ⟮x⟯)
    (others : ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x →
      ∃ y : ℝ, y ∈ Set.Icc 0 W ∧ algebraMap L ℂ (τ x) = y) :
    variance x ≤ W^2/8 * (1+√(log (W/4) + 0.001)) + I^2 / Module.finrank ℚ ℚ⟮x⟯ := by
  let v := fun y : L => (algebraMap L ℂ y).re
  let S := (conjugates x).erase x
  have ho (y) (hy : y ∈ S) : v y ∈ Set.Icc 0 W ∧ algebraMap L ℂ y = ↑(v y) := by
    obtain ⟨hn,hy'⟩ := mem_erase.mp hy
    obtain ⟨τ,_,rfl⟩ := mem_image.mp hy'
    obtain ⟨t,ht,ht'⟩ := others τ hn
    simp [v, ht', ht]
  have hr (y) (hy : y ∈ conjugates x) : algebraMap L ℂ y = ↑(v y) := by
    by_cases h : y = x
    · simp [h,v,hI]
    exact (ho y (mem_erase.mpr ⟨h,hy⟩)).2
  have inj : Set.InjOn v (conjugates x) := by
    intro y hy z hz e
    apply (algebraMap L ℂ).injective
    rw [hr y hy, hr z hz, e]
  have hd : 0 ≤ ∑ y ∈ conjugates x, ∑ z ∈ conjugates x, log |v y - v z| := by
    refine (log_discriminant hx).trans_eq (sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_)
    rw [map_sub, hr y hy, hr z hz, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hi' := self_mem_conjugates x
  have hlog := log_erase _ hi' v (I := I) hd (by
    intro y hy
    have hn : v x ≠ v y := fun e => (mem_erase.mp hy).1
      (inj hi' (mem_erase.mp hy).2 e).symm
    apply log_le_log (abs_pos.mpr (sub_ne_zero.mpr hn))
    obtain ⟨hl,hu⟩ := (ho y hy).1
    rw [show v x = I by simp [v,hI], abs_of_nonneg (by linarith : 0 ≤ I - v y)]
    linarith)
  have hm : 1000000 ≤ S.card := by
    unfold S
    rw [card_erase_of_mem hi', conjugates_card]
    omega
  have hs := LogKernel.midpoint S v hw hwi hi hm (fun y hy => (ho y hy).1)
    (inj.mono (show (S : Set L) ⊆ (conjugates x) from fun _ h => (mem_erase.mp h).2)) hlog
  rw [← conjugates_card] at he ⊢
  have hp : (0 : ℝ) < (conjugates x).card := by exact_mod_cast (show 0 < (conjugates x).card by omega)
  apply le_of_mul_le_mul_left _ hp
  refine (variance_le_orbit x (W/2)).trans ?_
  rw [← add_sum_erase _ _ hi', hI, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_add, mul_div_cancel₀ _ hp.ne', add_comm _ (I^2)]
  apply add_le_add (by nlinarith)
  refine le_trans (le_of_eq ?_) (hs.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (erase_subset x (conjugates x)))) (by positivity)))
  refine sum_congr rfl fun y hy => ?_
  rw [(ho y hy).2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Equation (4) in the compact range, in the large-degree branch. -/
theorem compact_variance (hx : IsIntegral ℤ x) (hI : algebraMap L ℂ x = I)
    (hw : 4 ≤ W) (hwi : W ≤ I) (hl : 21/4 ≤ I) (hi : I ≤ 60)
    (he : 40000 * I^2 < (Module.finrank ℚ ℚ⟮x⟯ : ℝ))
    (others : ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x →
      ∃ y : ℝ, y ∈ Set.Icc 0 W ∧ algebraMap L ℂ (τ x) = y) :
    variance x ≤ 0.001 + min (W^2/4) (W^2/8 * (1+√(log (W/4) + 0.001))) := by
  have hd : (1000000 : ℝ) < Module.finrank ℚ ℚ⟮x⟯ := by nlinarith
  have hε : I^2 / (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≤ 0.001 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < Module.finrank ℚ ℚ⟮x⟯)]
    nlinarith
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_min <;> rw [sub_le_iff_le_add]
  · exact ((exceptional_variance hI (by linarith) hwi others).trans
    (add_le_add le_rfl hε))
  · exact ((energy_variance hx hI hw hwi hi (by exact_mod_cast hd) others).trans
    (add_le_add le_rfl hε))
