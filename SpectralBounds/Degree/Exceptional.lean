module
public import SpectralBounds.Degree.LinearTest
public import SpectralBounds.Fourier.Atoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset IntermediateField Real
open scoped Classical

variable {L : Type*} [Field L] [NumberField L] [Algebra L ℂ] {x : L}
  {I W : ℝ}

/-- With one exceptional conjugate, comparison to the midpoint of the
ordinary interval bounds the variance. -/
theorem exceptional_variance [IsGalois ℚ L] (hI : algebraMap L ℂ x = I)
    (hw : 0 ≤ W) (hw' : W ≤ I)
    (others : ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x →
      ∃ y : ℝ, y ∈ Set.Icc 0 W ∧ algebraMap L ℂ (τ x) = y) :
    variance x ≤ W^2/4 + I^2 / Module.finrank ℚ ℚ⟮x⟯ := by
  let H := fixingRoot x
  let e := (Normal.algHomEquivAut ℚ ℂ L).symm
  have h (τ : L ≃ₐ[ℚ] L) : ‖e τ x - (↑(W/2) : ℂ)‖^2 ≤
      W^2/4 + (if τ ∈ H then I^2 else 0) := by
    change ‖algebraMap L ℂ (τ x) - _‖^2 ≤ _
    by_cases ht : τ ∈ H
    · rw [ite_eq_left ht, show τ x = x from ht, hI, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg hw (hw.trans hw')]
    · obtain ⟨y,⟨hy,hy'⟩,he⟩ := others τ ht
      rw [ite_eq_right ht, he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg hy (sub_nonneg.mpr hy')]
  have hsum := sum_le_sum (s := univ) fun τ _ => h τ
  have hc : ((univ : Finset (L ≃ₐ[ℚ] L)).filter (· ∈ H)).card = Fintype.card H := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => by simp))
  rw [Equiv.sum_comp e (fun σ => ‖σ x - (↑(W/2) : ℂ)‖^2), sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul, ← sum_filter, sum_const, hc, nsmul_eq_mul] at hsum
  have hidx : (H.index : ℝ) * Fintype.card H = Fintype.card (L ≃ₐ[ℚ] L) := by
    exact_mod_cast (show H.index * Fintype.card H = Fintype.card (L ≃ₐ[ℚ] L) by
      simpa [Nat.card_eq_fintype_card] using H.index_mul_card)
  have he : (0 : ℝ) < H.index := by exact_mod_cast H.index_pos
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixing_simple]
  apply le_trans (le_add_of_nonneg_right (sq_nonneg (centroid x - W/2)))
  rw [← translate_variance, ← Fintype.card_congr e, div_le_iff₀ (by positivity)]
  refine hsum.trans (le_of_eq ?_)
  change _ = (W^2/4 + I^2/H.index) * _
  rw [← hidx]
  field_simp

theorem small_degree {E : ℝ} (hi : 60 ≤ I) (he : E ≤ 40000 * I^2) :
    E ≤ Real.exp (3*I) := by
  have hi' : 0 < I := by linarith
  calc
    _ ≤ (40*I)^3 := by nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg I)]
    _ ≤ Real.exp (I/2)^3 := pow_le_pow_left₀ (by positivity) (exp_half hi).le _
    _ ≤ _ := by rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr; norm_num; linarith

theorem linear_scale (hi : 60 ≤ I) (hw : 0 < W) (hw' : W ≤ 2 + 1.0001 * √I) :
    W ≤ I ∧ W^2/4 + 1/40000 + 1/4 ≤ 41/100 * I ∧ 2*I ≤ (2/W * I - 1)^2 := by
  have hi' : 0 ≤ I := by linarith
  have hs := sq_sqrt hi'
  have h0 := sqrt_nonneg I
  have h1 : 7.74 ≤ √I := by nlinarith
  have h2 : W ≤ 1.26 * √I := by linarith
  have h3 : 1.43 * √I ≤ 2/W * I - 1 := by
    rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hw]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1.43 * √I + 1),
      mul_le_mul_of_nonneg_right h1 h0]
  exact ⟨by nlinarith, by nlinarith [pow_le_pow_left₀ hw.le h2 2],
    by nlinarith [pow_le_pow_left₀ (by positivity) h3 2]⟩

/-- The linear test with an adjustable cutoff, retaining the primorial factor. -/
theorem exceptional_primorial {N P : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ L]
    (hd : primorial P ∣ N) (hp : 4*(W^2/4+1/40000+1/4) ≤ P)
    (hi : 60 ≤ I) (hx : IsIntegral ℤ x)
    (hI : algebraMap L ℂ x = I) (hw : 0 < W) (hw' : W ≤ 2 + 1.0001 * √I)
    (others : ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x →
      ∃ y : ℝ, y ∈ Set.Icc 0 W ∧ algebraMap L ℂ (τ x) = y) :
    (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≤ 40000 * I^2 ∨
    (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≤ 10*I * primorial P := by
  have := IsCyclotomicExtension.isGalois {N} ℚ L
  by_cases he : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≤ 40000 * I^2
  · exact Or.inl he
  right
  push Not at he
  have hn (z : ℤ) : x ≠ z := by
    intro ez
    have ht : fixingRoot x = ⊤ := by
      apply top_unique
      intro τ _
      change τ x = x
      rw [ez, map_intCast]
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixing_simple, ht,
      Subgroup.index_top, Nat.cast_one] at he
    nlinarith
  obtain ⟨hwi,hv,hy⟩ := linear_scale hi hw hw'
  have hfrac : I^2 / Module.finrank ℚ ℚ⟮x⟯ ≤ 1/40000 := by
    rw [div_le_iff₀ (by linarith [sq_nonneg I] : 0 < (Module.finrank ℚ ℚ⟮x⟯ : ℝ))]
    linarith
  have hv' : variance x + 1/4 ≤ 41/100 * I := by
    linarith [exceptional_variance hI hw.le hwi others]
  let σ := IsScalarTower.toAlgHom ℚ L ℂ
  have eq (z : L) (y : ℝ) (hz : algebraMap L ℂ z = y) :
      ‖(↑(2/W) : ℂ) * σ z + (-1)‖ = |2/W*y - 1| := by
    change ‖(↑(2/W) : ℂ) * algebraMap L ℂ z + (-1)‖ = _
    rw [hz, ← Complex.ofReal_mul, ← sub_eq_add_neg, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply linear_primorial hi σ (↑(2/W)) (-1) hx hn hv' _ hd
  · rw [eq x I hI, sq_abs]; exact hy
  · intro τ ht
    obtain ⟨y,⟨hy,hy'⟩,hz⟩ := others τ ht
    rw [eq _ y hz, abs_le, div_mul_eq_mul_div]
    constructor
    · linarith [show 0 ≤ 2*y/W by positivity]
    · rw [sub_le_iff_le_add, div_le_iff₀ hw]; linarith
  · linarith [exceptional_variance hI hw.le hwi others]

/-- Large-index degree estimate from the exceptional-conjugate interval. -/
theorem exceptional_degree {N : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ L]
    (hd : primorial ⌈164/100*I⌉₊ ∣ N) (hi : 60 ≤ I) (hx : IsIntegral ℤ x)
    (hI : algebraMap L ℂ x = I) (hw : 0 < W) (hw' : W ≤ 2 + 1.0001 * √I)
    (others : ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x →
      ∃ y : ℝ, y ∈ Set.Icc 0 W ∧ algebraMap L ℂ (τ x) = y) :
    (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≤ Real.exp (3*I) := by
  have hp : 4*(W^2/4+1/40000+1/4) ≤ (⌈164/100*I⌉₊:ℝ) := by
    linarith [(linear_scale hi hw hw').2.1, Nat.le_ceil (164/100*I)]
  rcases exceptional_primorial hd hp hi hx hI hw hw' others with h|h
  · exact small_degree hi h
  · apply degree_large hi h le_rfl
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 164/100*I by linarith)]

section
variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {x : L}

/-- The large-index conclusion from the twist formula and the interval for
the other conjugates. It suffices to know the interval under the negation
of the conclusion, as in the proof by contradiction in the article. -/
theorem exceptional_index {N k : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ L]
    {ι : Type*} [Fintype ι] (D : TwistData ι N k (I-1))
    (hd : primorial ⌈164/100*I⌉₊ ∣ N) (hi : 60 ≤ I) (hx : IsIntegral ℤ x)
    (hI : algebraMap L ℂ x = I)
    (field : ∀ i, ∃ w : L, w ∈ ℚ⟮x⟯ ∧ algebraMap L ℂ w = (D.w i : ℂ))
    (others : Real.exp (6*I) ≤ (k:ℝ)+1 → ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x →
      ∃ y : ℝ, y ∈ Set.Icc 0 (2 + 1.0001 * √I) ∧ algebraMap L ℂ (τ x) = y) :
    (k:ℝ) + 1 < Real.exp (6*I) := by
  by_contra! h
  have hk : 0 < k := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_add] at h
    exact (Real.one_lt_exp_iff.mpr (by linarith : 0 < 6*I)).not_ge h
  exact (D.large_index L ℚ⟮x⟯ field hi hk
    (exceptional_degree hd hi hx hI (by positivity) le_rfl (others h))).not_ge h

end

end SpectralBounds.Arithmetic
