module

import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic

open Finset DirichletCharacter ZMod

variable {m p : ℕ} [NeZero m]

private theorem primitive_norm (χ : DirichletCharacter ℂ m) (h : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar‖ = Real.sqrt m := by
  have e := congrFun (dft_dft (χ : ZMod m → ℂ)) (-1)
  rw [show 𝓕 (χ : ZMod m → ℂ) = fun k => χ⁻¹ (-k) * gaussSum χ stdAddChar from
    funext h.fourierTransform_eq_inv_mul_gaussSum,
    dft_mul_const, dft_comp_neg] at e
  simp only [neg_neg] at e
  simp only [fourierTransform_eq_gaussSum_mulShift] at e
  rw [
    ← show ((-1 : (ZMod m)ˣ) : ZMod m) = -1 by simp, gaussSum_mulShift_eq] at e
  have en := congrArg norm e
  simp [gaussSum_inv_eq_conj] at en
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m), norm_nonneg (gaussSum χ stdAddChar), Real.sqrt_nonneg (m : ℝ)]

private theorem full_sum_zero [NeZero p] (hp : p.Prime) (χ : DirichletCharacter ℂ m) :
    ∑ x : ZMod (m*p), χ (castHom (dvd_mul_right m p) (ZMod m) x) * stdAddChar x = 0 := by
  let r := castHom (dvd_mul_right m p) (ZMod m)
  let f := fun x : ZMod (m*p) => χ (r x) * stdAddChar x
  have hn : stdAddChar (m : ZMod (m*p)) ≠ 1 := by
    unfold Ne
    rw [← (stdAddChar (N := m*p)).map_zero_eq_one, injective_stdAddChar.eq_iff,
      natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m) (lt_mul_of_one_lt_right
      (NeZero.pos _) hp.one_lt)
  have he : (∑ x, f x) * stdAddChar (m : ZMod (m*p)) = ∑ x, f x := by
    rw [sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight (m : ZMod (m*p))) _ _ fun x => ?_
    simp [f, AddChar.map_add_eq_mul, mul_assoc]
  exact (mul_eq_zero.mp (show (∑ x, f x) * (stdAddChar (m : ZMod (m*p)) - 1) = 0 by
    rw [mul_sub, he, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hn)

private theorem scaled_char [NeZero p] (k : ℕ) :
    stdAddChar ((↑(k*p)) : ZMod (m*p)) = stdAddChar (k : ZMod m) := by
  rw [← Int.cast_natCast (R := ZMod (m*p)) (k*p), ← Int.cast_natCast (R := ZMod m) k, stdAddChar_coe, stdAddChar_coe]
  push_cast
  congr 1
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp

private theorem multiples_sum [NeZero p] (χ : DirichletCharacter ℂ m) :
    ∑ x : ZMod (m*p) with p ∣ x.val,
      χ (castHom (dvd_mul_right m p) (ZMod m) x) * stdAddChar x =
      χ (p : ZMod m) * gaussSum χ stdAddChar := by
  let i := fun y : ZMod m => (↑(y.val*p) : ZMod (m*p))
  have hv (y : ZMod m) : (i y).val = y.val*p :=
    val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right y.val_lt (NeZero.pos p))
  unfold gaussSum
  rw [mul_sum]
  symm
  apply sum_bij (fun y _ => i y)
  · intro y _
    simp [hv]
  · intro y _ z _ e
    apply val_injective m
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos p) (by rw [← hv, ← hv, e])
  · intro x hx
    obtain ⟨k,hk⟩ := (mem_filter.mp hx).2
    rw [mul_comm p k] at hk
    have hkm : k < m := Nat.lt_of_mul_lt_mul_right (by rw [← hk]; exact x.val_lt)
    exact ⟨↑k, mem_univ _, by apply val_injective (m*p); rw [hv, val_natCast_of_lt hkm, hk]⟩
  · intro y _
    dsimp only [i]
    rw [scaled_char, natCast_zmod_val, map_natCast (castHom (dvd_mul_right m p) (ZMod m)), Nat.cast_mul, natCast_zmod_val, map_mul]
    ring

/-- Raising the level by one prime removes exactly the multiples of that prime
from a complete sum which vanishes by translation. -/
theorem gauss_prime_step [NeZero p] (hp : p.Prime) (χ : DirichletCharacter ℂ m) :
    gaussSum (changeLevel (dvd_mul_right m p) χ) stdAddChar =
      -(χ (p : ZMod m) * gaussSum χ stdAddChar) := by
  rw [← multiples_sum, eq_neg_iff_add_eq_zero, gaussSum, sum_filter,
    ← sum_add_distrib]
  refine Eq.trans ?_ (full_sum_zero hp χ)
  apply sum_congr rfl
  intro x _
  have hx : IsUnit x ↔ x.val.Coprime m ∧ ¬p ∣ x.val := by
    rw [← hp.coprime_iff_not_dvd, @Nat.coprime_comm p x.val, ← Nat.coprime_mul_iff_right,
      ← isUnit_iff_coprime, natCast_zmod_val]
  by_cases h : p ∣ x.val
  · rw [ite_eq_left h, MulChar.map_nonunit _ (fun e => (hx.mp e).2 h), zero_mul, zero_add]
  rw [ite_eq_right h, add_zero]
  by_cases hu : IsUnit x
  · exact congrArg (· * stdAddChar x) (changeLevel_eq_cast_of_dvd χ _ hu.unit)
  have hr : ¬IsUnit (castHom (dvd_mul_right m p) (ZMod m) x) := by
    rw [← natCast_zmod_val x, map_natCast, isUnit_iff_coprime]
    exact fun hc => hu (hx.mpr ⟨hc,h⟩)
  rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hr]

theorem norm_changeLevel_le {n : ℕ} [hnz : NeZero n] (hd : m ∣ n)
    (χ : DirichletCharacter ℂ m) :
    ‖gaussSum (changeLevel hd χ) stdAddChar‖ ≤ ‖gaussSum χ stdAddChar‖ := by
  revert hnz hd
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnz hd
    by_cases he : m = n
    · subst n
      rw [changeLevel_self]
    obtain ⟨t, ht⟩ := exists_eq_mul_right_of_dvd hd
    obtain ⟨p, hp, b, hb⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by
      rintro rfl
      simp_all)
    have hn : n = m*b*p := by rw [ht, hb, mul_comm p, mul_assoc]
    clear ht
    subst n
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (m*b) := ⟨left_ne_zero_of_mul (NeZero.ne (m*b*p))⟩
    have hlt := lt_mul_of_one_lt_right (NeZero.pos (m*b)) hp.one_lt
    rw [changeLevel_trans χ (dvd_mul_right m b) (dvd_mul_right (m*b) p),
      gauss_prime_step hp, norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans
      (ih _ hlt (dvd_mul_right m b))

/-- The modulus in the Gauss estimate can be replaced by the conductor. -/
theorem norm_gauss_le (χ : DirichletCharacter ℂ m) :
    ‖gaussSum χ stdAddChar‖ ≤ Real.sqrt χ.conductor := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := norm_changeLevel_le χ.conductor_dvd_level χ.primitiveCharacter
  rwa [changeLevel_primitiveCharacter, primitive_norm _ χ.primitiveCharacter_isPrimitive] at h

omit [NeZero m] in
/-- The bound for a column indexed by a character of level `m`, evaluated
at a primitive additive character of any level divisible by its conductor. -/
theorem column_norm {a : ℕ} [NeZero a] (χ : DirichletCharacter ℂ m)
    (ha : χ.conductor ∣ a) (u : (ZMod a)ˣ) :
    ‖gaussSum (changeLevel ha χ.primitiveCharacter) (stdAddChar.mulShift u)‖ ≤
      Real.sqrt χ.conductor := by
  rw [gaussSum_mulShift_eq, norm_mul, unit_norm_eq_one, one_mul]
  have h := norm_gauss_le (changeLevel ha χ.primitiveCharacter)
  rwa [conductor_changeLevel, show χ.primitiveCharacter.conductor = χ.conductor from
    χ.primitiveCharacter_isPrimitive] at h

open scoped ComplexConjugate

/-- Distinct characters give orthogonal Gauss sums as the primitive
additive character runs over the units. -/
theorem gauss_orth (χ ψ : DirichletCharacter ℂ m) (hne : χ ≠ ψ) :
    ∑ u : (ZMod m)ˣ, gaussSum χ (stdAddChar.mulShift u) *
      conj (gaussSum ψ (stdAddChar.mulShift u)) = 0 := by
  have hs : ∑ u : (ZMod m)ˣ, (χ⁻¹ * ψ) (u : ZMod m) = 0 := by
    refine Eq.trans ?_ (MulChar.sum_eq_zero_of_ne_one
      (show χ⁻¹ * ψ ≠ 1 from mt inv_mul_eq_one.mp hne))
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
    exact fun x hx => MulChar.map_nonunit _ (fun hu => hx ⟨hu.unit, rfl⟩)
  rw [← zero_mul (gaussSum χ stdAddChar * conj (gaussSum ψ stdAddChar)), ← hs, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [gaussSum_mulShift_eq, gaussSum_mulShift_eq, map_mul, MulChar.mul_apply]
  have hc : conj (ψ⁻¹ (u : ZMod m)) = ψ u := by
    simpa only [inv_inv, RCLike.star_def] using MulChar.star_apply' ψ⁻¹ (u : ZMod m)
  rw [hc]
  ring

omit [NeZero m] in
theorem column_orth {a : ℕ} [NeZero a] (ha : a ∣ m)
    (χ ψ : DirichletCharacter ℂ m) (hc : χ.conductor ∣ a) (hd : ψ.conductor ∣ a)
    (hne : χ ≠ ψ) :
    ∑ u : (ZMod a)ˣ, gaussSum (changeLevel hc χ.primitiveCharacter) (stdAddChar.mulShift u) *
      conj (gaussSum (changeLevel hd ψ.primitiveCharacter) (stdAddChar.mulShift u)) = 0 := by
  apply gauss_orth
  intro he
  apply hne
  have h := congrArg (changeLevel ha) he
  rwa [← changeLevel_trans, ← changeLevel_trans, changeLevel_primitiveCharacter,
    changeLevel_primitiveCharacter] at h

end SpectralBounds.Arithmetic
