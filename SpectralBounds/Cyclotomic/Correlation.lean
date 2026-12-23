module
public import SpectralBounds.Cyclotomic.Digits
public import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith

/-! A simple averaging argument for the correlation between two columns.
Among the substitutions with exponents 1 + mt at most one is not a unit. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset ZMod
open scoped Classical

variable {L : Type*} [Field L] [NumberField L] {N m p B P : ℕ}
  [NeZero N] [NeZero m] [NeZero p]

def fixingRoot (β : L) : Subgroup (L ≃ₐ[ℚ] L) where
  carrier := {τ | τ β = β}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g (h β) = β
    rw [show h β = β from hh]
    exact hg
  inv_mem' := by
    intro g hg
    exact g.symm_apply_eq.mpr (Eq.symm hg)

def fiberSum (β : L) (σ : L →ₐ[ℚ] ℂ) (x : L) := ∑ τ : fixingRoot β, σ (τ.val x)

theorem fiberSum_inv (β : L) (σ : L →ₐ[ℚ] ℂ) (x : L) (g : L ≃ₐ[ℚ] L) (hg : g β = β) :
    fiberSum β σ (g x) = fiberSum β σ x := by
  exact Fintype.sum_equiv (Equiv.mulRight (⟨g,hg⟩ : fixingRoot β)) _ _ fun τ => rfl

theorem fiberSum_le (β : L) (σ : L →ₐ[ℚ] ℂ) {x : L} (hx : x^N = 1) :
    ‖fiberSum β σ x‖ ≤ Fintype.card (fixingRoot β) := by
  unfold fiberSum
  apply (norm_sum_le _ _).trans
  have he (τ : fixingRoot β) : ‖σ (τ.val x)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, ← map_pow, hx, map_one, map_one])
      (NeZero.ne N)
  simp [he]

omit [NeZero m] [NeZero p] in
theorem exception_unique (hp : p.Prime) (i j : Fin p)
    (hi : p ∣ 1+m*i.val) (hj : p ∣ 1+m*j.val) : i = j := by
  have hn : ¬ p ∣ m := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h i.val)).mpr hi)
  have hu := (isUnit_iff_coprime m p).mpr (hp.coprime_iff_not_dvd.mpr hn).symm
  have h : ((↑(1+m*i.val) : ZMod p)) = ↑(1+m*j.val) := by
    rw [(natCast_eq_zero_iff _ _).mpr hi, (natCast_eq_zero_iff _ _).mpr hj]
  push_cast at h
  have e := hu.mul_right_inj.mp (add_left_cancel h)
  apply Fin.ext
  simpa only [val_natCast_of_lt i.isLt, val_natCast_of_lt j.isLt]
    using congrArg ZMod.val e

omit [NeZero m] [NeZero p] in
theorem fiberSum_zero (β : L) (σ : L →ₐ[ℚ] ℂ) {x : L}
    (hp : p.Prime) (hx : IsPrimitiveRoot (x^m) p) :
    ∑ t : Fin p, fiberSum β σ (x^(1+m*t.val)) = 0 := by
  unfold fiberSum
  rw [sum_comm]
  apply sum_eq_zero
  intro τ _
  have he : ∑ t : Fin p, x^(1+m*t.val) = 0 := by
    simp_rw [pow_add, pow_one, pow_mul]
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (x^m)^i),
      hx.geom_sum_eq_zero hp.one_lt, mul_zero]
  rw [← map_sum, ← map_sum, he, map_zero, map_zero]

variable [IsCyclotomicExtension {N} ℚ L]

include N in
/-- Averaging one prime step either cancels completely or leaves a single exceptional term. -/
theorem fiber_step_exact {β x : L} (σ : L →ₐ[ℚ] ℂ)
    (hd : m*p ∣ N) (hp : p.Prime) (hb : β^m = 1) (hx : IsPrimitiveRoot (x^m) p) :
    fiberSum β σ x = 0 ∨ ∃ i : Fin p, p ∣ 1+m*i.val ∧
      (p-1 : ℕ) • fiberSum β σ x = -fiberSum β σ (x^(1+m*i.val)) := by
  have hx' : x^(m*p) = 1 := by rw [pow_mul, hx.pow_eq_one]
  have he (t : Fin p) (ht : ¬ p ∣ 1+m*t.val) :
      fiberSum β σ (x^(1+m*t.val)) = fiberSum β σ x := by
    obtain ⟨τ,hτ⟩ := lift_power (L := L) hd (1+m*t.val) (Nat.coprime_mul_iff_right.mpr
      ⟨by simp [Nat.coprime_add_mul_left_left], (hp.coprime_iff_not_dvd.mpr ht).symm⟩)
    rw [← hτ x hx']
    apply fiberSum_inv
    rw [hτ β (by rw [pow_mul, hb, one_pow]), pow_add, pow_one, pow_mul, hb, one_pow, mul_one]
  have hs := fiberSum_zero β σ hp hx
  by_cases hu : ∃ i : Fin p, p ∣ 1+m*i.val
  · obtain ⟨i,hi⟩ := hu
    refine Or.inr ⟨i,hi,?_⟩
    have hsum : ∑ t ∈ univ.erase i, fiberSum β σ (x^(1+m*t.val)) =
        ∑ _t ∈ univ.erase i, fiberSum β σ x :=
      sum_congr rfl fun t ht => he t (fun h => (mem_erase.mp ht).1 (exception_unique hp t i h hi))
    rw [sum_erase_eq_sub (mem_univ _), hs, zero_sub, sum_const, card_erase_of_mem
      (mem_univ _), card_univ, Fintype.card_fin] at hsum
    exact hsum.symm
  · push Not at hu
    simp_rw [fun t => he t (hu t), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact Or.inl ((mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero))

include N in
theorem fiber_step {β : L} (σ : L →ₐ[ℚ] ℂ) {x : L}
    (hd : m*p ∣ N) (hp : p.Prime) (hb : β^m = 1) (hx : IsPrimitiveRoot (x^m) p)
    (hP : primorial P ∣ m) :
    P * ‖fiberSum β σ x‖ ≤ (Fintype.card (fixingRoot β) : ℝ) := by
  have hx' : x^(m*p) = 1 := by rw [pow_mul, hx.pow_eq_one]
  rcases fiber_step_exact σ hd hp hb hx with h | ⟨i,hi,e⟩
  · simp [h]
  · have hl : P < p := by
      by_contra! h
      have hd' := (hp.dvd_primorial_iff.mpr h).trans hP
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd' i.val)).mpr hi)
    have hen := congrArg norm e
    rw [nsmul_eq_mul, norm_mul, Complex.norm_natCast, norm_neg] at hen
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show P ≤ p-1 by omega)) (norm_nonneg _)) ?_
    rw [hen]
    exact fiberSum_le β σ (N := m*p) (by rw [pow_right_comm, hx', one_pow])

include N in
theorem fiber_bound {β : L} (σ : L →ₐ[ℚ] ℂ) {x : L}
    (hB : primorial P ∣ B) (hd : B ∣ N) (hb : β ^ B = 1)
    (hx : x^N = 1) (hne : x ^ B ≠ 1) :
    P * ‖fiberSum β σ x‖ ≤ (Fintype.card (fixingRoot β) : ℝ) := by
  let d := orderOf (x ^ B)
  obtain ⟨r,hr⟩ := exists_eq_mul_right_of_dvd hd
  have hdr : d ∣ r := orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, ← hr, hx])
  have hn : d ≠ 1 := mt orderOf_eq_one_iff.mp hne
  obtain ⟨p,hp,q,hq⟩ := Nat.exists_prime_and_dvd hn
  rw [mul_comm p] at hq
  have hN : B*q*p ∣ N := by
    rw [mul_assoc, ← hq, hr]
    exact Nat.mul_dvd_mul_left _ hdr
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (B*q) := ⟨(Nat.pos_of_dvd_of_pos
    ((dvd_mul_right _ p).trans hN) (NeZero.pos N)).ne'⟩
  have hprim : IsPrimitiveRoot (x^(B*q)) p := by
    rw [pow_mul]
    have : NeZero q := ⟨right_ne_zero_of_mul (NeZero.ne (B*q))⟩
    have h : IsPrimitiveRoot (x^B) (q*p) := hq ▸ IsPrimitiveRoot.orderOf _
    simpa [Nat.mul_div_cancel_left _ (NeZero.pos q)] using
      h.pow_of_dvd (NeZero.ne q) (dvd_mul_right q p)
  exact fiber_step σ hN hp (by rw [pow_mul, hb, one_pow]) hprim (hB.trans (dvd_mul_right _ q))

end SpectralBounds.Arithmetic
