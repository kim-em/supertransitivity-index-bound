module
public import SpectralBounds.Cyclotomic.PrimeSplit
import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Tactic.Ring

/-! Remove a single prime factor of the modulus. Repeated primes give
a complete Fourier sum. The last copy gives the sum with frequency zero
omitted. Both calculations take place in the same ambient number field. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset ZMod IsCyclotomicExtension Polynomial
open scoped Classical

variable {L : Type*} [Field L] [NumberField L] {N m p : ℕ}
  [NeZero N] [NeZero m] [NeZero p] [IsCyclotomicExtension {N} ℚ L]

include N in
theorem lift_power {d : ℕ} [NeZero d] (hd : d ∣ N) (k : ℕ) (hk : k.Coprime d) :
    ∃ τ : L ≃ₐ[ℚ] L, ∀ y : L, y^d = 1 → τ y = y^k := by
  obtain ⟨u,hu⟩ := unitsMap_surjective hd (unitOfCoprime k hk)
  let e := autEquivPow L (cyclotomic.irreducible_rat (NeZero.pos N))
  refine ⟨e.symm u, fun y hy => ?_⟩
  have hN : y^N = 1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hy).trans hd)
  rw [autEquivPow_apply_of_pow_eq_one L (cyclotomic.irreducible_rat (NeZero.pos N)) _ hN]
  change y ^ (e (e.symm u) : ZMod N).val = _
  rw [e.apply_symm_apply, pow_eq_pow_mod _ hy, pow_eq_pow_mod k hy]
  have h := congrArg Units.val hu
  rw [unitsMap_val, ← natCast_val, coe_unitOfCoprime, natCast_eq_natCast_iff] at h
  exact congrArg (y ^ ·) h

theorem fixed_digit {η : L} (τ : L ≃ₐ[ℚ] L) (h : τ η = η)
    {x : L} (hx : x ∈ Algebra.adjoin ℤ ({η} : Set L)) : τ x = x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => rwa [Set.mem_singleton_iff.mp hy]
  | algebraMap i => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  | mul _ _ _ _ h₁ h₂ => rw [map_mul, h₁, h₂]

include N in
theorem repeated_digit (hn : m*p ∣ N) (hp : p ∣ m)
    {ξ : L} (hξ : IsPrimitiveRoot ξ (m*p))
    (c : Fin p → L) (hc : ∀ i, c i ∈ Algebra.adjoin ℤ ({ξ^p} : Set L)) :
    ∑ i, meanSq (c i) = meanSq (∑ i, c i * ξ^i.val) := by
  have hζ : IsPrimitiveRoot (ξ^m) p := by
    simpa [Nat.mul_div_cancel_left _ (NeZero.pos m)] using
      hξ.pow_of_dvd (NeZero.ne m) (dvd_mul_right m p)
  let b := fun i : Fin p => c i * ξ^i.val
  have hb (i) : meanSq (b i) = meanSq (c i) := by
    apply meanSq_mul_root _ _ (p := m*p)
    rw [pow_right_comm, hξ.pow_eq_one, one_pow]
  simp_rw [← hb]
  apply full_split hζ b
  intro t
  have hm : (1+m*t.val).Coprime m := by simp [Nat.coprime_add_mul_left_left]
  obtain ⟨τ,hτ⟩ := lift_power (L := L) hn (1+m*t.val)
    (Nat.coprime_mul_iff_right.mpr ⟨hm,hm.of_dvd_right hp⟩)
  have he : τ (ξ^p) = ξ^p := by
    have h : (ξ^p)^m = 1 := by rw [← pow_mul, mul_comm, hξ.pow_eq_one]
    rw [hτ _ (by rw [pow_mul (ξ^p), h, one_pow]),
      pow_add, pow_one, pow_mul, h, one_pow, mul_one]
  refine ⟨τ, ?_⟩
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, fixed_digit τ he (hc i), map_pow, hτ ξ hξ.pow_eq_one,
    pow_add, pow_one, pow_mul, mul_pow, pow_right_comm (ξ^m)]
  exact (mul_assoc _ _ _).symm

include N in
theorem last_digit (hn : m*p ∣ N) (hp : p.Prime) (hmp : m.Coprime p)
    {η ζ : L} (hη : η^m = 1) (hζ : IsPrimitiveRoot ζ p)
    (c : Fin p → L) (hc : ∀ i, c i ∈ Algebra.adjoin ℤ ({η} : Set L)) :
    ∑ i, ∑ j, meanSq (c i - c j) = 2*((p:ℝ)-1)*meanSq (∑ i, c i * ζ^i.val) := by
  apply primitive_split hζ c
  intro t ht
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder hmp 1 t.val
  have hm : k.Coprime m := Nat.coprime_of_mul_modEq_one 1 (by simpa using hk)
  have hkp : k.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have h0 : p ∣ t.val := Nat.modEq_zero_iff_dvd.mp
      (hk'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    exact ht (Fin.ext (Nat.eq_zero_of_dvd_of_lt h0 t.isLt))
  obtain ⟨τ,hτ⟩ := lift_power (L := L) hn k (Nat.coprime_mul_iff_right.mpr ⟨hm,hkp⟩)
  have he : τ η = η := by
    rw [hτ _ (by rw [pow_mul, hη, one_pow]), pow_eq_pow_of_modEq hk hη, pow_one]
  have hz : τ ζ = ζ ^ t.val := by
    rw [hτ _ (by rw [mul_comm, pow_mul, hζ.pow_eq_one, one_pow]),
      pow_eq_pow_of_modEq hk' hζ.pow_eq_one]
  refine ⟨τ, ?_⟩
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, fixed_digit τ he (hc i), map_pow, hz, pow_right_comm]
end SpectralBounds.Arithmetic
