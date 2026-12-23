module
public import SpectralBounds.Fourier.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open ZMod Real

variable {a : ℕ} [NeZero a]

theorem small_turns (x : ZMod a) (hx : 2*x.val ≤ a) :
    turns (stdAddChar x) = (x.val : ℝ) / a := by
  have ha := NeZero.pos a
  let t : ℝ := 2*π*x.val/a
  have ht : 0 ≤ t := by unfold t; positivity
  have hπ : t ≤ π := by
    rw [show t = 2*π*x.val/a from rfl, div_le_iff₀ (by positivity)]
    have h : (2:ℝ)*x.val ≤ a := by exact_mod_cast hx
    linarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  have he : stdAddChar x = Complex.exp ((t : ℂ) * Complex.I) := by
    conv_lhs => rw [← natCast_zmod_val x, ← Int.cast_natCast, stdAddChar_coe]
    unfold t
    push_cast
    congr 1
    ring
  rw [turns, he, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I
    (show t ∈ Set.Ioc (-π) π from ⟨(neg_lt_zero.mpr pi_pos).trans_le ht,hπ⟩),
    abs_of_nonneg ht]
  unfold t
  field_simp

def signed (u : (ZMod a)ˣ) : Bool × ℕ :=
  if 2 * (u : ZMod a).val ≤ a then (true, (u : ZMod a).val)
  else (false, (-(u : ZMod a)).val)

theorem signed_inj : Function.Injective (signed (a := a)) := by
  intro x y h
  unfold signed at h
  split_ifs at h <;> simp only [Prod.mk.injEq, true_and, false_and, Bool.false_eq_true,
    Bool.true_eq_false] at h
  · exact Units.ext (val_injective a h)
  · exact Units.ext (neg_injective (val_injective a h))

theorem signed_dist (u : (ZMod a)ˣ) :
    turns (stdAddChar (u : ZMod a)) = ((signed u).2 : ℝ) / a := by
  unfold signed
  split_ifs with h
  · exact small_turns _ h
  · have hn : NeZero (u : ZMod a) := ⟨fun e => by simp [e] at h⟩
    have hs : 2 * (-(u : ZMod a)).val ≤ a := by
      rw [val_neg_of_ne_zero]
      omega
    simpa [turns, AddChar.map_neg_eq_inv] using small_turns (-(u : ZMod a)) hs

theorem signed_coprime (u : (ZMod a)ˣ) : (signed u).2.Coprime a := by
  rw [← isUnit_iff_coprime]
  unfold signed
  split_ifs <;> simp only [natCast_zmod_val]
  · exact u.isUnit
  · exact u.isUnit.neg

theorem signed_pos (ha : 1 < a) (u : (ZMod a)ˣ) : 1 ≤ (signed u).2 := by
  have h := signed_coprime u
  by_contra! hn
  rw [show (signed u).2 = 0 by omega, Nat.coprime_zero_left] at h
  omega

theorem signed_prime (u : (ZMod a)ˣ) (p : ℕ) (hp : p ∈ a.primeFactors) :
    ¬ p ∣ (signed u).2 := fun h => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactors hp, h, Nat.dvd_of_mem_primeFactors hp⟩ (signed_coprime u)

end SpectralBounds.Arithmetic
