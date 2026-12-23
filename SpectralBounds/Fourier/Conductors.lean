module
public import SpectralBounds.Index.Reciprocal
public import SpectralBounds.Fourier.ArcCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Collect all orders for a given inflated character before summing
over characters. The conductor is fixed throughout each inner sum. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Real

theorem multiples_cost (M f : ℕ) (hf : 1 ≤ f) :
    ∑ a ∈ Icc 1 M with f ∣ a, (f:ℝ)/a.totient ≤
      (f:ℝ)/f.totient * ∑ b ∈ Icc 1 (M/f), (b.totient:ℝ)⁻¹ := by
  have eq : (∑ a ∈ Icc 1 M with f ∣ a, (f:ℝ)/a.totient) =
      ∑ b ∈ Icc 1 (M/f), (f:ℝ)/(f*b).totient := by
    symm
    refine sum_bij (fun b _ => f*b) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hf h) ?_ (by intros; rfl)
    · intro b hb
      obtain ⟨lo,hi⟩ := mem_Icc.mp hb
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hf lo,?_⟩,dvd_mul_right _ _⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hf).mp hi
    · intro a ha
      obtain ⟨h,⟨b,rfl⟩⟩ := mem_filter.mp ha
      obtain ⟨lo,hi⟩ := mem_Icc.mp h
      exact ⟨b,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left lo,
        (Nat.le_div_iff_mul_le hf).mpr (by rwa [mul_comm])⟩,rfl⟩
  rw [eq,Finset.mul_sum]
  apply sum_le_sum
  intro b hb
  have ht : 0 < (f.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hf
  have hu : 0 < (b.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hb).1
  have h : (f.totient:ℝ)*b.totient ≤ (f*b).totient := by
    exact_mod_cast Nat.totient_super_multiplicative f b
  rw [← div_eq_mul_inv,div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h

theorem conductor_cost {M : ℝ} (hm : 1 ≤ M) (f : ℕ) (hf : 1 ≤ f) :
    ∑ a ∈ Icc 1 ⌊M⌋₊ with f ∣ a, (f:ℝ)/a.totient ≤ 3/2*(2+log M)^2 := by
  apply (multiples_cost _ _ hf).trans
  let B := ⌊M⌋₊/f
  by_cases hb : B = 0
  · change (f:ℝ)/f.totient * (∑ b ∈ Icc 1 B, (b.totient:ℝ)⁻¹) ≤ _
    rw [hb,show Icc 1 (0:ℕ) = ∅ by decide,sum_empty,mul_zero]
    positivity
  have hb' := Nat.one_le_iff_ne_zero.mpr hb
  have ht : 0 < (f.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hf
  have h1 : (f:ℝ)/f.totient ≤ 2*(1+log f) := (div_le_iff₀ ht).mpr (totient_log hf)
  have h2 : (f:ℝ)*B ≤ M := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr (Nat.mul_div_le ⌊M⌋₊ f)).trans (Nat.floor_le (by linarith))
  have h3 := log_le_log (by positivity : 0 < (f:ℝ)*B) h2
  rw [log_mul (by positivity) (by positivity)] at h3
  have lf := log_nonneg (by exact_mod_cast hf : (1:ℝ) ≤ f)
  have lb := log_nonneg (by exact_mod_cast hb' : (1:ℝ) ≤ B)
  apply le_trans (mul_le_mul h1 (reciprocal_totients hb') (sum_nonneg fun _ _ => by positivity)
    (by positivity))
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 2+log f+log B)
    (show 2+log f+log B ≤ 2+log M by linarith) 2
  linarith only [sq,sq_nonneg (log f-log B)]

/-- (F3) from orthogonality at individual orders, using the same index
set of characters and the same conductor function at every order. -/
theorem orbit_squares {χ : Type*} [Fintype χ] (f : χ → ℕ) (pos : ∀ c, 1 ≤ f c)
    {M E : ℝ} (hm : 1 ≤ M) (size : Fintype.card χ ≤ E)
    (A : ℂ → ℂ) (order : ℂ → ℕ) (low : Finset ℂ)
    (lo : ∀ z ∈ low, 1 ≤ order z ∧ (order z:ℝ) ≤ M)
    (orth : ∀ a ∈ Icc 1 ⌊M⌋₊, (∑ z ∈ low with order z = a, ‖A z‖^2) ≤
      ∑ c : χ with f c ∣ a, (f c:ℝ)/a.totient) :
    ∑ z ∈ low, ‖A z‖^2 ≤ 3/2*E*(2+log M)^2 := by
  have maps : Set.MapsTo order low (Icc 1 ⌊M⌋₊ : Finset ℕ) :=
    fun z hz => mem_Icc.mpr ⟨(lo z hz).1,Nat.le_floor (lo z hz).2⟩
  rw [← sum_fiberwise_of_maps_to maps]
  apply (sum_le_sum orth).trans
  simp_rw [sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _c : χ, 3/2*(2+log M)^2 := by
      refine sum_le_sum fun c _ => ?_
      rw [← sum_filter]
      exact conductor_cost hm (f c) (pos c)
    _ = 3/2*(Fintype.card χ:ℝ)*(2+log M)^2 := by rw [sum_const,card_univ,nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

end SpectralBounds.Arithmetic
