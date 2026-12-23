module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Explicit totient estimates for orbit counting and large conductors.
Both statements are given with integer powers to avoid fractional powers. -/
@[expose] public section
namespace SpectralBounds.Arithmetic
open Finset

private theorem exception_bound (S : Finset ℕ) (p : ℕ) {c : ℝ} (h : 1 ≤ c) :
    ∏ x ∈ S, (if x = p then c else 1) ≤ c := by
  rw [prod_ite_eq' S p (fun _ => c)]
  split <;> simp_all

private theorem prime_fourth {p : ℕ} (hp : p.Prime) :
    (p:ℝ)^3 ≤ (if p = 2 then (8:ℝ) else 1) * (if p = 3 then 2 else 1) *
      ((p-1 : ℕ):ℝ)^4 := by
  have h := hp.two_le
  rcases eq_or_ne p 2 with rfl|h2
  · norm_num
  rcases eq_or_ne p 3 with rfl|h3
  · norm_num
  have hi : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  rw [ite_eq_right h2,ite_eq_right h3,Nat.cast_sub (by omega),Nat.cast_one]
  have a : 0 ≤ (p:ℝ)-4 := sub_nonneg.mpr hi
  linarith only [a,sq_nonneg ((p:ℝ)-4),pow_nonneg a 3,pow_nonneg a 4]

private theorem prime_second {p : ℕ} (hp : p.Prime) :
    4*(p:ℝ) ≤ (if p = 2 then (8:ℝ) else 1) * (if p = 3 then 3 else 1) *
      (if p = 5 then 3/2 else 1) * ((p-1 : ℕ):ℝ)^2 := by
  have h := hp.two_le
  rcases eq_or_ne p 2 with rfl|h2
  · norm_num
  rcases eq_or_ne p 3 with rfl|h3
  · norm_num
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  rcases eq_or_ne p 5 with rfl|h5
  · norm_num
  have hi : (6:ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  rw [ite_eq_right h2,ite_eq_right h3,ite_eq_right h5,Nat.cast_sub (by omega),Nat.cast_one]
  linarith only [hi,sq_nonneg ((p:ℝ)-6)]

theorem totient_bounds {a : ℕ} (ha : 0 < a) :
    (a:ℝ)^3 ≤ 16*(a.totient:ℝ)^4 ∧
    (4:ℝ)^a.primeFactors.card * a ≤ 36*(a.totient:ℝ)^2 := by
  let S := a.primeFactors
  let P := ∏ p ∈ S, p
  let Q := ∏ p ∈ S, (p-1)
  let b := a / P
  have ha' : b * P = a := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd a)
  have hφ : b * Q = a.totient := (Nat.totient_eq_div_primeFactors_mul a).symm
  have hb : (1:ℝ) ≤ b := by
    have : 0 < b*P := ha'.symm ▸ ha
    exact_mod_cast (Nat.pos_of_mul_pos_right this)
  have a1 : (a:ℝ) = (b:ℝ)*P := by exact_mod_cast ha'.symm
  have a2 : (a.totient:ℝ) = (b:ℝ)*Q := by exact_mod_cast hφ.symm
  have f : (P:ℝ)^3 ≤ 16*(Q:ℝ)^4 := by
    have h := prod_le_prod₀ (s := S) (f := fun p : ℕ => (p:ℝ)^3)
      (fun p _ => by positivity) (fun p hp => prime_fourth (Nat.prime_of_mem_primeFactors hp))
    simp only [prod_mul_distrib,prod_pow] at h
    unfold P Q
    rw [Nat.cast_prod,Nat.cast_prod]
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (16:ℝ) = 8*2 by norm_num]
    exact mul_le_mul (exception_bound S 2 (by norm_num)) (exception_bound S 3 (by norm_num))
      (prod_nonneg fun _ _ => by split <;> norm_num) (by norm_num)
  have g : (4:ℝ)^S.card * P ≤ 36*(Q:ℝ)^2 := by
    have h := prod_le_prod₀ (s := S) (f := fun p : ℕ => 4*(p:ℝ))
      (fun p _ => by positivity) (fun p hp => prime_second (Nat.prime_of_mem_primeFactors hp))
    simp only [prod_mul_distrib,prod_pow,prod_const] at h
    unfold P Q
    rw [Nat.cast_prod,Nat.cast_prod]
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (36:ℝ) = 8*3*(3/2) by norm_num]
    apply mul_le_mul _ (exception_bound S 5 (by norm_num))
      (prod_nonneg fun _ _ => by split <;> norm_num) (by norm_num)
    exact mul_le_mul (exception_bound S 2 (by norm_num)) (exception_bound S 3 (by norm_num))
      (prod_nonneg fun _ _ => by split <;> norm_num) (by norm_num)
  constructor
  · rw [a1,a2,mul_pow,mul_pow]
    calc
      _ ≤ (b:ℝ)^4 * (16*(Q:ℝ)^4) := by gcongr; norm_num
      _ = _ := by ring
  · change (4:ℝ)^S.card * (a:ℝ) ≤ _
    rw [a1,a2,mul_pow,← mul_assoc,mul_comm _ (b:ℝ),mul_assoc]
    calc
      _ ≤ (b:ℝ)^2 * (36*(Q:ℝ)^2) := mul_le_mul (by nlinarith) g (by positivity) (by positivity)
      _ = _ := by ring

end SpectralBounds.Arithmetic
