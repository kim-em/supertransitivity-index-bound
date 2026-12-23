module
public import SpectralBounds.Index.PrimeProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Reciprocal totients. Adding a new prime to the partial Euler product
only changes multiples of that prime. Divide those indices by p to bound
the extra contribution by 1/(p(p-1)) times the previous sum. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Real

def correction (p : ℕ) := ((p:ℝ)-1)⁻¹

def partialWeight (S : Finset ℕ) (n : ℕ) :=
  (n:ℝ)⁻¹ * ∏ p ∈ S, (1 + if p ∣ n then correction p else 0)

variable {S : Finset ℕ} {n p M : ℕ}

theorem correction_pos (h : 2 ≤ p) : 0 ≤ correction p := by
  have a : (2:ℝ) ≤ p := by exact_mod_cast h
  exact inv_nonneg.mpr (by linarith)

theorem weight_pos (pr : ∀ p ∈ S, Nat.Prime p) (n : ℕ) : 0 ≤ partialWeight S n := by
  apply mul_nonneg (by positivity)
  apply prod_nonneg
  intro p hp
  have h := correction_pos (pr p hp).two_le
  split <;> linarith

theorem weight_mul (pr : ∀ p ∈ S, Nat.Prime p) (hp : p.Prime) (out : p ∉ S) (n : ℕ) :
    partialWeight S (p*n) = (p:ℝ)⁻¹ * partialWeight S n := by
  have e (q) (hq : q ∈ S) : q ∣ p*n ↔ q ∣ n := by
    have h : ¬q ∣ p := fun h => out (((Nat.dvd_prime hp).mp h).resolve_left (pr q hq).ne_one ▸ hq)
    rw [(pr q hq).dvd_mul,or_iff_right h]
  unfold partialWeight
  rw [Nat.cast_mul,mul_inv, mul_assoc]
  congr 1
  congr 1
  apply prod_congr rfl
  intro q hq
  simp only [e q hq]

theorem sum_multiples (pr : ∀ p ∈ S, Nat.Prime p) (hp : p.Prime) (out : p ∉ S) (M : ℕ) :
    ∑ n ∈ Icc 1 M with p ∣ n, partialWeight S n ≤
      (p:ℝ)⁻¹ * ∑ n ∈ Icc 1 M, partialWeight S n := by
  let T := (Icc 1 M).filter (fun n => p ∣ n)
  have sub : T.image (fun n => n/p) ⊆ Icc 1 M := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨hn,hp'⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo hp') hp.pos,(Nat.div_le_self _ _).trans hi⟩
  have inj : Set.InjOn (fun n => n/p) T := by
    intro n hn m hm e
    have a := congrArg (fun x => p*x) e
    simpa only [Nat.mul_div_cancel' (mem_filter.mp hn).2,Nat.mul_div_cancel' (mem_filter.mp hm).2] using a
  rw [Finset.mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun i => (p:ℝ)⁻¹ * partialWeight S i) (fun i _ _ => mul_nonneg (by positivity) (weight_pos pr i)))
  rw [sum_image inj]
  refine le_of_eq (sum_congr rfl fun n hn => ?_)
  have h := weight_mul pr hp out (n/p)
  rwa [Nat.mul_div_cancel' (mem_filter.mp hn).2] at h

theorem prime_sum_bound (M : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    ∑ n ∈ Icc 1 M, partialWeight S n ≤
      (∏ p ∈ S, (1 + correction p * (p:ℝ)⁻¹)) * ∑ i ∈ Icc 1 M, (i:ℝ)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simp [partialWeight]
  | @insert p S out ih =>
    have hp := pr p (mem_insert_self _ _)
    have hs : ∀ q ∈ S, Nat.Prime q := fun q hq => pr q (mem_insert_of_mem hq)
    have hc := correction_pos hp.two_le
    have a := mul_le_mul_of_nonneg_left (sum_multiples hs hp out M) hc
    have e (n : ℕ) : partialWeight (insert p S) n =
        partialWeight S n + correction p * (if p ∣ n then partialWeight S n else 0) := by
      unfold partialWeight
      rw [prod_insert out]
      split <;> ring
    simp_rw [e]
    rw [sum_add_distrib,← Finset.mul_sum,← sum_filter,prod_insert out,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih hs)
      (show 0 ≤ 1+correction p*(p:ℝ)⁻¹ by positivity))
    linarith only [a]

theorem correction_sum (M : ℕ) (hm : 1 ≤ M) :
    ∑ p ∈ Icc 2 M, correction p * (p:ℝ)⁻¹ = 1-(M:ℝ)⁻¹ := by
  induction M,hm using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [show Icc 2 (j+1) = insert (j+1) (Icc 2 j) by ext; simp; omega,
      sum_insert (by simp),ih,correction,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    have hj' : 0 < (j:ℝ) := by positivity
    field_simp
    ring

theorem prime_cost (hm : 1 ≤ M) (sub : S ⊆ Icc 2 M) :
    ∏ p ∈ S, (1 + correction p * (p:ℝ)⁻¹) ≤ 3 := by
  have pos (p) (h : p ∈ Icc 2 M) : 0 ≤ correction p * (p:ℝ)⁻¹ :=
    mul_nonneg (correction_pos (mem_Icc.mp h).1) (by positivity)
  apply le_trans _ exp_one_lt_three.le
  apply le_trans _ (exp_le_exp.mpr (show ∑ p ∈ S, correction p * (p:ℝ)⁻¹ ≤ 1 from
    (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => pos p hp)).trans
      ((correction_sum M hm).le.trans (sub_le_self _ (by positivity)))))
  rw [exp_sum]
  exact prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (pos p (sub hp)))
    (fun _ _ => by rw [add_comm]; exact add_one_le_exp _)

theorem full_weight (hn : 1 ≤ n) (sub : n.primeFactors ⊆ S) (pr : ∀ p ∈ S, Nat.Prime p) :
    partialWeight S n = (n.totient:ℝ)⁻¹ := by
  have eq : (∏ p ∈ S, (1 + if p ∣ n then correction p else 0)) =
      ∏ p ∈ n.primeFactors, (1-(p:ℝ)⁻¹)⁻¹ := by
    rw [← prod_subset sub (f := fun p => 1 + if p ∣ n then correction p else 0) (by
      intro p hp h
      have nd : ¬p ∣ n := fun hd => h (Nat.mem_primeFactors.mpr ⟨pr p hp,hd,by omega⟩)
      simp [nd])]
    apply prod_congr rfl
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (pr p (sub hp)).two_le
    have h0 : 0 < (p:ℝ) := by linarith
    have h1 : 0 < (p:ℝ)-1 := by linarith
    rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp),correction]
    field_simp
    ring
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [partialWeight,eq,prod_inv_distrib,prime_density hn,inv_div,← mul_div_assoc,inv_mul_cancel₀ h,one_div]

theorem reciprocal_totients (hm : 1 ≤ M) :
    ∑ n ∈ Icc 1 M, (n.totient:ℝ)⁻¹ ≤ 3*(1+log M) := by
  let S := (Icc 2 M).filter Nat.Prime
  have pr (p) (hp : p ∈ S) := (mem_filter.mp hp).2
  have sub (n) (hn : n ∈ Icc 1 M) : n.primeFactors ⊆ S := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.two_le,
      (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Icc.mp hn).2⟩,h⟩
  apply le_trans _ ((prime_sum_bound M S pr).trans
    (mul_le_mul (prime_cost hm (filter_subset _ _)) (harmonic_upper hm)
      (sum_nonneg fun _ _ => by positivity) (by norm_num)))
  exact le_of_eq (sum_congr rfl fun n hn => (full_weight (mem_Icc.mp hn).1 (sub n hn) pr).symm)

end SpectralBounds.Arithmetic
