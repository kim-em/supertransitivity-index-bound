module
public import SpectralBounds.Fourier.Totient
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Counting positive integers up to a real cutoff by sieving out one
prime at a time. Each additional prime at most doubles the rounding error. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset

def survivors (S : Finset ℕ) (x : ℝ) :=
  (Icc 1 ⌊x⌋₊).filter fun j => ∀ p ∈ S, ¬p ∣ j

theorem survives {S : Finset ℕ} {x : ℝ} (hx : 0 ≤ x) {j : ℕ} :
    j ∈ survivors S x ↔ (1 ≤ j ∧ (j:ℝ) ≤ x) ∧ ∀ p ∈ S, ¬p ∣ j := by
  simp only [survivors,mem_filter,mem_Icc,Nat.le_floor_iff hx]

theorem remove_prime {S : Finset ℕ} (pr : ∀ q ∈ S, Nat.Prime q)
    {p : ℕ} (hp : Nat.Prime p) (out : p ∉ S) {x : ℝ} (hx : 0 ≤ x) :
    (survivors (insert p S) x).card + (survivors S (x/p)).card = (survivors S x).card := by
  have hp' := hp.pos
  have hpr : 0 < (p:ℝ) := by positivity
  have h0 : 0 ≤ x/p := by positivity
  have a : survivors (insert p S) x = (survivors S x).filter (fun j => ¬p ∣ j) := by
    ext j
    simp only [mem_filter,survives hx,forall_mem_insert]
    tauto
  have b : (survivors S (x/p)).card = ((survivors S x).filter (fun j => p ∣ j)).card := by
    refine card_bij (fun j _ => j*p) ?_ ?_ ?_
    · intro j hj
      obtain ⟨⟨lo,hi⟩,good⟩ := (survives h0).mp hj
      refine mem_filter.mpr ⟨(survives hx).mpr ⟨⟨Nat.mul_pos lo hp',?_⟩,?_⟩,dvd_mul_left _ _⟩
      · rw [Nat.cast_mul]; exact (le_div_iff₀ hpr).mp hi
      · intro q hq h
        have qpr := pr q hq
        rcases qpr.dvd_mul.mp h with h|h
        · exact good q hq h
        · exact out ((Nat.dvd_prime hp).mp h |>.resolve_left qpr.ne_one ▸ hq)
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp' e
    · intro j hj
      obtain ⟨m,dv⟩ := mem_filter.mp hj
      obtain ⟨l,rfl⟩ := dv
      obtain ⟨⟨lo,hi⟩,good⟩ := (survives hx).mp m
      refine ⟨l,(survives h0).mpr ⟨⟨Nat.pos_of_mul_pos_left lo,?_⟩,?_⟩,mul_comm _ _⟩
      · rw [Nat.cast_mul,mul_comm] at hi
        exact (le_div_iff₀ hpr).mpr hi
      · intro q hq h
        exact good q hq (dvd_mul_of_dvd_right h p)
  rw [a,b,add_comm]
  exact card_filter_add_card_filter_not _

theorem discrepancy (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) (x : ℝ) (hx : 0 ≤ x) :
    |((survivors S x).card:ℝ) - x * ∏ p ∈ S, (1-(p:ℝ)⁻¹)| ≤ 2^S.card := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    simp [survivors,Nat.card_Icc]
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le hx,Nat.lt_floor_add_one x]
  | @insert p S out ih =>
    have hp := pr p (mem_insert_self _ _)
    have hs : ∀ q ∈ S, Nat.Prime q := fun q hq => pr q (mem_insert_of_mem hq)
    have a := ih hs x hx
    have b := ih hs (x/p) (div_nonneg hx (Nat.cast_nonneg _))
    have c := congrArg (fun j : ℕ => (j:ℝ)) (remove_prime hs hp out hx)
    rw [Nat.cast_add] at c
    rw [prod_insert out,card_insert_of_notMem out,pow_succ]
    simp only [div_eq_mul_inv,abs_le] at a b c ⊢
    constructor <;> linarith only [a,b,c]

theorem prime_density {a : ℕ} (ha : 0 < a) :
    (∏ p ∈ a.primeFactors, (1-(p:ℝ)⁻¹)) = (a.totient:ℝ)/a := by
  have h := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors a)
  push_cast at h
  rw [eq_div_iff (by positivity : 0 < (a:ℝ)).ne',mul_comm]
  exact h.symm

theorem large_error {a : ℕ} (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) (large : 1 ≤ y^2*a) :
    (2:ℝ)^a.primeFactors.card ≤ 6*y*a.totient := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,mul_comm a.primeFactors.card, pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (a:ℝ))
  apply (totient_bounds ha).2.trans
  linarith only [mul_le_mul_of_nonneg_right large (sq_nonneg (a.totient:ℝ))]

end SpectralBounds.Arithmetic
