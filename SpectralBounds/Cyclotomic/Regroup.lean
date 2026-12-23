module
public import SpectralBounds.Cyclotomic.Digits
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Polynomial
open scoped Classical

variable {L : Type*} [Field L] {m p : ℕ} [NeZero m] [NeZero p]

def rootRing (ξ : L) := Algebra.adjoin ℤ ({ξ} : Set L)

theorem rootRing_integral {ξ x : L} (hξ : IsPrimitiveRoot ξ m) (hx : x ∈ rootRing ξ) :
    IsIntegral ℤ x := by
  unfold rootRing at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.mp hy]
    exact hξ.isIntegral (NeZero.pos m)
  | algebraMap i => exact isIntegral_algebraMap
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂

omit [NeZero m] in
theorem base_primitive {ξ : L} (hξ : IsPrimitiveRoot ξ (m*p)) :
    IsPrimitiveRoot (ξ^p) m := by
  simpa [Nat.mul_div_cancel _ (NeZero.pos p)] using hξ.pow_of_dvd (NeZero.ne p) (dvd_mul_left p m)

theorem single_digit {ξ α : L} (hξ : IsPrimitiveRoot ξ (m*p))
    (hα : IsPrimitiveRoot (α^m) p) (n : ℕ) :
    ∃ i : Fin p, ∃ b : rootRing (ξ^p), ξ^n = b.val * α^i.val := by
  have hp : ((ξ^n)^m)^p = 1 := by rw [← pow_mul, pow_right_comm, hξ.pow_eq_one, one_pow]
  obtain ⟨i,hi,he⟩ := hα.eq_pow_of_pow_eq_one hp
  have hne : α ≠ 0 := by
    intro e
    have h := hα.ne_zero (NeZero.ne p)
    simp [e, NeZero.ne m] at h
  have hq : (ξ^n / α^i)^m = 1 := by
    rw [div_pow, pow_right_comm α, he, div_self (pow_ne_zero m (pow_ne_zero n (hξ.ne_zero (NeZero.ne _))))]
  obtain ⟨j,_,hj⟩ := (base_primitive hξ).eq_pow_of_pow_eq_one hq
  refine ⟨⟨i,hi⟩, ⟨(ξ^p)^j, (rootRing (ξ^p)).pow_mem
    (Algebra.self_mem_adjoin_singleton ℤ _) j⟩, ?_⟩
  exact ((eq_div_iff (pow_ne_zero i hne)).mp hj).symm

theorem regroup {ξ α x : L} (hξ : IsPrimitiveRoot ξ (m*p))
    (hα : IsPrimitiveRoot (α^m) p) (hx : x ∈ rootRing ξ) :
    ∃ c : Fin p → rootRing (ξ^p), x = ∑ i, (c i).val * α^i.val := by
  choose i b hb using single_digit hξ hα
  unfold rootRing at hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨f,rfl⟩ := hx
  let s := range (f.natDegree+1)
  refine ⟨fun j => ∑ n ∈ s with i n = j, f.coeff n • b n, ?_⟩
  change aeval ξ f = _
  rw [aeval_eq_sum_range]
  change _ = ∑ j : Fin p, (rootRing (ξ^p)).val (∑ n ∈ s with i n = j, f.coeff n • b n) * α^j.val
  simp only [map_sum, map_zsmul, sum_mul]
  rw [← sum_fiberwise_of_maps_to (s := s) (t := univ) (g := i)
    (fun _ _ => mem_univ _) (fun n => f.coeff n • ξ^n)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun n hn => ?_
  rw [hb, (mem_filter.mp hn).2, smul_mul_assoc]
  rfl

end SpectralBounds.Arithmetic
