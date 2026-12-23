module
public import SpectralBounds.Cyclotomic.Regroup
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset
open scoped Classical

variable {L : Type*} [Field L] [NumberField L] {m p N : ℕ} [NeZero m] [NeZero p]

def charge (x : L) := if x = 0 then (0 : ℝ) else meanSq x - 1/2

theorem charge_le (x : L) : charge x ≤ meanSq x := by
  unfold charge
  split
  · exact meanSq_nonneg _
  · linarith

omit [NeZero p] in
theorem charge_sum {x : L} (hx : x ≠ 0) (c : Fin p → L) (he : ∑ i, meanSq (c i) = meanSq x)
    (hi : IsIntegral ℤ x) : ∑ i, charge (c i) ≤ charge x := by
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    have := meanSq_one_le hi hx
    simp [h] at he
    linarith
  have h := sum_le_sum (s := univ.erase j) fun i _ => charge_le (c i)
  rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _), he,
    show charge (c j) = _ from ite_eq_right hj] at h
  rw [charge, ite_eq_right hx]
  linarith

variable [NeZero N] [IsCyclotomicExtension {N} ℚ L]

set_option maxHeartbeats 1000000 in
include N in
theorem peel_repeat (hn : m*p ∣ N) (hp : p ∣ m)
    {ξ x : L} (hξ : IsPrimitiveRoot ξ (m*p)) (hx : x ∈ rootRing ξ) (hne : x ≠ 0) :
    ∃ c : Fin p → L, (∀ i, c i ∈ rootRing (ξ^p)) ∧
      x = ∑ i, c i * ξ^i.val ∧ (∀ i, meanSq (c i) ≤ meanSq x) ∧
      ∑ i, charge (c i) ≤ charge x := by
  have hζ : IsPrimitiveRoot (ξ^m) p := by
    simpa [Nat.mul_div_cancel_left _ (NeZero.pos m)] using
      hξ.pow_of_dvd (NeZero.ne m) (dvd_mul_right m p)
  obtain ⟨c,hc⟩ := regroup hξ hζ hx
  have e := repeated_digit hn hp hξ (fun i => (c i).val) (fun i => (c i).property)
  rw [← hc] at e
  refine ⟨fun i => (c i).val, fun i => (c i).property, hc, fun i => ?_,
    charge_sum hne _ e (rootRing_integral hξ hx)⟩
  exact (single_le_sum (f := fun j => meanSq (c j).val)
    (fun _ _ => meanSq_nonneg _) (mem_univ i)).trans_eq e

set_option maxHeartbeats 1000000 in
include N in
theorem peel_last (hn : m*p ∣ N) (hp : p.Prime) (hmp : m.Coprime p)
    {ξ x : L} (hξ : IsPrimitiveRoot ξ (m*p)) (hx : x ∈ rootRing ξ) (hne : x ≠ 0)
    (small : 4 * meanSq x < p) :
    ∃ c : Fin p → L, (∀ i, c i ∈ rootRing (ξ^p)) ∧
      x = ∑ i, c i * (ξ^m)^i.val ∧ (∀ i, meanSq (c i) ≤ meanSq x) ∧
      ∑ i, charge (c i) ≤ charge x := by
  have hζ : IsPrimitiveRoot (ξ^m) p := by
    simpa [Nat.mul_div_cancel_left _ (NeZero.pos m)] using
      hξ.pow_of_dvd (NeZero.ne m) (dvd_mul_right m p)
  obtain ⟨c,hc⟩ := regroup (α := ξ^m) hξ (hζ.pow_of_coprime m hmp) hx
  have hη := base_primitive hξ
  have e := last_digit hn hp hmp hη.pow_eq_one hζ (fun i => (c i).val) (fun i => (c i).property)
  rw [← hc] at e
  have cost (b : rootRing (ξ^p)) (hb : b ≠ 0) : 1 ≤ meanSq b.val :=
    meanSq_one_le (rootRing_integral hη b.property) (fun h => hb (Subtype.ext h))
  obtain ⟨b,hb,hs⟩ := majority_step (fun y : rootRing (ξ^p) => meanSq (y.val : L)) c (meanSq_zero (L := L))
    (fun y => meanSq_neg y.val) cost (meanSq_one_le (rootRing_integral hξ hx) hne)
    (by simpa using small) (by rw [Fintype.card_fin]; exact e.le)
  refine ⟨fun i => (c i - b).val, fun i => (c i - b).property, ?_, hb, ?_⟩
  · have hzero : ∑ i : Fin p, (ξ^m)^i.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (ξ^m)^i)]
      exact hζ.geom_sum_eq_zero hp.one_lt
    change x = ∑ i, ((c i).val - b.val) * (ξ^m)^i.val
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hzero, mul_zero, sub_zero, hc]
  · rw [show charge x = meanSq x - 1/2 from ite_eq_right hne]
    apply le_trans _ hs
    refine sum_le_sum fun i _ => ?_
    have h : (c i - b).val = 0 ↔ c i = b :=
      ⟨fun h => sub_eq_zero.mp (Subtype.ext h), fun h => by rw [h, sub_self]; rfl⟩
    by_cases ei : c i = b
    · rw [charge, ite_eq_left (h.mpr ei), ite_eq_left ei]
    · rw [charge, ite_eq_right (mt h.mp ei), ite_eq_right ei]

end SpectralBounds.Arithmetic
