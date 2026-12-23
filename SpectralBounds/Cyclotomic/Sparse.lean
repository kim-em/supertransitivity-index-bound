module
public import SpectralBounds.Cyclotomic.Peel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset
open scoped Classical

variable {L : Type*} [Field L] [NumberField L] {B n m p N : ℕ} {x β : L}

/-- A sum in distinct cosets of the group of B-th roots of unity.
The coefficient ring stays fixed while the modulus decreases. -/
structure Sparse (B n : ℕ) (β x : L) where
  ι : Type
  finite : Fintype ι
  z : ι → L
  c : ι → L
  root : ∀ i, z i ^ n = 1
  distinct : Function.Injective fun i => z i ^ B
  coeff : ∀ i, c i ∈ rootRing β
  nz : ∀ i, c i ≠ 0
  expansion : x = ∑ i, c i * z i
  size : (Fintype.card ι : ℝ) ≤ 2 * charge x

attribute [instance] Sparse.finite

namespace Sparse

def empty (β : L) (B n : ℕ) : Sparse B n β 0 where
  ι := Empty
  finite := inferInstance
  z := Empty.elim
  c := Empty.elim
  root := by simp
  distinct := by intro i; cases i
  coeff := by simp
  nz := by simp
  expansion := by simp
  size := by simp [charge]

def single [NeZero B] (hβ : IsPrimitiveRoot β B) (hx : x ∈ rootRing β) (hne : x ≠ 0) :
    Sparse B B β x where
  ι := Unit
  finite := inferInstance
  z := fun _ => 1
  c := fun _ => x
  root := by simp
  distinct := Function.injective_of_subsingleton _
  coeff := fun _ => hx
  nz := fun _ => hne
  expansion := by simp
  size := by
    simp [charge,hne]
    linarith [meanSq_one_le (rootRing_integral hβ hx) hne]

variable [NeZero m] [NeZero p]

def join (hm : B ∣ m) {α : L} (ha : IsPrimitiveRoot (α^m) p)
    {y : Fin p → L} (he : x = ∑ i, y i * α^i.val)
    (hc : ∑ i, charge (y i) ≤ charge x)
    (s : ∀ i, Sparse B m β (y i)) : Sparse B (m*p) β x where
  ι := Σ i, (s i).ι
  finite := inferInstance
  z := fun ⟨i,j⟩ => (s i).z j * α^i.val
  c := fun ⟨i,j⟩ => (s i).c j
  root := by
    rintro ⟨i,j⟩
    change ((s i).z j * α^i.val) ^ (m*p) = 1
    rw [mul_pow, pow_mul, (s i).root, one_pow, one_mul, pow_right_comm, pow_mul,
      ha.pow_eq_one, one_pow]
  distinct := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    change ((s i).z j * α^i.val)^B = ((s k).z l * α^k.val)^B at e
    have h : ((s i).z j * α^i.val)^m = ((s k).z l * α^k.val)^m := by
      obtain ⟨d,hd⟩ := hm
      exact (show ∀ a b : L, a^B = b^B → a^m = b^m from fun a b hab => by
        rw [hd, pow_mul, pow_mul, hab]) _ _ e
    rw [mul_pow, mul_pow, (s i).root, (s k).root, one_mul, one_mul,
      pow_right_comm α i.val, pow_right_comm α k.val] at h
    obtain rfl : i = k := Fin.ext (ha.pow_inj i.isLt k.isLt h)
    rw [mul_pow, mul_pow] at e
    have hn : α ≠ 0 := fun h0 => ha.ne_zero (NeZero.ne p) (by simp [h0, NeZero.ne m])
    obtain rfl := (s i).distinct (mul_right_cancel₀ (pow_ne_zero B (pow_ne_zero _ hn)) e)
    rfl
  coeff := fun ⟨i,j⟩ => (s i).coeff j
  nz := fun ⟨i,j⟩ => (s i).nz j
  expansion := by
    rw [he, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    refine Eq.trans (congrArg (· * α^i.val) (s i).expansion) ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  size := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    exact sum_le_sum fun i _ => (s i).size

end Sparse

variable [NeZero N] [IsCyclotomicExtension {N} ℚ L]

include N in
theorem sparse_expansion [NeZero B] (hβ : IsPrimitiveRoot β B)
    {n : ℕ} [hnz : NeZero n] (hn : n ∣ N) (hb : B ∣ n) {ξ : L}
    (hξ : IsPrimitiveRoot ξ n) (hx : x ∈ rootRing ξ)
    (big : ∀ p : ℕ, p.Prime → ¬ p ∣ B → 4 * meanSq x < p) :
    Nonempty (Sparse B n β x) := by
  revert hnz hn hb ξ x
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hnz hn hb ξ hξ hx big
    by_cases hzero : x = 0
    · subst x
      exact ⟨Sparse.empty β B n⟩
    by_cases he : B = n
    · subst n
      obtain ⟨i,_,hi⟩ := hβ.eq_pow_of_pow_eq_one hξ.pow_eq_one
      have hsub : rootRing ξ ≤ rootRing β := by
        apply Algebra.adjoin_le
        intro y hy
        rw [Set.mem_singleton_iff.mp hy, ← hi]
        exact (rootRing β).pow_mem (Algebra.self_mem_adjoin_singleton ℤ _) i
      exact ⟨Sparse.single hβ (hsub hx) hzero⟩
    obtain ⟨t,ht⟩ := exists_eq_mul_right_of_dvd hb
    obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by
      intro h
      apply he
      rw [ht,h,mul_one])
    have en : n = B*r*p := by rw [ht,hr,mul_comm p,mul_assoc]
    clear ht
    subst n
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (B*r) := ⟨left_ne_zero_of_mul (NeZero.ne (B*r*p))⟩
    have hlt := lt_mul_of_one_lt_right (NeZero.pos (B*r)) hp.one_lt
    have aux {α : L} (ha : IsPrimitiveRoot (α^(B*r)) p)
        (c : Fin p → L) (hc : ∀ i, c i ∈ rootRing (ξ^p))
        (eq : x = ∑ i, c i * α^i.val) (bound : ∀ i, meanSq (c i) ≤ meanSq x)
        (sum : ∑ i, charge (c i) ≤ charge x) : Nonempty (Sparse B (B*r*p) β x) := by
      have step (i : Fin p) := ih _ hlt ((dvd_mul_right _ p).trans hn)
        (dvd_mul_right B r) (base_primitive hξ) (hc i)
        (fun q hq hB => lt_of_le_of_lt (by linarith [bound i]) (big q hq hB))
      exact ⟨Sparse.join (dvd_mul_right B r) ha eq sum (fun i => (step i).some)⟩
    have hζ : IsPrimitiveRoot (ξ^(B*r)) p := by
      simpa [Nat.mul_div_cancel_left _ (NeZero.pos (B*r))] using
        hξ.pow_of_dvd (NeZero.ne (B*r)) (dvd_mul_right (B*r) p)
    by_cases hpm : p ∣ B*r
    · obtain ⟨c,hc,e,b,s⟩ := peel_repeat hn hpm hξ hx hzero
      exact aux hζ c hc e b s
    · have hco := (hp.coprime_iff_not_dvd.mpr hpm).symm
      have hsmall := big p hp (fun h => hpm (dvd_mul_of_dvd_left h r))
      obtain ⟨c,hc,e,b,s⟩ := peel_last hn hp hco hξ hx hzero hsmall
      exact aux (hζ.pow_of_coprime _ hco) c hc e b s

end SpectralBounds.Arithmetic
