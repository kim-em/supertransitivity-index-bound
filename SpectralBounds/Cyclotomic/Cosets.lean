module
public import SpectralBounds.Cyclotomic.Sparse
public import SpectralBounds.Cyclotomic.Center
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset IsCyclotomicExtension
open scoped Classical

variable {L : Type*} [Field L] [NumberField L] {B N : ℕ} [NeZero B] [NeZero N] {β x : L}

structure CosetExpansion (B N : ℕ) (β x : L) where
  ι : Type
  finite : Fintype ι
  a : L
  constant : a ∈ rootRing β
  z : ι → L
  c : ι → L
  root : ∀ i, z i ^ N = 1
  distinct : Function.Injective fun i => z i ^ B
  nonconstant : ∀ i, z i ^ B ≠ 1
  coeff : ∀ i, c i ∈ rootRing β
  nz : ∀ i, c i ≠ 0
  expansion : x = a + ∑ i, c i * z i
  size : (Fintype.card ι : ℝ) ≤ 2 * (variance x + 1/4) - 1

attribute [instance] CosetExpansion.finite

omit [NeZero N] in
def Sparse.restore (hβ : IsPrimitiveRoot β B) (hn : ∀ z : ℤ, x ≠ z)
    (s : Sparse B N β (x - round (centroid x))) : CosetExpansion B N β x where
  ι := ↥(univ.filter fun i => s.z i ^ B ≠ 1)
  finite := inferInstance
  a := round (centroid x) + ∑ i with s.z i ^ B = 1, s.c i * s.z i
  constant := by
    apply (rootRing β).add_mem ((rootRing β).intCast_mem _)
    refine (rootRing β).sum_mem fun i hi => (rootRing β).mul_mem (s.coeff i) ?_
    obtain ⟨j,_,hj⟩ := hβ.eq_pow_of_pow_eq_one (mem_filter.mp hi).2
    rw [← hj]
    exact (rootRing β).pow_mem (Algebra.self_mem_adjoin_singleton ℤ _) j
  z i := s.z i.val
  c i := s.c i.val
  root i := s.root i.val
  distinct := s.distinct.comp Subtype.val_injective
  nonconstant i := (mem_filter.mp i.property).2
  coeff i := s.coeff i.val
  nz i := s.nz i.val
  expansion := by
    let t := univ.filter fun i => s.z i ^ B ≠ 1
    change x = _ + (∑ i : ↥t, s.c i.val * s.z i.val)
    rw [add_assoc, show (∑ i : ↥t, s.c i.val * s.z i.val) =
      ∑ i ∈ t, s.c i * s.z i from t.sum_attach (fun j => s.c j * s.z j)]
    unfold t
    rw [sum_filter_add_sum_filter_not (p := fun i => s.z i ^ B = 1), ← s.expansion]
    rw [add_comm, sub_add_cancel]
  size := by
    have h := s.size
    rw [charge, ite_eq_right (sub_ne_zero.mpr (hn _))] at h
    apply le_trans (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective))
    linarith [round_bound x]

/-- The sparse expansion for a cyclotomic integer outside ℤ.
The ambient modulus may be any multiple of the primorial. -/
theorem coset_expansion [IsCyclotomicExtension {N} ℚ L] (P : ℕ)
    (hp : 4 * (variance x + 1/4) ≤ P) (hd : primorial P ∣ N)
    (hx : IsIntegral ℤ x) (hn : ∀ z : ℤ, x ≠ z)
    (hβ : IsPrimitiveRoot β (primorial P)) :
    Nonempty (CosetExpansion (primorial P) N β x) := by
  have : NeZero (primorial P) := ⟨(primorial_pos P).ne'⟩
  have hξ := zeta_spec N ℚ L
  have hy : x ∈ rootRing (zeta N ℚ L) := by
    obtain ⟨y,hy⟩ := (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hξ).isIntegral_iff.mp hx
    exact hy ▸ y.property
  have hz := (rootRing (zeta N ℚ L)).sub_mem hy
    ((rootRing (zeta N ℚ L)).intCast_mem (round (centroid x)))
  refine ⟨Sparse.restore hβ hn (sparse_expansion hβ (dvd_refl N) hd hξ hz ?_).some⟩
  intro p hprime he
  have hlt : (P:ℝ) < p := by exact_mod_cast lt_of_not_ge (mt hprime.dvd_primorial_iff.mpr he)
  linarith [round_bound x]

end SpectralBounds.Arithmetic
