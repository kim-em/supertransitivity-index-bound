module
public import SpectralBounds.Spectrum.Simples
import Mathlib.Tactic.Linarith

/-! Return of the last simple strand from multiplicity recursion. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Finset Real

/-- One shading. Multiplication by the sum of the two strands is symmetric
by reciprocity. Every occurrence of a simple has the same dimension and coefficient. -/
structure Branch (ι : Type*) (u v : ℝ) (s : ℕ) where
  words : (j : ℕ) → Word ι u v j
  m : ℕ → ι → ℕ
  mem : ∀ j i, i ∈ (words j).S ↔ 0 < m j i
  d : ι → ℝ
  weight : ∀ j i, i ∈ (words j).S → (words j).w i = m j i * d i
  coeff : ι → ℝ
  value : ∀ j i, i ∈ (words j).S → (words j).x i = coeff i
  A : ι → ι → ℕ
  symm : ∀ i r, A i r = A r i
  step : ∀ j, 1 ≤ j → ∀ r, ∑ i ∈ (words j).S, m j i * A i r =
    m (j+1) r + m (j-1) r
  simple : ∀ j, j ≤ s → ∑ i ∈ (words j).S, m j i ^ 2 = 1
  split : 2 ≤ ∑ i ∈ (words (s+1)).S, m (s+1) i ^ 2

variable {ι : Type*} {u v : ℝ} {s : ℕ} (B : Branch ι u v s)

theorem Branch.singleton (j : ℕ) (hj : j ≤ s) :
    ∃ r, (B.words j).S = {r} ∧ B.m j r = 1 := by
  have e := B.simple j hj
  have hc : (B.words j).S.card ≤ 1 := by
    calc
      _ = ∑ _i ∈ (B.words j).S, (1:ℕ) := by simp
      _ ≤ ∑ i ∈ (B.words j).S, B.m j i ^ 2 :=
        sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr
          (pow_ne_zero _ ((B.mem j i).mp hi).ne')
      _ = 1 := e
  have hne : (B.words j).S.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at e
  obtain ⟨r,hr⟩ := card_eq_one.mp (le_antisymm hc (card_pos.mpr hne))
  rw [hr,sum_singleton] at e
  exact ⟨r,hr,by nlinarith⟩

/-- The overlap with the previous strand contributes nonnegative terms. -/
theorem Branch.recurrence (hs : 1 ≤ s) {r : ι}
    (hr : (B.words s).S = {r}) (hm : B.m s r = 1) :
    (∑ i ∈ (B.words (s+1)).S, B.m (s+1) i ^ 2) ≤ B.m (s+2) r + 1 := by
  have h := B.step (s+1) (by omega) r
  rw [Nat.add_sub_cancel,hm] at h
  rw [← h]
  apply sum_le_sum
  intro i _
  have e := B.step s hs i
  rw [hr,sum_singleton,hm,one_mul,B.symm] at e
  rw [sq,e]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem Branch.back (hs : 1 ≤ s) :
    ∃ r ∈ (B.words (s+2)).S, D u s ≤ (B.words (s+2)).w r ∧
      (B.words (s+2)).x r = D v s / D u s := by
  obtain ⟨r,hr,hm⟩ := B.singleton s le_rfl
  have hret : 1 ≤ B.m (s+2) r := by
    have := B.split.trans (B.recurrence hs hr hm)
    omega
  have h0 : r ∈ (B.words s).S := by simp [hr]
  have h1 := (B.mem (s+2) r).mpr hret
  have hd := (B.words s).mass
  have hx := (B.words s).linear
  rw [hr,sum_singleton,B.weight _ _ h0,hm,Nat.cast_one,one_mul] at hd
  rw [hr,sum_singleton,B.weight _ _ h0,hm,Nat.cast_one,one_mul,hd,B.value _ _ h0] at hx
  refine ⟨r,h1,?_,?_⟩
  · rw [B.weight _ _ h1,hd]
    exact le_mul_of_one_le_left (D_pos u s).le (by exact_mod_cast hret)
  · rw [B.value _ _ h1,← hx,mul_div_cancel_left₀ _ (D_pos u s).ne']

def Branch.product (b : Bool → Branch ι u v s) (hs : 1 ≤ s)
    (F : Functional) (supp : Supported F (2*cosh u))
    (moments : ∀ j, F (p j) = (((b true).words j).second +
      ((b false).words j).second)/2) : ProductState ι u v s where
  F := F
  supp := supp
  words t := (b t).words
  moments := moments
  initial t j hj := by
    obtain ⟨r,h,_⟩ := (b t).singleton j hj
    exact ⟨r,h⟩
  back t := (b t).back hs
