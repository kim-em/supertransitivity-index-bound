module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted second moments for a decomposition into simples on one shading. -/
public section
namespace SpectralBounds.Spectral

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A returning summand bounds the excess second moment from below.
The weights are multiplicity times dimension, and m is the normalized
spectral coefficient of the word. -/
theorem return_variance (S : Finset ι) (w x : ι → K) (m D : K)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hmean : ∑ i ∈ S, w i * x i = (∑ i ∈ S, w i) * m)
    (r : ι) (hr : r ∈ S) (hd : D ≤ w r) :
    D * (x r - m)^2 ≤ (∑ i ∈ S, w i * x i ^ 2) - (∑ i ∈ S, w i) * m^2 := by
  calc
    _ ≤ w r * (x r - m)^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ ≤ ∑ i ∈ S, w i * (x i - m)^2 :=
      Finset.single_le_sum (f := fun i => w i * (x i - m)^2)
        (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) hr
    _ = ∑ i ∈ S, (w i * x i^2 - w i * x i * (2*m) + w i * m^2) := by
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, hmean]
      ring

end SpectralBounds.Spectral
