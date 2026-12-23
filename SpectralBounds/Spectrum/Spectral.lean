module

public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The polynomial test in the return argument, with the loop parameter
specialized to any element of a commutative ring (including a polynomial ring). -/
@[expose] public section

namespace SpectralBounds.Spectral

open TauCeti

variable {R : Type*} [CommRing R]

/-- The paper's monic chain polynomial p_j evaluated at x. -/
noncomputable def chain (x : R) (j : ℕ) := qInt R x (j + 1)

/-- The adjacent Jones–Wenzl dimensions have determinant one. -/
theorem determinant (x : R) (j : ℕ) :
    chain x (j + 1) ^ 2 - chain x j * chain x (j + 2) = 1 := by
  unfold chain
  induction j with
  | zero =>
    rw [qInt_add_two x 1]
    simp
    ring
  | succ j ih =>
    rw [qInt_add_two x (j+2), qInt_add_two x (j+1)]
    rw [qInt_add_two x (j+1)] at ih
    linear_combination ih

/-- The square in H has only three terms in the chain basis.
Indexing by j = h - 2 avoids truncated subtraction. -/
theorem test_square (x : R) (j : ℕ) :
    (chain x (j + 2) - chain x j) ^ 2 =
      chain x (2*j + 4) - chain x (2*j + 2) + 2 := by
  have h := determinant x j
  unfold chain at *
  rw [show 2*j+4 = (j+2)+(j+2) by omega, show 2*j+2 = (j+1)+(j+1) by omega,
    qInt_add_add_one x (j+2) (j+2), qInt_add_add_one x (j+1) (j+1)]
  linear_combination 2 * h

/-- Positivity isolates the return even though the first two new moments
are both unknown. The parameters are the H and P integrals, their ordinary
parts, the next-to-leading coefficient, and the two nonnegative excesses. -/
theorem isolate_return {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {H P ordinary c Δ₀ Δ₁ B C : K} (hc : 0 ≤ c) (h₀ : 0 ≤ Δ₀)
    (hC : 0 ≤ C) (hH : H ≤ B) (hP : P ≤ C * H)
    (hord : -(C * B) ≤ ordinary) (hex : P = ordinary + c * Δ₀ + Δ₁) :
    Δ₁ ≤ 2 * C * B := by
  linarith only [mul_nonneg hc h₀, mul_le_mul_of_nonneg_left hH hC, hP, hord, hex]

end SpectralBounds.Spectral
