module

public import SpectralBounds.Spectrum.Spectral
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The quantitative end of the spectral argument. The moment inequalities
are explicit hypotheses, separate from the principal graph realization. -/
@[expose] public section
namespace SpectralBounds.Spectral

open Real

/-- Moment data at a spectral point v ≥ u/2. Here H, P are integrals of
the two test polynomials. The variable r is the remainder scale 1-exp(v-u).
The exponent in the domination bound has been enlarged to three. -/
structure ReturnTest (u v : ℝ) (s : ℕ) where
  H : ℝ
  P : ℝ
  ordinary : ℝ
  c : ℝ
  first : ℝ
  second : ℝ
  r : ℝ
  δ : ℝ
  rpos : 0 < r
  δpos : 0 < δ
  δbound : δ ≤ (135/100) * exp u
  coeff : 0 ≤ c
  variance : 0 ≤ first
  small : H ≤ 16 * δ^2 * (96 * r^2)
  dominated : P ≤ (2 * δ)^3 * H
  remainder : -((2 * δ)^3 * (16 * δ^2 * (96 * r^2))) ≤ ordinary
  expansion : P = ordinary + c * first + second
  return_lower : (65/100) * exp ((2*v-u)*s) * r^2 ≤ second

theorem return_exp {u v : ℝ} {s : ℕ} (t : ReturnTest u v s) :
    exp ((2*v-u)*s) < 170000 * (exp u)^5 := by
  have hd := t.δpos
  have hr := t.rpos
  have h := isolate_return t.coeff t.variance (by positivity : 0 ≤ (2*t.δ)^3)
    t.small t.dominated t.remainder t.expansion
  have hpow := pow_le_pow_left₀ hd.le t.δbound 5
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (65/100 : ℝ) * t.r^2 by positivity)
  calc
    _ = (65/100) * exp ((2*v-u)*s) * t.r^2 := by ring
    _ ≤ _ := t.return_lower.trans h
    _ = 24576 * t.δ^5 * t.r^2 := by ring
    _ ≤ 24576 * ((135/100)*exp u)^5 * t.r^2 := by gcongr
    _ < _ := by
      have hp : 0 < exp u ^ 5 * t.r^2 := by positivity
      linarith only [hp]

/-- The comparison in Theorem 2. A moment test is required only in the
upper half of the hyperbolic parameter interval. -/
theorem compare_exp {u v : ℝ} {s : ℕ} (hs : 29 ≤ s)
    (hq : 17/10 ≤ exp u) (test : u/2 ≤ v → exp ((2*v-u)*s) < 170000 * (exp u)^5) :
    2*v ≤ (1+28/(s : ℝ))*u := by
  have hu : 0 < u := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; linarith)
  have hs' : 0 < (s : ℝ) := by positivity
  by_cases hv : u/2 ≤ v
  · have t := test hv
    have h23 : (170000 : ℝ) < exp u ^ 23 := by
      calc
        _ < (17/10 : ℝ)^23 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hq _
    have h : (2*v-u)*s < 28*u := by
      apply Real.exp_lt_exp.mp
      calc
        _ < _ := t
        _ < exp u ^ 23 * exp u ^ 5 := mul_lt_mul_of_pos_right h23 (by positivity)
        _ = exp (28*u) := by
          rw [← pow_add, ← Real.exp_natCast_mul]
          norm_num
    apply le_of_mul_le_mul_right _ hs'
    rw [mul_assoc (1+28/(s : ℝ)), mul_comm u, ← mul_assoc, add_mul, div_mul_cancel₀ _ hs'.ne']
    linarith
  · have h : 0 ≤ 28 / (s : ℝ) * u := by positivity
    rw [add_mul]
    linarith

/-- The comparison in Theorem 2. A moment test is required only in the
upper half of the hyperbolic parameter interval. -/
theorem comparison {u v : ℝ} {s : ℕ} (hs : 29 ≤ s)
    (hq : 17/10 ≤ exp u) (test : u/2 ≤ v → Nonempty (ReturnTest u v s)) :
    2*v ≤ (1+28/(s : ℝ))*u := by
  apply compare_exp hs hq
  intro hv
  obtain ⟨t⟩ := test hv
  exact return_exp t

end SpectralBounds.Spectral
