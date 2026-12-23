module
public import SpectralBounds.Spectrum.Return

/-! Theorem 2 from the spectral state on simple classes and the first return. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Real

/-- Principal graph input. The positive product state F has the predicted
moments up to the first split, with nonnegative excess at the split and a
specified lower bound two levels after the last simple. -/
structure MomentInput (u v : ℝ) (s : ℕ) where
  F : Functional
  supp : Supported F (2*cosh u)
  initial : ∀ j ≤ s, F (p j) = D v j ^ 2 / D u j
  split : D v (s+1)^2 / D u (s+1) ≤ F (p (s+1))
  returning : D u s * (D v s / D u s - D v (s+2) / D u (s+2))^2 ≤
    F (p (s+2)) - D v (s+2)^2 / D u (s+2)

theorem MomentInput.upper {u v R : ℝ} {s : ℕ} (data : MomentInput u v s)
    (hs : 29 ≤ s) (hu : 0 < u) (hv : u/2 ≤ v) (hlt : v < u) (hR : 0 ≤ R)
    (err : ∀ j, |D v j ^ 2 / D u j - atom u v * D (2*v-u) j| ≤ R * (1-exp (v-u))^2) :
    data.F (p (s+2)) - D v (s+2)^2 / D u (s+2) ≤
      256 * (2*cosh u)^5 * (R * (1-exp (v-u))^2) := by
  let y := 2*cosh (2*v-u)
  let r := 1-exp (v-u)
  let A := data.F (p (s+1)) - D v (s+1)^2 / D u (s+1)
  let B := data.F (p (s+2)) - D v (s+2)^2 / D u (s+2)
  have hy : |y| ≤ 2*cosh u := by
    unfold y
    rw [abs_of_pos (by have := cosh_pos (2*v-u); positivity)]
    linarith [cosh_strictMonoOn.monotoneOn (show 2*v-u ∈ Set.Ici (0:ℝ) from by
      change 0 ≤ _; linarith) hu.le (show 2*v-u ≤ u by linarith)]
  have hr : 0 < r := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have aux (j : ℕ) :
      |residual data.F (atom u v) y (p j) - (data.F (p j) - D v j^2/D u j)| ≤ R*r^2 := by
    change |data.F (p j) - atom u v * D (2*v-u) j - _| ≤ _
    rw [show ∀ a b c : ℝ, a-b-(a-c) = c-b by intros; ring]
    exact err j
  have mom : Control (residual data.F (atom u v) y) (s+1) A B (R*r^2) := by
    refine ⟨by positivity,?_,aux _,aux _⟩
    intro j hj
    simpa only [data.initial j (by omega),sub_self,sub_zero] using aux j
  have hupper := two_tests (show 30 ≤ s+1 by omega) (by linarith [one_le_cosh u])
    hy (show 0 ≤ A from sub_nonneg.mpr data.split) data.supp mom
  exact hupper

theorem spectral_comparison {u v : ℝ} {s : ℕ} (hs : 29 ≤ s)
    (hq : 17/10 ≤ exp u) (hlt : v < u) (data : MomentInput u v s) :
    2*v ≤ (1+28/(s : ℝ))*u := by
  apply compare_exp hs hq
  intro hv
  have hu : 0 < u := exp_lt_exp.mp (by rw [exp_zero];linarith)
  let r := 1-exp (v-u)
  let B := data.F (p (s+2)) - D v (s+2)^2 / D u (s+2)
  have hr : 0 < r := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hupper := data.upper hs hu hv hlt (by norm_num : (0:ℝ) ≤ 96)
    (residual_bound hu hq hv hlt)
  have hl : 65/100 * exp ((2*v-u)*s) * r^2 ≤ B :=
    (return_lower hu hq hv hlt hs).trans data.returning
  have hd := pow_le_pow_left₀ (by linarith [one_le_cosh u] : 0 ≤ 2*cosh u)
    (parameter_upper hq).1 5
  have hm := mul_le_mul_of_nonneg_right hd (sq_nonneg r)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ r^2 by positivity)
  have hp : 0 < exp u ^ 5 * r^2 := by positivity
  linarith only [hp,hm,hupper,hl]

/-- The infinite-depth conclusion once the dimension endpoint is excluded.
The bound is strict for s ≥ 29. -/
theorem strict_gap {u v : ℝ} {s : ℕ} (hs : 29 ≤ s) (hq : 17/10 ≤ exp u)
    (hv : 0 ≤ v) (hlt : v < u) (data : MomentInput u v s) :
    2*cosh v ≤ 2*cosh ((1+28/(s:ℝ))*u/2) ∧
    2*cosh ((1+28/(s:ℝ))*u/2) < 2*cosh u := by
  have h := spectral_comparison hs hq hlt data
  have ha : v ≤ (1+28/(s:ℝ))*u/2 := by linarith
  have hh := hv.trans ha
  have ht : (28:ℝ)/(s:ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show 28 < s by omega)
  have hb : (1+28/(s:ℝ))*u/2 < u := by nlinarith
  constructor
  · linarith [cosh_strictMonoOn.monotoneOn hv hh ha]
  · linarith [cosh_strictMonoOn hh (hv.trans hlt.le) hb]

end SpectralBounds.Spectral
