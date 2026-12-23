module
public import SpectralBounds.Spectrum.Hyperbolic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Quantitative separation between consecutive normalized coefficients of
the same parity. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Real

private theorem exp_growth {u : ℝ} (hq : 17/10 ≤ exp u) {n : ℕ} (hn : 30 ≤ n) :
    2 * (n:ℝ) + 1 ≤ exp (n*u) := by
  induction n, hn using Nat.le_induction with
  | base => rw [Real.exp_natCast_mul]; norm_num; exact le_trans (by norm_num : (61:ℝ) ≤ (17/10:ℝ)^30)
              (pow_le_pow_left₀ (by norm_num) hq _)
  | succ n hn ih =>
    rw [Nat.cast_succ,add_mul,one_mul,exp_add]
    have h : (30:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr ih) (exp_pos u).le]

def logStep (m x : ℝ) := log (sinh ((m+2)*x)) - log (sinh (m*x))

private theorem logDeriv (m x : ℝ) (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (logStep m)
      (cosh ((m+2)*x)*(m+2)/sinh ((m+2)*x) - cosh (m*x)*m/sinh (m*x)) x := by
  have dr (a : ℝ) (ha : 0 < a) :
      HasDerivAt (fun y => log (sinh (a*y))) (cosh (a*x)*a/sinh (a*x)) x := by
    have ht := (hasDerivAt_id' x).const_mul a
    rw [mul_one] at ht
    exact ht.sinh.log (sinh_pos_iff.mpr (mul_pos ha hx)).ne'
  exact (dr (m+2) (by linarith)).sub (dr m hm)

private theorem coth_bound {z m : ℝ} (hz : 0 < z)
    (hg : 2*m+1 ≤ exp (2*z)) :
    cosh z*m/sinh z ≤ m+1 := by
  rw [div_le_iff₀ (sinh_pos_iff.mpr hz)]
  have h := mul_le_mul_of_nonneg_right hg (exp_pos (-z)).le
  rw [← exp_add, show 2*z + -z = z by ring] at h
  rw [cosh_eq,sinh_eq]
  linarith

theorem step_gain_of {u v : ℝ} (hu : 0 < u)
    (hv : u/2 ≤ v) (hlt : v < u) {n : ℕ} (hn : 30 ≤ n)
    (growth : 2*(n:ℝ)+1 ≤ exp (n*u)) :
    u-v ≤ logStep n u - logStep n v := by
  have hm : 0 < (n:ℝ) := by positivity
  have pos (x : ℝ) (hx : x ∈ Set.Icc v u) : 0 < x := by linarith only [hu,hv,hx.1]
  have derivs (x : ℝ) (hx : x ∈ Set.Icc v u) := logDeriv n x hm (pos x hx)
  have hg (x : ℝ) (hx : x ∈ interior (Set.Icc v u)) : 1 ≤ deriv (logStep n) x := by
    have hi := interior_subset hx
    have hx' := pos x hi
    rw [(derivs x hi).deriv]
    have hlarge : 2*(n:ℝ)+1 ≤ exp (2*(n*x)) := by
      apply growth.trans
      rw [exp_le_exp]
      nlinarith [mul_nonneg hm.le (show 0 ≤ 2*x-u by linarith [hi.1])]
    have high (a : ℝ) (ha : 0 < a) : a ≤ cosh (a*x)*a/sinh (a*x) := by
      rw [le_div_iff₀ (sinh_pos_iff.mpr (mul_pos ha hx'))]
      have h : 0 < cosh (a*x) - sinh (a*x) := by rw [cosh_sub_sinh]; positivity
      nlinarith
    linarith only [high (n+2) (by positivity), coth_bound (mul_pos hm hx') hlarge]
  have h := (convex_Icc v u).mul_sub_le_image_sub_of_le_deriv
    (f := logStep n) (fun x hx => (derivs x hx).continuousAt.continuousWithinAt)
    (fun x hx => (derivs x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    hg v (Set.left_mem_Icc.mpr hlt.le) u (Set.right_mem_Icc.mpr hlt.le) hlt.le
  rwa [one_mul] at h

theorem step_gain {u v : ℝ} (hu : 0 < u) (hq : 17/10 ≤ exp u)
    (hv : u/2 ≤ v) (hlt : v < u) {n : ℕ} (hn : 30 ≤ n) :
    u-v ≤ logStep n u - logStep n v :=
  step_gain_of hu hv hlt hn (exp_growth hq hn)

theorem exp_step (s : ℕ) {x : ℝ} (hx : 0 < x) :
    exp (logStep (s+1) x) = D x (s+2) / D x s := by
  have h (j : ℕ) : 0 < sinh (((j:ℝ)+1)*x) := sinh_pos_iff.mpr (by positivity)
  unfold logStep
  rw [exp_sub, show (s:ℝ)+1+2 = (↑(s+2:ℕ):ℝ)+1 by push_cast; ring,
    exp_log (h _),exp_log (h _),← D_sinh,← D_sinh]
  exact mul_div_mul_right _ _ (sinh_pos_iff.mpr hx).ne'

theorem return_ratio_of {u v : ℝ} (hu : 0 < u)
    (hv : u/2 ≤ v) (hlt : v < u) {s : ℕ} (hs : 29 ≤ s)
    (growth : 2*(↑(s+1:ℕ):ℝ)+1 ≤ exp (↑(s+1:ℕ)*u)) :
    D v (s+2) / D u (s+2) ≤ exp (v-u) * (D v s / D u s) := by
  have h := step_gain_of hu hv hlt (show 30 ≤ s+1 by omega) growth
  rw [Nat.cast_add, Nat.cast_one] at h
  have h' := exp_le_exp.mpr (show logStep (s+1) v ≤ v-u + logStep (s+1) u by linarith)
  rw [exp_add,exp_step s (by linarith : 0 < v),exp_step s hu] at h'
  have h₁ := D_pos u s
  have h₂ := D_pos v s
  have h₃ := D_pos u (s+2)
  field_simp at h' ⊢
  linarith only [h']


theorem return_ratio {u v : ℝ} (hu : 0 < u) (hq : 17/10 ≤ exp u)
    (hv : u/2 ≤ v) (hlt : v < u) {s : ℕ} (hs : 29 ≤ s) :
    D v (s+2) / D u (s+2) ≤ exp (v-u) * (D v s / D u s) :=
  return_ratio_of hu hv hlt hs (exp_growth hq (by omega))

theorem exp_lower {v : ℝ} (hv : 0 < v) (s : ℕ) :
    exp (s*v) ≤ D v s := by
  apply le_of_mul_le_mul_right _ (sinh_pos_iff.mpr hv)
  rw [D_sinh,add_mul,one_mul,sinh_add,← cosh_add_sinh]
  have h := mul_nonneg (sinh_nonneg_iff.mpr (show 0 ≤ (s:ℝ)*v by positivity))
    (show 0 ≤ cosh v - sinh v by rw [cosh_sub_sinh]; positivity)
  linarith only [h]

theorem parameter_upper {u : ℝ} (hq : 17/10 ≤ exp u) :
    2*cosh u ≤ 135/100 * exp u ∧ 65/100 * exp u ≤ 2*sinh u := by
  have he := exp_pos u
  have hi : exp (-u) ≤ 35/100 * exp u := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ he]
    nlinarith
  rw [cosh_eq,sinh_eq]
  constructor <;> linarith

theorem exp_upper_of {u : ℝ} {C : ℝ} (hc : C * exp u ≤ 2*sinh u) (s : ℕ) :
    C * D u s ≤ exp (s*u) := by
  apply le_of_mul_le_mul_right _ (exp_pos u)
  calc
    _ ≤ 2 * (D u s * sinh u) := by
      linarith only [mul_le_mul_of_nonneg_left hc (D_pos u s).le]
    _ ≤ _ := by
      rw [D_sinh,add_mul,one_mul,← exp_add,sinh_eq]
      linarith [exp_pos (-((s:ℝ)*u+u))]

theorem exp_upper {u : ℝ} (_hu : 0 < u) (hq : 17/10 ≤ exp u) (s : ℕ) :
    65/100 * D u s ≤ exp (s*u) :=
  exp_upper_of (parameter_upper hq).2 s

theorem return_lower_of {u v : ℝ} (_hu : 0 < u)
    (hv : u/2 ≤ v) (hlt : v < u) {s : ℕ} {C : ℝ}
    (hr : D v (s+2) / D u (s+2) ≤ exp (v-u) * (D v s / D u s))
    (hupper : C * D u s ≤ exp (s*u)) :
    C * exp ((2*v-u)*s) * (1-exp (v-u))^2 ≤
      D u s * (D v s / D u s - D v (s+2) / D u (s+2))^2 := by
  have hd := D_pos u s
  have hv' := D_pos v s
  have hp : 0 ≤ 1-exp (v-u) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have he : exp ((2*v-u)*s) * exp (s*u) = exp (s*v)^2 := by
    rw [sq,← exp_add,← exp_add]; congr 1; ring
  have hm : C * exp ((2*v-u)*s) * D u s ≤ D v s ^ 2 := by
    have t := mul_le_mul_of_nonneg_left hupper (exp_pos ((2*v-u)*s)).le
    rw [he] at t
    linarith only [t.trans (pow_le_pow_left₀ (exp_pos _).le (exp_lower (by linarith : 0 < v) s) 2)]
  calc
    _ ≤ D u s * ((1-exp (v-u)) * (D v s / D u s))^2 := by
      rw [mul_pow,div_pow]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (1-exp (v-u)))]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 2) hd.le

theorem return_lower {u v : ℝ} (hu : 0 < u) (hq : 17/10 ≤ exp u)
    (hv : u/2 ≤ v) (hlt : v < u) {s : ℕ} (hs : 29 ≤ s) :
    65/100 * exp ((2*v-u)*s) * (1-exp (v-u))^2 ≤
      D u s * (D v s / D u s - D v (s+2) / D u (s+2))^2 :=
  return_lower_of hu hv hlt (return_ratio hu hq hv hlt hs) (exp_upper hu hq s)

end SpectralBounds.Spectral
