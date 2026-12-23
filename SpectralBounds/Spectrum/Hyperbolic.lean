module
public import SpectralBounds.Spectrum.Moments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Hyperbolic evaluation and the point-mass subtraction. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Real

theorem recurrence (x : ℝ) (n : ℕ) :
    p (n+2) x = x * p (n+1) x - p n x := TauCeti.qInt_add_two x (n+1)

theorem growing {x : ℝ} (hx : 2 ≤ x) (j : ℕ) :
    1 ≤ p j x ∧ p j x ≤ p (j+1) x := by
  induction j with
  | zero => simp [p,chain]; linarith
  | succ j ih =>
    refine ⟨ih.1.trans ih.2,?_⟩
    rw [recurrence]
    nlinarith [ih.1,ih.2]

theorem p_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (j : ℕ) :
    p j x ≤ p j y := by
  suffices 0 ≤ p j y - p j x ∧ p j y - p j x ≤ p (j+1) y - p (j+1) x from
    sub_nonneg.mp this.1
  induction j with
  | zero => simp [p,chain,hxy]
  | succ j ih =>
    refine ⟨ih.1.trans ih.2,?_⟩
    rw [recurrence y, recurrence x]
    nlinarith [ih.1, ih.2, mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ p (j+1) y by linarith [(growing (hx.trans hxy) (j+1)).1]),
      mul_nonneg (sub_nonneg.mpr hx) (ih.1.trans ih.2)]

def D (x : ℝ) (j : ℕ) := p j (2*cosh x)

theorem D_one (x : ℝ) (j : ℕ) : 1 ≤ D x j :=
  (growing (by linarith [one_le_cosh x] : 2 ≤ 2*cosh x) j).1

theorem D_pos (x : ℝ) (j : ℕ) : 0 < D x j := lt_of_lt_of_le zero_lt_one (D_one x j)

theorem D_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (j : ℕ) : D x j ≤ D y j :=
  p_mono (by linarith [one_le_cosh x])
    (by linarith [cosh_strictMonoOn.monotoneOn hx (hx.trans hxy) hxy]) j

theorem D_sinh (x : ℝ) (j : ℕ) :
    D x j * sinh x = sinh (((j:ℝ)+1)*x) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [D,p,chain]
  | one =>
    simp only [D,p,chain,show (1:ℕ)+1 = 2 by rfl,TauCeti.qInt_two,Nat.cast_one,add_mul,one_mul,sinh_add]
    ring
  | more j a b =>
    change p (j+2) _ * _ = _
    rw [recurrence,sub_mul,mul_assoc]
    unfold D at a b
    rw [b,a]
    push_cast
    let z := ((j:ℝ)+1+1)*x
    rw [show ((j:ℝ)+2+1)*x = z+x by dsimp [z]; ring,
        show ((j:ℝ)+1)*x = z-x by dsimp [z]; ring, sinh_add, sinh_sub]
    dsimp [z]
    ring

theorem atom_identity (u v : ℝ) (j : ℕ) :
    (D v j * sinh v)^2 - (D (u-v) j * sinh (u-v))^2 =
      (D u j * sinh u) * (D (2*v-u) j * sinh (2*v-u)) := by
  simp only [D_sinh]
  let x := ((j:ℝ)+1)*v
  let y := ((j:ℝ)+1)*(u-v)
  rw [show ((j:ℝ)+1)*u = x+y by dsimp [x,y]; ring,
      show ((j:ℝ)+1)*(2*v-u) = x-y by dsimp [x,y]; ring, sinh_add, sinh_sub]
  change sinh x ^ 2 - sinh y ^ 2 = (sinh x * cosh y + cosh x * sinh y) * _
  linear_combination sinh y ^ 2 * cosh_sq_sub_sinh_sq x - sinh x ^ 2 * cosh_sq_sub_sinh_sq y

theorem half_square_of {u : ℝ} (hu : 0 < u) {C : ℝ}
    (hc : cosh (u/2) ≤ C * sinh (u/2)) (j : ℕ) :
    D (u/2) j ^ 2 ≤ C * D u j := by
  let x := u/2
  have hx : 0 < x := by dsimp [x]; positivity
  have hs := sinh_pos_iff.mpr hx
  have h := D_sinh u j
  rw [show u = x+x by dsimp [x]; ring] at h
  rw [mul_add,sinh_add,sinh_add,show x+x=u by dsimp [x];ring,← D_sinh x j] at h
  have e : D u j * cosh x = D x j * cosh (((j:ℝ)+1)*x) := by
    apply mul_right_cancel₀ hs.ne'
    linarith only [h]
  have e' := (sub_pos.mp (show 0 < cosh (((j:ℝ)+1)*x) - sinh (((j:ℝ)+1)*x) by
    rw [cosh_sub_sinh]; positivity)).le
  rw [← D_sinh] at e'
  change D x j ^ 2 ≤ _
  apply le_of_mul_le_mul_right _ hs
  linarith only [mul_le_mul_of_nonneg_left hc (D_pos u j).le,
    mul_le_mul_of_nonneg_left e' (D_pos x j).le,e]

theorem half_square {u : ℝ} (hu : 0 < u) (hq : 17/10 ≤ exp u) (j : ℕ) :
    D (u/2) j ^ 2 ≤ 4 * D u j := by
  let x := u/2
  have hx : 0 < x := by dsimp [x]; positivity
  have hq' : 17/10 ≤ exp x ^ 2 := by
    rw [sq,← exp_add, show x+x = u by dsimp [x];ring]
    exact hq
  have hc : cosh x ≤ 4 * sinh x := by
    rw [cosh_eq,sinh_eq,exp_neg]
    have he := exp_pos x
    field_simp
    nlinarith
  exact half_square_of hu hc j

theorem scale_bound_of {u v : ℝ} (hu : 0 < u) {C : ℝ} (hC : 0 ≤ C)
    (h₁ : exp (u/2)^2 ≤ C*sinh (u/2)^2)
    (hv : u/2 ≤ v) (hlt : v < u) :
    sinh (u-v)^2 ≤ C * (1-exp (v-u))^2 * sinh v^2 := by
  let x := u/2
  have hx : x+x = u := by dsimp [x];ring
  have hx' : 0 < x := by dsimp [x];positivity
  have h₂ : sinh (u-v) ≤ exp x * (1-exp (v-u)) := by
    have h : 0 ≤ 1-exp (v-u) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    calc
      _ = ((exp (u-v)+1)/2)*(1-exp (v-u)) := by
        rw [sinh_eq,neg_sub]
        have hi : exp (u-v)*exp (v-u)=1 := by rw [← exp_add]; ring_nf; simp
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        linarith [exp_le_exp.mpr (show u-v ≤ x by linarith),
          one_le_exp_iff.mpr hx'.le]) h
  have h₃ := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (sub_nonneg.mpr hlt.le)) h₂ 2
  rw [mul_pow] at h₃
  have h₄ := pow_le_pow_left₀ (sinh_nonneg_iff.mpr hx'.le) (sinh_le_sinh.mpr hv) 2
  linarith only [h₃,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (1-exp (v-u))),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₄ (sq_nonneg (1-exp (v-u)))) hC]

theorem scale_bound {u v : ℝ} (hu : 0 < u) (hq : 17/10 ≤ exp u)
    (hv : u/2 ≤ v) (hlt : v < u) :
    sinh (u-v)^2 ≤ 24 * (1-exp (v-u))^2 * sinh v^2 := by
  let x := u/2
  have hx : x+x = u := by dsimp [x];ring
  have he : exp x ^ 2 = exp u := by rw [sq,← exp_add,hx]
  have h₁ : exp x ^ 2 ≤ 24*sinh x ^ 2 := by
    rw [sinh_eq,exp_neg]
    have h := exp_pos x
    field_simp
    nlinarith [show 17/10 ≤ exp x ^ 2 by rwa [he],sq_nonneg (exp x ^ 2 - 17/10)]
  exact scale_bound_of hu (by norm_num : (0:ℝ) ≤ 24) h₁ hv hlt

def atom (u v : ℝ) := sinh u * sinh (2*v-u) / sinh v^2

theorem residual_bound_of {u v : ℝ} (_hu : 0 < u) {A B : ℝ}
    (ha : 0 ≤ A) (hv : u/2 ≤ v) (hlt : v < u) (j : ℕ)
    (half : D (u/2) j ^ 2 ≤ A * D u j)
    (scale : sinh (u-v)^2 ≤ B * (1-exp (v-u))^2 * sinh v^2) :
    |D v j ^ 2 / D u j - atom u v * D (2*v-u) j| ≤ A * B * (1-exp (v-u))^2 := by
  have hd := D_pos u j
  have hs := sinh_pos_iff.mpr (show 0 < v by linarith)
  have he : D v j ^ 2 / D u j - atom u v * D (2*v-u) j =
      (D (u-v) j * sinh (u-v))^2 / (D u j * sinh v^2) := by
    unfold atom
    field_simp
    linarith only [atom_identity u v j]
  rw [he,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),mul_pow]
  have hm := D_mono (sub_nonneg.mpr hlt.le) (show u-v ≤ u/2 by linarith) j
  have hb := (pow_le_pow_left₀ (D_pos _ _).le hm 2).trans half
  calc
    _ ≤ (A * D u j) * (B * (1-exp (v-u))^2 * sinh v^2) :=
      mul_le_mul hb scale (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem residual_bound {u v : ℝ} (hu : 0 < u) (hq : 17/10 ≤ exp u)
    (hv : u/2 ≤ v) (hlt : v < u) (j : ℕ) :
    |D v j ^ 2 / D u j - atom u v * D (2*v-u) j| ≤ 96 * (1-exp (v-u))^2 := by
  rw [show (96:ℝ) = 4*24 by norm_num]
  exact residual_bound_of hu (by norm_num) hv hlt j (half_square hu hq j) (scale_bound hu hq hv hlt)

end SpectralBounds.Spectral
