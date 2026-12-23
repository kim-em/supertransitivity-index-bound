module
public import SpectralBounds.Spectrum.Comparison
public import SpectralBounds.Spectrum.Variance

/-! Passing from simple coefficients on the two shadings to moment inequalities. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Real

/-- The weights include multiplicity. -/
structure Word (ι : Type*) (u v : ℝ) (j : ℕ) where
  S : Finset ι
  w : ι → ℝ
  x : ι → ℝ
  nonneg : ∀ i ∈ S, 0 ≤ w i
  mass : ∑ i ∈ S, w i = D u j
  linear : ∑ i ∈ S, w i * x i = D v j

variable {ι : Type*} {u v : ℝ} {j s : ℕ}

def Word.second (a : Word ι u v j) := ∑ i ∈ a.S, a.w i * a.x i ^ 2

theorem Word.variance (a : Word ι u v j) :
    a.second - D v j^2 / D u j =
    ∑ i ∈ a.S, a.w i * (a.x i - D v j / D u j)^2 := by
  let m := D v j / D u j
  have hp := (D_pos u j).ne'
  calc
    _ = a.second - D v j * (2*m) + D u j * m^2 := by
      unfold m
      field_simp
      ring
    _ = ∑ i ∈ a.S, (a.w i*a.x i^2 - a.w i*a.x i*(2*m) + a.w i*m^2) := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
        ← Finset.sum_mul,a.linear,a.mass]
      rfl
    _ = _ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold m
      ring

theorem Word.simple (a : Word ι u v j) {r : ι} (h : a.S = {r}) :
    a.second = D v j^2 / D u j := by
  have hw := a.mass
  have hx := a.linear
  rw [h,Finset.sum_singleton] at hw hx
  rw [hw] at hx
  apply sub_eq_zero.mp
  rw [a.variance,h,Finset.sum_singleton,← hx,mul_div_cancel_left₀ _ (D_pos u j).ne']
  simp

theorem Word.split (a : Word ι u v j) : D v j^2 / D u j ≤ a.second := by
  rw [← sub_nonneg,a.variance]
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (a.nonneg i hi) (sq_nonneg _))

theorem Word.returning (a : Word ι u v (s+2)) {r : ι}
    (hr : r ∈ a.S) (hw : D u s ≤ a.w r) (hx : a.x r = D v s / D u s) :
    D u s * (D v s / D u s - D v (s+2) / D u (s+2))^2 ≤
      a.second - D v (s+2)^2 / D u (s+2) := by
  rw [a.variance,← hx]
  exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans
    (Finset.single_le_sum (f := fun i => a.w i * (a.x i - D v (s+2)/D u (s+2))^2)
      (fun i hi => mul_nonneg (a.nonneg i hi) (sq_nonneg _)) hr)

structure ProductState (ι : Type*) (u v : ℝ) (s : ℕ) where
  F : Functional
  supp : Supported F (2*cosh u)
  words : Bool → (j : ℕ) → Word ι u v j
  moments : ∀ j, F (p j) = ((words true j).second + (words false j).second)/2
  initial : ∀ b j, j ≤ s → ∃ r, (words b j).S = {r}
  back : ∀ b, ∃ r ∈ (words b (s+2)).S, D u s ≤ (words b (s+2)).w r ∧
    (words b (s+2)).x r = D v s / D u s

def ProductState.input (a : ProductState ι u v s) : MomentInput u v s := by
  refine ⟨a.F,a.supp,?_,?_,?_⟩
  · intro j hj
    obtain ⟨_,h⟩ := a.initial true j hj
    obtain ⟨_,k⟩ := a.initial false j hj
    rw [a.moments,(a.words true j).simple h,(a.words false j).simple k]
    ring
  · rw [a.moments]
    linarith only [(a.words true (s+1)).split,(a.words false (s+1)).split]
  · obtain ⟨_,h,w,x⟩ := a.back true
    obtain ⟨_,k,z,y⟩ := a.back false
    rw [a.moments]
    linarith only [(a.words true (s+2)).returning h w x,(a.words false (s+2)).returning k z y]

theorem ProductState.comparison (a : ProductState ι u v s)
    (hs : 29 ≤ s) (hq : 17/10 ≤ exp u) (hlt : v < u) :
    2*v ≤ (1+28/(s:ℝ))*u :=
  spectral_comparison hs hq hlt a.input

/-- Apply the comparison at the norm, once the dimension endpoint has
been excluded. The norm may also lie in the interval [0,2]. -/
theorem norm_bound {r : ℝ} (hs : 29 ≤ s) (hq : 17/10 ≤ exp u)
    (state : 2 < r → ∃ v, 0 ≤ v ∧ v < u ∧ r = 2*cosh v ∧ Nonempty (ProductState ι u v s)) :
    r ≤ 2*cosh ((1+28/(s:ℝ))*u/2) ∧ 2*cosh ((1+28/(s:ℝ))*u/2) < 2*cosh u := by
  by_cases h : 2 < r
  · obtain ⟨v,hv,hl,rfl,⟨a⟩⟩ := state h
    exact strict_gap hs hq hv hl a.input
  have hu : 0 < u := exp_lt_exp.mp (by rw [exp_zero];linarith)
  have ht : (28:ℝ)/(s:ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show 28 < s by omega)
  have hb : (1+28/(s:ℝ))*u/2 < u := by nlinarith
  exact ⟨by linarith [one_le_cosh ((1+28/(s:ℝ))*u/2)],
    mul_lt_mul_of_pos_left (cosh_strictMonoOn (show 0 ≤ (1+28/(s:ℝ))*u/2 by positivity)
      hu.le hb) (by norm_num)⟩

theorem squared_bound {t : ℝ} (hs : 29 ≤ s) (hq : 17/10 ≤ exp u)
    (state : 2 < |t| → ∃ v, 0 ≤ v ∧ v < u ∧ |t| = 2*cosh v ∧ Nonempty (ProductState ι u v s)) :
    t^2 ≤ 2 + 2*cosh ((1+28/(s:ℝ))*u) := by
  let x := (1+28/(s:ℝ))*u/2
  have b : |t| ≤ 2*cosh x := (norm_bound hs hq state).1
  have a := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at a
  rw [show (1+28/(s:ℝ))*u = 2*x by unfold x; ring,cosh_two_mul]
  linarith only [a,cosh_sq_sub_sinh_sq x]

end SpectralBounds.Spectral
