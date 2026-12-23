module
public import SpectralBounds.Spectrum.Gap
public import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.LinearCombination

/-! Propagating the first two unknown moments through multiplication by
linear factors in the monic Chebyshev basis. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral

abbrev Functional := (ℝ → ℝ) →ₗ[ℝ] ℝ

def p (j : ℕ) (x : ℝ) := chain x j

/-- Below k the residual moments are small. At k and k+1 retain the
two exceptional coefficients, including their signs. -/
structure Control (F : Functional) (k : ℕ) (A B R : ℝ) : Prop where
  nonneg : 0 ≤ R
  low : ∀ i < k, |F (p i)| ≤ R
  first : |F (p k) - A| ≤ R
  second : |F (p (k+1)) - B| ≤ R

def shift (c : ℝ) (F : Functional) : Functional where
  toFun f := F (fun x => (x+c)*f x)
  map_add' f g := by
    simp only [Pi.add_apply,mul_add]
    exact F.map_add (fun x => (x+c)*f x) (fun x => (x+c)*g x)
  map_smul' a f := by
    change F (fun x => (x+c)*(a*f x)) = a * F (fun x => (x+c)*f x)
    simp_rw [mul_left_comm _ a]
    exact F.map_smul a (fun x => (x+c)*f x)

theorem shift_succ (F : Functional) (c : ℝ) (i : ℕ) :
    shift c F (p (i+1)) = F (p (i+2)) + F (p i) + c * F (p (i+1)) := by
  have he : (fun x => (x+c)*p (i+1) x) =
      p (i+2) + p i + c • p (i+1) := by
    funext x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,p,chain]
    rw [TauCeti.qInt_add_two x (i+1)]
    ring
  change F _ = _
  rw [he,map_add,map_add,map_smul,smul_eq_mul]

theorem shift_zero (F : Functional) (c : ℝ) :
    shift c F (p 0) = F (p 1) + c * F (p 0) := by
  have he : (fun x => (x+c)*p 0 x) = p 1 + c • p 0 := by
    funext x
    simp [p,chain]
  change F _ = _
  rw [he,map_add,map_smul,smul_eq_mul]

private theorem three {x y z R c M : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hz : |z| ≤ R) (hc : |c| ≤ M) (_hR : 0 ≤ R) :
    |x+y+c*z| ≤ (2+M)*R := by
  calc
    _ ≤ |x|+|y|+|c| *|z| := by
      rw [← abs_mul]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ R+R+M*R := by have := (abs_nonneg c).trans hc; gcongr
    _ = _ := by ring

theorem Control.step {F : Functional} {k : ℕ} {A B R c M : ℝ}
    (t : Control F (k+1) A B R) (hk : 1 ≤ k) (hc : |c| ≤ M) :
    Control (shift c F) k A (B+c*A) ((2+M)*R) := by
  have hM := (abs_nonneg c).trans hc
  have hR := t.nonneg
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rintro (_|i) hi
    · rw [shift_zero]
      simpa using three (t.low 1 (by omega)) (show |(0:ℝ)| ≤ R by simpa using hR)
        (t.low 0 (by omega)) hc hR
    · rw [shift_succ]
      exact three (t.low _ (by omega)) (t.low _ (by omega)) (t.low _ (by omega)) hc hR
  · cases k with
    | zero => omega
    | succ j =>
      rw [shift_succ, show ∀ x y z : ℝ, x+y+z-A = (x-A)+y+z by intros; ring]
      exact three t.first (t.low _ (by omega)) (t.low _ (by omega)) hc hR
  · rw [shift_succ, show ∀ x y z : ℝ, x+y+c*z-(B+c*A) = (x-B)+y+c*(z-A) by intros; ring]
    exact three t.second (t.low _ (by omega)) t.first hc hR


def square (j : ℕ) : ℝ → ℝ := fun x => (p (j+2) x - p j x)^2

theorem square_eval (F : Functional) (j : ℕ) :
    F (square j) = F (p (2*j+4)) - F (p (2*j+2)) + 2*F (p 0) := by
  have e : square j = p (2*j+4) - p (2*j+2) + (2:ℝ) • p 0 := by
    funext x
    simp only [square,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,p,test_square]
    simp [chain]
  rw [e,map_add,map_sub,map_smul,smul_eq_mul]

theorem Control.small {F : Functional} {k j : ℕ} {A B R : ℝ}
    (t : Control F k A B R) (h : 2*j+4 < k) :
    F (square j) ≤ 4*R := by
  rw [square_eval]
  linarith only [(abs_le.mp (t.low (2*j+4) h)).2,
    (abs_le.mp (t.low (2*j+2) (by omega))).1, (abs_le.mp (t.low 0 (by omega))).2]

theorem Control.large {F : Functional} {k j : ℕ} {A B R : ℝ}
    (t : Control F k A B R) (h : 2*j+4 = k+1) :
    B - 4*R ≤ F (square j) := by
  rw [square_eval,h]
  linarith only [(abs_le.mp t.second).1,
    (abs_le.mp (t.low (2*j+2) (by omega))).2, (abs_le.mp (t.low 0 (by omega))).1]

/-- The point mass disappears after multiplication by x-y₀.
Only the residual functional needs to be estimated on the chain basis. -/
def residual (F : Functional) (w y₀ : ℝ) : Functional where
  toFun f := F f - w * f y₀
  map_add' f g := by simp only [map_add, Pi.add_apply]; ring
  map_smul' c f := by
    change F (c • f) - w * (c * f y₀) = c * (F f - w * f y₀)
    rw [map_smul,smul_eq_mul]; ring

theorem cancel (F : Functional) (w y₀ : ℝ) :
    shift (-y₀) (residual F w y₀) = shift (-y₀) F := by
  ext f
  change F _ - w*((y₀ + -y₀)*f y₀) = F _
  simp

theorem continuous_p (j : ℕ) : Continuous (p j) := by
  induction j using Nat.twoStepInduction with
  | zero => rw [show p 0 = fun _ => 1 by ext; simp [p,chain]]; exact continuous_const
  | one => rw [show p 1 = id by ext; simp [p,chain]]; exact continuous_id
  | more i h k =>
    have e : p (i+2) = fun x => x*p (i+1) x - p i x :=
      funext fun x => TauCeti.qInt_add_two x (i+1)
    rw [e]
    exact (continuous_id.mul k).sub h

theorem continuous_square (j : ℕ) : Continuous (square j) :=
  ((continuous_p (j+2)).sub (continuous_p j)).pow 2

/-- Only impose order on continuous test functions. A linear extension to
all functions is convenient for algebra and need not be positive there. -/
def Supported (F : Functional) (δ : ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, Continuous f → Continuous g → (∀ x : ℝ, |x| ≤ δ → f x ≤ g x) → F f ≤ F g

def tests : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  add_mem' := fun hf hg => Continuous.add hf hg
  smul_mem' := fun _ _ hf => continuous_const.mul (show Continuous _ from hf)

theorem extend_state {δ : ℝ} (L : tests →ₗ[ℝ] ℝ)
    (order : ∀ f g : tests, (∀ x : ℝ, |x| ≤ δ → f.val x ≤ g.val x) → L f ≤ L g) :
    ∃ F : Functional, Supported F δ ∧ ∀ j, F (p j) = L ⟨p j,continuous_p j⟩ := by
  obtain ⟨F,hF⟩ := L.exists_extend
  have eq (f : tests) : F f.val = L f := LinearMap.congr_fun hF f
  refine ⟨F,?_,fun j => eq ⟨p j,continuous_p j⟩⟩
  intro f g cf cg h
  exact (eq ⟨f,cf⟩).le.trans ((order ⟨f,cf⟩ ⟨g,cg⟩ h).trans (eq ⟨g,cg⟩).ge)

theorem Supported.bound {F : Functional} {δ : ℝ} (h : Supported F δ)
    {f : ℝ → ℝ} (cf : Continuous f) (hf : ∀ x, 0 ≤ f x) :
    shift δ F f ≤ (2*δ)*F f := by
  rw [← smul_eq_mul, ← map_smul]
  apply h (fun x => (x+δ)*f x) _ ((continuous_id.add continuous_const).mul cf) (continuous_const.mul cf)
  intro x hx
  exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx).2]) (hf x)

theorem Supported.step {F : Functional} {δ : ℝ} (h : Supported F δ) :
    Supported (shift δ F) δ := by
  intro f g cf cg hfg
  apply h (fun x => (x+δ)*f x) (fun x => (x+δ)*g x)
  · fun_prop
  · fun_prop
  intro x hx
  exact mul_le_mul_of_nonneg_left (hfg x hx) (by linarith [(abs_le.mp hx).1])

theorem Supported.twist {F : Functional} {δ : ℝ} (h : Supported F δ) (a : ℝ) :
    Supported (shift a (shift a F)) δ := by
  intro f g cf cg hfg
  apply h (fun x => (x+a)*((x+a)*f x)) (fun x => (x+a)*((x+a)*g x))
  · fun_prop
  · fun_prop
  intro x hx
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hfg x hx) (mul_self_nonneg _)


theorem Control.advance {F : Functional} {k : ℕ} {A B R c δ : ℝ}
    (t : Control F (k+1) A B R) (hk : 1 ≤ k) (hd : 2 ≤ δ) (hc : |c| ≤ δ) :
    Control (shift c F) k A (B+c*A) (2*δ*R) := by
  simpa only [show 2+(2*δ-2) = 2*δ by ring] using
    t.step hk (show |c| ≤ 2*δ-2 by linarith)

theorem Supported.iter_two {F : Functional} {δ : ℝ} (h : Supported F δ)
    (hd : 2 ≤ δ) (j : ℕ) :
    shift δ (shift δ F) (square j) ≤ (2*δ)*((2*δ)*F (square j)) := by
  have hsq : ∀ x, 0 ≤ square j x := fun x => sq_nonneg _
  exact (h.step.bound (continuous_square j) hsq).trans (mul_le_mul_of_nonneg_left (h.bound (continuous_square j) hsq) (by linarith))

/-- The two-polynomial estimate, including both parities of the first new
level. No information about any moment beyond n+1 is assumed. -/
theorem two_tests {n : ℕ} (hn : 30 ≤ n) {δ y w A B R : ℝ}
    (hd : 2 ≤ δ) (hy : |y| ≤ δ) (ha : 0 ≤ A)
    {F : Functional} (supp : Supported F δ)
    (mom : Control (residual F w y) n A B R) :
    B ≤ 256 * δ^5 * R := by
  let j := (n-7)/2
  obtain ⟨k,rfl⟩ : ∃ k, n = k+5 := ⟨n-5,by omega⟩
  have hc : |-y| ≤ δ := by rwa [abs_neg]
  have he : |δ| ≤ δ := le_of_eq (abs_of_nonneg (by linarith))
  have h₁ := mom.advance (by omega) hd hc
  rw [cancel] at h₁
  have h₂ := h₁.advance (by omega) hd hc
  have h₃ := h₂.advance (by omega) hd he
  have h₄ := h₃.advance (by omega) hd he
  have h₅ := h₄.advance (by omega) hd he
  have hl := h₂.small (j := j) (by dsimp [j]; omega)
  have t := supp.twist (-y)
  have hd' : 0 ≤ 2*δ := by linarith
  have up := (t.iter_two hd j).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hd') hd')
  have c : 0 ≤ (δ-y)*A := mul_nonneg (sub_nonneg.mpr (abs_le.mp hy).2) ha
  rcases show 2*j+4 = k+2 ∨ 2*j+4 = k+1 by dsimp [j]; omega with h|h
  · have step : 0 ≤ δ^4 * R * (δ-1) :=
      mul_nonneg (mul_nonneg (by positivity) mom.nonneg) (by linarith)
    linarith only [h₄.large h, up, c, step, mul_nonneg (show 0 ≤ δ^4 by positivity) mom.nonneg]
  · have up' := (t.step.step.bound (continuous_square j) (show ∀ x, 0 ≤ square j x from fun _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left up hd')
    linarith only [h₅.large h, up', c, mul_nonneg (show 0 ≤ δ by linarith) ha]

end SpectralBounds.Spectral
