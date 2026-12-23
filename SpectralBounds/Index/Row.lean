module
public import SpectralBounds.Degree.CosetVariance
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Rational witnesses for the compact-range table. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Table
open Real Finset

inductive Test | linear | quadratic | cubic

def Test.value (t : Test) (x : ℝ) : ℝ :=
  match t with
  | .linear => x
  | .quadratic => 2*x^2-1
  | .cubic => 4*x^3-3*x

def Test.count (t : Test) (r : ℕ) : ℕ :=
  match t with
  | .linear => 1+2*r
  | .quadratic => 1+2*r+2*r^2
  | .cubic => 7

def width (I : ℝ) := 2 + 1.0001 * √I

def X (I : ℝ) := 2*I / width I - 1

def cap (I : ℝ) := 0.001 + (width I)^2/8 * (1+√(log (width I/4) + 0.001))

def phi (P : ℕ) := ∏ p ∈ Nat.primesLE P, (p-1)

theorem doubled_totient {P : ℕ} (hp : 2 ≤ P) :
    (2 * primorial P).totient = 2 * phi P := by
  have h := Nat.totient_mul_prod_primeFactors (2 * primorial P)
  have h2 : 2 ∈ Nat.primesLE P := Nat.mem_primesLE.mpr ⟨hp,Nat.prime_two⟩
  rw [Nat.primeFactors_mul (by decide) (primorial_ne_zero _), Nat.prime_two.primeFactors,
    primeFactors_primorial, singleton_union, insert_eq_of_mem h2,
    ← primorial_eq_prod_primesLE] at h
  apply Nat.eq_of_mul_eq_mul_right (primorial_pos P)
  rw [h]
  unfold phi
  ring

/-- The inequalities needed at each index in a row. -/
structure Valid (I : ℝ) (P r : ℕ) (t : Test) (b : ℕ) : Prop where
  range : 2 ≤ P ∧ P ≤ 96
  cubic : t = .cubic → r ≤ 1
  cutoff : 4 * (cap I + 1/4) ≤ P
  exclude : cap I < (2*(r:ℝ)+2) * gramFactor (2*r+2) P
  xpos : 1 < X I
  bpos : 0 < b
  orbit : (1-((t.count r:ℝ)-1)/P)/t.count r - 1/(t.value (X I))^2 ≥ 1/(b:ℝ)
  degree : ∀ E : ℝ, 1 ≤ E → E ≤ (b:ℝ)*phi P →
    576 * E * (I-1)^2 * log (32*E*(I-1))^2 + 1 < exp (6*I)

structure Row (a h : ℝ) (P r : ℕ) (t : Test) (b : ℕ)
    (A H u V x : ℝ) (m n d : ℕ) : Prop where
  range : 2 ≤ P ∧ P ≤ 96
  cubic : t = .cubic → r ≤ 1
  lo : 21/4 ≤ a
  roots : 0 ≤ A ∧ a ≤ A^2 ∧ 0 ≤ H ∧ h ≤ H^2
  upper : 0 ≤ u ∧ 0 ≤ u^2-0.001 ∧
    (2+1.0001*H)/4 ≤ (1+(u^2-0.001)/64)^64
  variance : 0.001 + (2+1.0001*H)^2/8 * (1+u) ≤ V
  cutoff : 4 * (V + 1/4) ≤ P
  exclude : V < (2*(r:ℝ)+2) * gramFactor (2*r+2) P
  lower : 1 < x ∧ x ≤ 2*a/(2+1.0001*A)-1
  bpos : 0 < b
  orbit : (1-((t.count r:ℝ)-1)/P)/t.count r - 1/(t.value x)^2 ≥ 1/(b:ℝ)
  totient : phi P = d
  logbound : 32*((b:ℝ)*d)*(h-1) ≤ 2.71^m
  exponent : n ≤ 6*a
  degree : 576 * ((b:ℝ)*d) * (h-1)^2 * (m:ℝ)^2 + 1 < 2.71^n

theorem exp_bound (n : ℕ) : (2.71:ℝ)^n ≤ exp n := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
    (by linarith [exp_one_gt_d9] : 2.71 ≤ exp 1) n
  rwa [← exp_natCast_mul, mul_one] at h

theorem Test.increasing (t : Test) {x y : ℝ} (h : 1 < x) (h' : x ≤ y) :
    1 < t.value x ∧ t.value x ≤ t.value y := by
  cases t <;> simp only [Test.value]
  · exact ⟨h,h'⟩
  · constructor <;> nlinarith
  · constructor
    · nlinarith [mul_pos (sub_pos.mpr h) (show 0 < (2*x+1)^2 by nlinarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 4*(y^2+x*y+x^2)-3 by nlinarith)]

theorem X_mono {a I : ℝ} (ha : 0 ≤ a) (hi : a ≤ I) : X a ≤ X I := by
  have h := sqrt_le_sqrt hi
  unfold X width
  apply sub_le_sub_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : a * √I ≤ I * √a := by
    have t := mul_le_mul_of_nonneg_right h (show 0 ≤ √a * √I by positivity)
    nlinarith only [t, congrArg (· * √I) (sq_sqrt ha), congrArg (· * √a) (sq_sqrt (ha.trans hi))]
  linarith

theorem width_bounds {I : ℝ} (hi : 21/4 ≤ I) : 4 ≤ width I ∧ width I ≤ I := by
  have h := sq_sqrt (by linarith : 0 ≤ I)
  have hs : 2 ≤ √I := by nlinarith [sqrt_nonneg I]
  unfold width
  constructor <;> nlinarith

variable {a h I A H u V x : ℝ} {P r b m n d : ℕ} {t : Test}

theorem Row.cap_le (R : Row a h P r t b A H u V x m n d) (ha : a ≤ I) (hh : I ≤ h) :
    cap I ≤ V := by
  obtain ⟨_,_,hH,hH'⟩ := R.roots
  obtain ⟨hu,hu',he⟩ := R.upper
  have hw := (width_bounds (R.lo.trans ha)).1
  have hw' : width I ≤ 2+1.0001*H := by
    unfold width
    have := (sqrt_le_iff.mpr ⟨hH,hh.trans hH'⟩)
    gcongr
  have hl : log (width I/4) ≤ u^2 - 0.001 := by
    apply (log_le_iff_le_exp (by linarith)).mpr
    refine le_trans (by linarith : width I/4 ≤ (2+1.0001*H)/4) (he.trans ?_)
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (u^2-0.001)/64)
      (by linarith [add_one_le_exp ((u^2-0.001)/64)] :
        1 + (u^2-0.001)/64 ≤ exp ((u^2-0.001)/64)) 64
    rw [← exp_natCast_mul, show (↑(64:ℕ):ℝ)*((u^2-0.001)/64) = u^2-0.001 by norm_num; ring] at hpow
    exact hpow
  have hs : √(log (width I/4)+0.001) ≤ u := sqrt_le_iff.mpr ⟨hu,by linarith⟩
  apply le_trans _ R.variance
  unfold cap
  have : 0 ≤ width I := by linarith
  gcongr

theorem Row.valid (R : Row a h P r t b A H u V x m n d) (ha : a ≤ I) (hh : I ≤ h) :
    Valid I P r t b := by
  have hlo := R.lo
  have hc := R.cap_le ha hh
  have hx : x ≤ X I := by
    apply le_trans _ (X_mono (by linarith : 0 ≤ a) ha)
    have he : √a ≤ A := sqrt_le_iff.mpr ⟨R.roots.1,R.roots.2.1⟩
    apply R.lower.2.trans
    unfold X width
    have : 0 ≤ a := by linarith
    gcongr
  refine ⟨R.range,R.cubic,by linarith [R.cutoff],hc.trans_lt R.exclude,
    R.lower.1.trans_le hx,R.bpos,?_,?_⟩
  · obtain ⟨h1,h2⟩ := t.increasing R.lower.1 hx
    exact R.orbit.trans (sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) h2 2)) _)
  · intro E he he'
    rw [R.totient] at he'
    have hi : 1 ≤ I-1 := by linarith
    have hp : 1 ≤ 32*E*(I-1) := by nlinarith
    have hl : log (32*E*(I-1)) ≤ m := by
      apply (log_le_iff_le_exp (by linarith)).mpr
      refine le_trans ?_ (R.logbound.trans (exp_bound m))
      gcongr
    have hn := log_nonneg hp
    have hne : (n:ℝ) ≤ 6*I := by linarith [R.exponent]
    refine lt_of_le_of_lt ?_ (R.degree.trans_le ((exp_bound n).trans (exp_le_exp.mpr hne)))
    gcongr
