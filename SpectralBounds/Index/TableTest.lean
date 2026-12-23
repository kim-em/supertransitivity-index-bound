module
public import SpectralBounds.Index.Row
public import SpectralBounds.Cyclotomic.Supported
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Table
open Finset Real
open scoped Classical

variable {I : ℝ} {P r b : ℕ} {t : Test}

theorem gram_mono {p y z : ℝ} (hp : 0 < p) (hy : y ≤ z) (hz : 2*z ≤ p) :
    y * gramFactor y p ≤ z * gramFactor z p := by
  rw [← sub_nonneg, show z * gramFactor z p - y * gramFactor y p =
    (z-y)*(p+1)*(p-z-y)/p^2 by unfold gramFactor; field_simp; ring]
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    (sq_nonneg _)

theorem Valid.pairs (R : Valid I P r t b) {l j : ℕ} (hsize : (l:ℝ) ≤ 2*(cap I+1/4)-1)
    (hg : (l:ℝ) * gramFactor l P ≤ cap I) (hj : 2*j ≤ l) : j ≤ r := by
  by_contra! h
  have hk : 2*(r:ℝ)+2 ≤ l := by exact_mod_cast (show 2*r+2 ≤ l by omega)
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by have := R.range; omega)
  exact R.exclude.not_ge ((gram_mono hp hk (by linarith [R.cutoff])).trans hg)

def Test.eval (t : Test) (z : ℂ) : ℂ :=
  match t with
  | .linear => z
  | .quadratic => 2*z^2-1
  | .cubic => 4*z^3-3*z

theorem Test.real (t : Test) (y : ℝ) : t.eval y = ↑(t.value y) := by
  cases t <;> simp [eval,value]

theorem Test.unit (t : Test) {y : ℝ} (hy : |y| ≤ 1) : |t.value y| ≤ 1 := by
  obtain ⟨ha,hb⟩ := abs_le.mp hy
  cases t <;> simp only [value]
  · exact hy
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1+y) (sq_nonneg (2*y-1))]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1-y) (sq_nonneg (2*y+1))]

theorem Test.count_pos (t : Test) (r : ℕ) : 0 < t.count r := by
  cases t <;> simp [count]

variable {L : Type*} [Field L] [NumberField L] {N B : ℕ} {γ x : L}
  {σ : L →ₐ[ℚ] ℂ}

theorem Test.support (t : Test) {R : Finset L} {F : fixingRoot γ → ℂ}
    (hf : Supported N B γ σ (singles R) F) (hne : ∀ z ∈ R, z ≠ 0)
    (hr : R.card ≤ r) (ht : t = .cubic → r ≤ 1) :
    ∃ S : Finset L, S.card ≤ t.count r ∧ Supported N B γ σ S (fun τ => t.eval (F τ)) := by
  cases t with
  | linear => exact ⟨_, (singles_card R).trans (by simp only [count]; gcongr),hf⟩
  | quadratic => exact ⟨_, (doubles_card R).trans (by simp only [count]; gcongr),hf.quadratic hne⟩
  | cubic => exact ⟨_,triples_card (hr.trans (ht rfl)),hf.cubic hne (hr.trans (ht rfl))⟩

theorem Valid.relative [NeZero N] [NeZero B] [IsCyclotomicExtension {N} ℚ L]
    (R : Valid I P r t b) (hB : primorial P ∣ B) (hd : B ∣ N) (hg : IsPrimitiveRoot γ B)
    {A : Finset L} (hne : ∀ z ∈ A, z ≠ 0) (hr : A.card ≤ r)
    (f : L → ℂ) (hf : Supported N B γ σ (singles A) (fun τ => f (τ.val x)))
    (hy : f x = ↑(X I))
    (others : ∀ τ : fixingRoot γ, τ.val x ≠ x → ∃ y : ℝ, |y| ≤ 1 ∧ f (τ.val x) = y) :
    relativeDegree γ x ≤ b := by
  obtain ⟨S,hs,hs'⟩ := t.support hf hne hr R.cubic
  have hp : 0 < P := by have := R.range; omega
  have hpos : 0 < t.value (X I) := lt_trans zero_lt_one (t.increasing R.xpos le_rfl).1
  have he : ‖t.eval (f x)‖ = t.value (X I) := by
    rw [hy,t.real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
  have hb := hs'.test (fun z => t.eval (f z)) hB hd hp hg (by
    intro τ ht
    obtain ⟨y,hy,hf⟩ := others τ ht
    rw [hf,t.real,Complex.norm_real,Real.norm_eq_abs]
    exact t.unit hy) (he.symm ▸ hpos) (Nat.cast_pos.mpr (t.count_pos r)) (Nat.cast_le.mpr hs)
  rw [he] at hb
  have hrel : (0:ℝ) < relativeDegree γ x := by exact_mod_cast (jointFix γ x).index_pos
  exact_mod_cast (one_div_le_one_div (Nat.cast_pos.mpr R.bpos) hrel).mp (R.orbit.trans hb)
