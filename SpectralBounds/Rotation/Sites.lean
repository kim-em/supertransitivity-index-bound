module
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
public import Mathlib.Analysis.Complex.Basic

/-! Inserting a single endomorphism and projecting an initial segment
of a right-associated tensor power. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Rotation
open CategoryTheory MonoidalCategory TauCeti
variable {C : Type} [SmallCategory C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {A : C}

def site (f : A ⟶ A) : (n k : ℕ) → (tensorPow A n ⟶ tensorPow A n)
  | 0, _ => 0
  | n+1, 0 => f ▷ tensorPow A n
  | n+1, k+1 => A ◁ site f n k

def initial (f : A ⟶ A) : (n k : ℕ) → (tensorPow A n ⟶ tensorPow A n)
  | 0, _ => 𝟙 _
  | _+1, 0 => 𝟙 _
  | n+1, k+1 => f ⊗ₘ initial f n k

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem initial_zero (f : A ⟶ A) (n : ℕ) : initial f n 0 = 𝟙 _ := by
  cases n <;> rfl

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem initial_full (f : A ⟶ A) (n : ℕ) : initial f n n = tensorPowMap f n := by
  induction n with
  | zero => rw [initial,tensorPowMap_zero]
  | succ n ih => rw [initial,tensorPowMap_succ,ih]

end SpectralBounds.Arithmetic.Rotation
