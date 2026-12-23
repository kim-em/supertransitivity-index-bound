module
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! The left and right actions of tensor-unit scalars on a word. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Spectral.EvenCorner
open CategoryTheory MonoidalCategory TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C]
variable (q : 𝟙_ C ⟶ 𝟙_ C) (X Y : C)

def lscalar : X ⟶ X := (λ_ X).inv ≫ q ▷ X ≫ (λ_ X).hom
def rscalar : X ⟶ X := (ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom

theorem lscalar_tensor : lscalar q (X ⊗ Y) = lscalar q X ▷ Y := by
  unfold lscalar
  monoidal

theorem rscalar_middle : rscalar q X ▷ Y = X ◁ lscalar q Y := by
  unfold rscalar lscalar
  monoidal

theorem lscalar_comm {Z : C} (f : X ⟶ Z) : lscalar q X ≫ f = f ≫ lscalar q Z := by
  simp only [lscalar,Category.assoc,whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]
  rw [leftUnitor_naturality]

theorem rscalar_comm {Z : C} (f : X ⟶ Z) : rscalar q X ≫ f = f ≫ rscalar q Z := by
  simp only [rscalar,Category.assoc,← whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]
  rw [rightUnitor_naturality]

theorem lscalar_unit : lscalar q (𝟙_ C) = q := by
  have e : (λ_ (𝟙_ C)) = (ρ_ (𝟙_ C)) := Iso.ext unitors_equal
  rw [lscalar,e,rightUnitor_naturality,Iso.inv_hom_id_assoc]

variable {X} in
theorem lscalar_idempotent (hq : q ≫ q = q) :
    lscalar q X ≫ lscalar q X = lscalar q X := by
  simp only [lscalar,Category.assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,hq]

theorem pow_lscalar (hq : q ≫ q = q) (hr : rscalar q X = lscalar q X) (n : ℕ) :
    tensorPowMap (lscalar q X) (n+1) = lscalar q (tensorPow X (n+1)) := by
  induction n with
  | zero =>
    rw [tensorPowMap_succ,tensorPowMap_zero,tensorHom_id]
    exact (lscalar_tensor q X (𝟙_ C)).symm
  | succ n ih =>
    erw [tensorPowMap_succ,ih,tensorHom_def,← rscalar_middle,hr,
      ← comp_whiskerRight,lscalar_idempotent q hq]
    exact (lscalar_tensor q X (tensorPow X (n+1))).symm


end SpectralBounds.Spectral.EvenCorner
