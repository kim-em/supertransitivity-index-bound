module
public import SpectralBounds.Positivity.TraceBend
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! Bend a row by testing it against the evaluation of its last leg. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.Triangle
open CategoryTheory MonoidalCategory TauCeti
variable {C : Type} [SmallCategory C] [MonoidalCategory C] [RigidCategory C]
  [DaggerCategory C] [DaggerMonoidalCategory C]
  {A B D P Q R : C}

def bendRow (u : A ⟶ P ⊗ B) : Aᘁ ⊗ P ⟶ Bᘁ :=
  tensorRightHomEquiv _ B Bᘁ _ ((α_ Aᘁ P B).hom ≫ Aᘁ ◁ dagger u ≫ ε_ A Aᘁ) ≫ (λ_ _).hom

omit [DaggerMonoidalCategory C] in
theorem bend_eq (u : A ⟶ P ⊗ B) (f : Aᘁ ⊗ P ⟶ Bᘁ) :
    bendRow u = f ↔ (α_ Aᘁ P B).hom ≫ Aᘁ ◁ dagger u ≫ ε_ A Aᘁ = f ▷ B ≫ ε_ B Bᘁ := by
  conv_rhs => rw [← (tensorRightHomEquiv _ B Bᘁ _).injective.eq_iff, tensorRightHomEquiv_whiskerRight_comp_evaluation]
  exact Iso.comp_inv_eq (λ_ Bᘁ).symm

omit [DaggerMonoidalCategory C] in
theorem bend_eval (u : A ⟶ P ⊗ B) :
    bendRow u ▷ B ≫ ε_ B Bᘁ = (α_ Aᘁ P B).hom ≫ Aᘁ ◁ dagger u ≫ ε_ A Aᘁ :=
  ((bend_eq u _).mp rfl).symm

theorem bend_stack (u : A ⟶ P ⊗ B) (v : B ⟶ Q ⊗ D)
    (e : P ⊗ Q ≅ R) (he : dagger e.hom = e.inv) :
    bendRow (u ≫ P ◁ v ≫ (α_ P Q D).inv ≫ e.hom ▷ D) =
      Aᘁ ◁ e.inv ≫ (α_ Aᘁ P Q).inv ≫ bendRow u ▷ Q ≫ bendRow v := by
  apply (bend_eq _ _).mpr
  simp only [dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,he,
    dagger_associator_inv,comp_whiskerRight,Category.assoc,bend_eval,whiskerLeft_comp]
  calc
    _ = ((Aᘁ ◁ e.inv) ▷ D) ≫ (α_ Aᘁ P Q).inv ▷ D ≫ (α_ (Aᘁ ⊗ P) Q D).hom ≫
      ((Aᘁ : C) ⊗ P) ◁ dagger v ≫ bendRow u ▷ B ≫ ε_ B Bᘁ := by
        rw [bend_eval]
        monoidal
    _ = _ := by rw [whisker_exchange_assoc]; monoidal

variable [PivotalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C]

theorem bend_one
    (h : dagger (ε_ B Bᘁ) = @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B))
    (f : A ⊗ Bᘁ ⟶ P) :
    bendRow (rightBend P A B f) = leftBend A Bᘁ P (dagger f) := by
  apply (bend_eq _ _).mpr
  simp only [leftBend,tensorLeftHomLinearEquiv_symm_apply,tensorLeftHomEquiv,
    Equiv.coe_fn_symm_mk,rightBend,tensorRightHomLinearEquiv_apply,tensorRightHomEquiv,
    Equiv.coe_fn_mk,dagger_comp,dagger_whiskerRight,dagger_whiskerLeft,← h,dagger_dagger,
    dagger_associator_inv,dagger_rightUnitor_inv]
  calc
    _ = (Aᘁ ◁ dagger f) ▷ B ≫ (α_ Aᘁ A Bᘁ).inv ▷ B ≫ (α_ _ _ _).hom ≫
        (Aᘁ ⊗ A) ◁ ε_ B Bᘁ ≫ (ε_ A Aᘁ) ▷ (𝟙_ C) ≫ (ρ_ _).hom := by monoidal
    _ = _ := by rw [whisker_exchange_assoc]; monoidal

end SpectralBounds.Spectral.Triangle
