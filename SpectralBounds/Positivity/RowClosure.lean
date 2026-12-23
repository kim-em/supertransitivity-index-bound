module
public import SpectralBounds.Positivity.Turn
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! Close a row by the ordinary coevaluation. The adjoint of the
resulting vector is the partial trace of the turned row. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.Triangle
open CategoryTheory MonoidalCategory TauCeti
variable {C : Type} [SmallCategory C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {A P : C}

def vector (u : A ⟶ P ⊗ A) : 𝟙_ C ⟶ P :=
  η_ A Aᘁ ≫ (rightBend P A A).symm u

theorem vector_pair (u : A ⟶ P ⊗ A) (g : P ⟶ 𝟙_ C) :
    rightTrace (u ≫ g ▷ A ≫ (λ_ A).hom) = vector u ≫ g := by
  simp only [rightTrace_def,vector,rightBend,tensorRightHomLinearEquiv_symm_apply,
    tensorRightHomEquiv,Equiv.coe_fn_symm_mk,comp_whiskerRight,Category.assoc]
  calc
    _ = η_ A Aᘁ ≫ u ▷ Aᘁ ≫ (α_ _ _ _).hom ≫ g ▷ (A ⊗ Aᘁ) ≫
      (𝟙_ C) ◁ (@ExactPairing.evaluation C _ _ Aᘁ A (pivotalExactPairing A)) ≫
      (λ_ _).hom := by monoidal
    _ = _ := by rw [← whisker_exchange_assoc]; monoidal

theorem close_bend (f : P ⟶ A ⊗ Aᘁ) (Y : C) :
    leftPartialTrace ((α_ Aᘁ P Y).inv ≫ leftBend A Aᘁ P f ▷ Y) =
      (f ≫ @ExactPairing.evaluation C _ _ Aᘁ A (pivotalExactPairing A)) ▷ Y ≫ (λ_ Y).hom := by
  have h : (λ_ P).inv ≫ η_ A Aᘁ ▷ P ≫ (α_ A Aᘁ P).hom ≫ A ◁ leftBend A Aᘁ P f = f :=
    by rw [leftBend,tensorLeftHomLinearEquiv_symm_apply]; exact (tensorLeftHomEquiv P A Aᘁ Aᘁ).apply_symm_apply f
  rw [leftPartialTrace_def,pivotalExactPairing_coevaluation,pivotalIsoApp_rightDual_inv,
    coevaluation_comp_rightAdjointMate,pivotalExactPairing_evaluation]
  calc
    _ = ((λ_ P).inv ≫ η_ A Aᘁ ▷ P ≫ (α_ A Aᘁ P).hom ≫
        (pivotalIsoApp A).hom ▷ (Aᘁ ⊗ P) ≫ ((Aᘁ : C)ᘁ : C) ◁ leftBend A Aᘁ P f ≫
        ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ▷ Y ≫ (λ_ Y).hom := by monoidal
    _ = _ := by
      rw [← whisker_exchange_assoc]
      conv_rhs => lhs; arg 1; lhs; rw [← h]
      simp only [Category.assoc]

variable [DaggerCategory C] [DaggerMonoidalCategory C]

theorem close_turn
    (cap : dagger (ε_ A Aᘁ) = @ExactPairing.coevaluation C _ _ Aᘁ A (pivotalExactPairing A))
    (cup : dagger (@ExactPairing.evaluation C _ _ Aᘁ A (pivotalExactPairing A)) = η_ A Aᘁ)
    (u : A ⟶ P ⊗ A) (Y : C) :
    leftPartialTrace ((α_ Aᘁ P Y).inv ≫ bendRow u ▷ Y) =
      dagger (vector u) ▷ Y ≫ (λ_ Y).hom := by
  obtain ⟨f,rfl⟩ := (rightBend P A A).surjective u
  rw [bend_one cap,close_bend,vector,LinearEquiv.symm_apply_apply,dagger_comp,← cup,dagger_dagger]

end SpectralBounds.Spectral.Triangle
