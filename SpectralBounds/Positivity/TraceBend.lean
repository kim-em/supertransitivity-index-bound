module
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
public import TauCeti.CategoryTheory.Dagger.Monoidal
public import Mathlib.Analysis.Complex.Basic

/-! Frobenius reciprocity preserves the unnormalized trace pairing.
The scalar on the endomorphisms of the tensor unit need only identify
the two closures. The unit need not be simple. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.Triangle
open CategoryTheory MonoidalCategory TauCeti
variable {C : Type} [SmallCategory C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [DaggerCategory C] [DaggerMonoidalCategory C]

variable (A B X Y : C)

def leftBend := (tensorLeftHomLinearEquiv ℂ X A Aᘁ B).symm

def rightBend : (X ⊗ Yᘁ ⟶ B) ≃ₗ[ℂ] (X ⟶ B ⊗ Y) :=
  letI := pivotalExactPairing Y
  tensorRightHomLinearEquiv ℂ X Yᘁ Y B

def turnRect : (X ⊗ Yᘁ ⟶ A ⊗ B) ≃ₗ[ℂ] (Aᘁ ⊗ X ⟶ B ⊗ Y) :=
  (leftBend A B (X ⊗ Yᘁ)).trans
    ((Linear.homCongr ℂ (α_ Aᘁ X Yᘁ).symm (Iso.refl B)).trans (rightBend B (Aᘁ ⊗ X) Y))

variable {A B X Y}

theorem leftBend_trace
    (h : dagger (ε_ A Aᘁ) = @ExactPairing.coevaluation C _ _ Aᘁ A (pivotalExactPairing A))
    (f g : X ⟶ A ⊗ B) :
    leftTrace (leftBend A B X f ≫ dagger (leftBend A B X g)) = leftTrace (f ≫ dagger g) := by
  rw [leftTrace_comm,leftTrace_comm f,← leftTrace_leftPartialTrace]
  simp only [leftBend,tensorLeftHomLinearEquiv_symm_apply,tensorLeftHomEquiv,
    Equiv.coe_fn_symm_mk,dagger_comp,dagger_leftUnitor_hom,
    dagger_whiskerRight,h,dagger_associator_inv,dagger_whiskerLeft,Category.assoc,
    leftPartialTrace_def,whiskerLeft_comp]

theorem rightBend_trace
    (h : dagger (@ExactPairing.evaluation C _ _ Yᘁ Y (pivotalExactPairing Y)) = η_ Y Yᘁ)
    (f g : X ⊗ Yᘁ ⟶ B) :
    rightTrace (rightBend B X Y f ≫ dagger (rightBend B X Y g)) = rightTrace (f ≫ dagger g) := by
  obtain ⟨f,rfl⟩ := (rightBend B X Y).symm.surjective f
  obtain ⟨g,rfl⟩ := (rightBend B X Y).symm.surjective g
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,rightTrace_comm,
    rightTrace_tensorObj,rightTrace_comm ((rightBend B X Y).symm f)]
  simp only [rightBend,tensorRightHomLinearEquiv_symm_apply,tensorRightHomEquiv,
    Equiv.coe_fn_symm_mk,dagger_comp,dagger_rightUnitor_hom,dagger_whiskerLeft,h,
    dagger_associator_hom,dagger_whiskerRight,Category.assoc,comp_whiskerRight]

theorem turnRect_trace (scalar : (𝟙_ C ⟶ 𝟙_ C) →ₗ[ℂ] ℂ)
    (balance : ∀ {Z : C} (u : Z ⟶ Z), scalar (leftTrace u) = scalar (rightTrace u))
    (hA : dagger (ε_ A Aᘁ) = @ExactPairing.coevaluation C _ _ Aᘁ A (pivotalExactPairing A))
    (hY : dagger (@ExactPairing.evaluation C _ _ Yᘁ Y (pivotalExactPairing Y)) = η_ Y Yᘁ)
    (f g : X ⊗ Yᘁ ⟶ A ⊗ B) :
    scalar (leftTrace (turnRect A B X Y f ≫ dagger (turnRect A B X Y g))) =
      scalar (leftTrace (f ≫ dagger g)) := by
  simp only [turnRect,LinearEquiv.trans_apply]
  rw [balance,rightBend_trace hY,← balance,← leftBend_trace hA]
  let u := leftBend A B (X ⊗ Yᘁ) f
  let v := leftBend A B (X ⊗ Yᘁ) g
  let e := α_ Aᘁ X Yᘁ
  change scalar (leftTrace (((e.hom ≫ u) ≫ 𝟙 B) ≫ dagger ((e.hom ≫ v) ≫ 𝟙 B))) =
    scalar (leftTrace (u ≫ dagger v))
  rw [Category.comp_id,Category.comp_id,dagger_comp,Category.assoc,leftTrace_comm e.hom]
  simp [e]

omit [DaggerCategory C] [DaggerMonoidalCategory C] in
theorem turnRect_comp {P : C} (f : X ⊗ Yᘁ ⟶ P) (g : P ⟶ A ⊗ B) :
    turnRect A B X Y (f ≫ g) =
      Aᘁ ◁ rightBend P X Y f ≫ (α_ Aᘁ P Y).inv ≫ leftBend A B P g ▷ Y := by
  change rightBend B (Aᘁ ⊗ X) Y (((α_ Aᘁ X Yᘁ).hom ≫ leftBend A B _ (f ≫ g)) ≫ 𝟙 B) = _
  have h : leftBend A B _ (f ≫ g) = Aᘁ ◁ f ≫ leftBend A B P g := by
    simp [leftBend,tensorLeftHomEquiv]
  rw [h,Category.comp_id]
  simp only [rightBend,tensorRightHomLinearEquiv_apply,tensorRightHomEquiv,Equiv.coe_fn_mk]
  monoidal

end SpectralBounds.Spectral.Triangle
