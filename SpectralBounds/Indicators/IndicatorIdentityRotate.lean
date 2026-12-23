module
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! Closing a rectangular pairing around its last tensor factor computes
the entry of inverse pivotal rotation. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.IndicatorIdentity
open CategoryTheory MonoidalCategory TauCeti
open scoped Classical
variable {C : Type} [SmallCategory C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
variable (k : Type) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

def rotateEquiv (A Y : C) : (𝟙_ C ⟶ A ⊗ Y) ≃ₗ[k] (𝟙_ C ⟶ Y ⊗ A) :=
  letI := pivotalExactPairing A
  (tensorLeftHomLinearEquiv k (𝟙_ C) A Aᘁ Y).symm.trans
    ((Linear.homCongr k ((ρ_ Aᘁ).trans (λ_ Aᘁ).symm) (Iso.refl Y)).trans
      (tensorRightHomLinearEquiv k (𝟙_ C) Aᘁ A Y))

theorem rotateEquiv_apply {A Y : C} (f : 𝟙_ C ⟶ A ⊗ Y) :
    rotateEquiv k A Y f = pivotalRotate f := by
  rw [rotateEquiv, pivotalRotate_def]
  simp only [LinearEquiv.trans_apply, tensorRightHomLinearEquiv_apply,
    tensorLeftHomLinearEquiv_symm_apply, tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    Linear.homCongr_apply, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  monoidal

def evalP (A : C) :=
  @ExactPairing.evaluation C _ _ Aᘁ A (pivotalExactPairing A)

/-- The back rotation opens the ordinary cup and closes the pivotal cap. -/
theorem rotateEquiv_symm_apply {A Y : C} (g : 𝟙_ C ⟶ Y ⊗ A) :
    (rotateEquiv k A Y).symm g =
      η_ A Aᘁ ⊗≫ (A ◁ g) ▷ Aᘁ ⊗≫ A ◁ Y ◁ evalP A ⊗≫ 𝟙 (A ⊗ Y) := by
  rw [rotateEquiv]
  simp only [LinearEquiv.symm_trans_apply, tensorLeftHomLinearEquiv_apply,
    tensorRightHomLinearEquiv_symm_apply, LinearEquiv.symm_symm, tensorLeftHomEquiv,
    tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Linear.homCongr_symm_apply, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_inv, Category.comp_id, evalP]
  monoidal

theorem trace_rotate {A Y : C} (f : A ⊗ Y ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ Y ⊗ A) :
    rightTrace (𝟙 A ⊗≫ A ◁ g ⊗≫ f ▷ A ⊗≫ 𝟙 A) =
      (rotateEquiv k A Y).symm g ≫ f := by
  rw [rightTrace_def, rotateEquiv_symm_apply]
  calc
    _ = η_ A Aᘁ ⊗≫ (A ◁ g) ▷ Aᘁ ⊗≫
      (f ▷ (A ⊗ Aᘁ) ≫ (𝟙_ C) ◁ evalP A) ⊗≫ 𝟙 (𝟙_ C) := by
        unfold evalP
        monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

def rotatePow (A : C) (n : ℕ) :
    (𝟙_ C ⟶ tensorPow A (n+1)) ≃ₗ[k] (𝟙_ C ⟶ tensorPow A (n+1)) :=
  (rotateEquiv k A (tensorPow A n)).trans (Linear.homCongr k (Iso.refl _) (tensorPowSuccIso A n))

theorem rotatePow_apply (A : C) (n : ℕ) (f : 𝟙_ C ⟶ tensorPow A (n+1)) :
    rotatePow k A n f = frobeniusSchurRotate A n f := by
  rw [rotatePow, LinearEquiv.trans_apply, rotateEquiv_apply, frobeniusSchurRotate_def]
  simp [Linear.homCongr_apply]

end SpectralBounds.Arithmetic.IndicatorIdentity
