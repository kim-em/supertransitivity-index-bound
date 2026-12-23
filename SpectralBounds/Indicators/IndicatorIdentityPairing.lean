module
public import SpectralBounds.Indicators.IndicatorIdentityClosure
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! The two repeated closures are the ordinary and pivotal pairings
of the same two tensor powers. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.IndicatorIdentity
open CategoryTheory CategoryTheory.Limits CategoryTheory.Center MonoidalCategory TauCeti ExactPairing
open scoped Classical
variable {C : Type} [SmallCategory C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
variable (V : C)

omit [RigidCategory C] [PivotalCategory C] in
private theorem cup_tensorTransport {X X' D D' W B : C}
    (x : 𝟙_ C ⟶ X ⊗ X') (y : 𝟙_ C ⟶ D ⊗ D') (g : X' ⟶ B) (j : D' ⟶ W) :
    (x ≫ X ◁ g) ⊗≫ (X ◁ (y ≫ D ◁ j)) ▷ B ⊗≫ 𝟙 ((X ⊗ D) ⊗ (W ⊗ B)) =
      (x ⊗≫ (X ◁ y) ▷ X' ⊗≫ 𝟙 ((X ⊗ D) ⊗ (D' ⊗ X'))) ≫ (X ⊗ D) ◁ (j ⊗ₘ g) := by
  rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  calc
    _ = x ⊗≫ (((X ⊗ 𝟙_ C) ◁ g) ≫ (X ◁ y) ▷ B) ⊗≫ (X ◁ D ◁ j) ▷ B ⊗≫
        𝟙 ((X ⊗ D) ⊗ (W ⊗ B)) := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

omit [RigidCategory C] [PivotalCategory C] in
private theorem cap_tensorTransport {X X' D D' W B : C}
    (q : D ⊗ W ⟶ 𝟙_ C) (p : X ⊗ X' ⟶ 𝟙_ C) (r : X ⊗ B ⟶ 𝟙_ C)
    (g : X' ⟶ B) (j : D' ⟶ W) (hr : X ◁ g ≫ r = p) :
    (𝟙 ((X ⊗ D) ⊗ (D' ⊗ X')) ⊗≫ X ◁ (D ◁ j ≫ q) ▷ X' ⊗≫ p) =
      ((X ⊗ D) ◁ (j ⊗ₘ g)) ≫
        (𝟙 ((X ⊗ D) ⊗ (W ⊗ B)) ⊗≫ (X ◁ q) ▷ B ⊗≫ r) := by
  let u := X ◁ (D ◁ j ≫ q)
  have rhs :
      ((X ⊗ D) ◁ (j ⊗ₘ g)) ≫
        (𝟙 ((X ⊗ D) ⊗ (W ⊗ B)) ⊗≫ (X ◁ q) ▷ B ⊗≫ r) =
      𝟙 ((X ⊗ D) ⊗ (D' ⊗ X')) ⊗≫ (((X ⊗ (D ⊗ D')) ◁ g) ≫ u ▷ B) ⊗≫ r := by
    dsimp only [u]
    simp only [tensorHom_def', MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    monoidal
  rw [rhs, whisker_exchange, ← hr]
  monoidal

def wordDualIso : ∀ n, (tensorPow Vᘁ n)ᘁ ≅ rightAppendPow V n
  | 0 => rightDualUnitIso C
  | n+1 => rightDualTensorIso Vᘁ (tensorPow Vᘁ n) ≪≫
      tensorIso (wordDualIso n) (pivotalIsoApp V).symm

theorem wordCup_pairing (n : ℕ) :
    wordCup V n = η_ (tensorPow Vᘁ n) (tensorPow Vᘁ n)ᘁ ≫
      tensorPow Vᘁ n ◁ (wordDualIso V n).hom := by
  induction n with
  | zero =>
    exact unitors_inv_equal.trans (coevaluation_comp_whiskerLeft_rightDualUnitIso_hom (C := C)).symm
  | succ n ih =>
    simp only [wordCup, wordDualIso, tensorPow, rightAppendPow, Iso.trans_hom]
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
      coevaluation_comp_whiskerLeft_rightDualTensorIso_hom, tensor_coevaluation]
    rw [ih, coevP, pivotalExactPairing_coevaluation]
    exact cup_tensorTransport _ _ _ _

theorem pivotalCap_dual (X : C) :
    Xᘁ ◁ (pivotalIsoApp X).hom ≫ evalP Xᘁ = ε_ X Xᘁ := by
  rw [evalP, pivotalExactPairing_evaluation, ← Category.assoc, ← tensorHom_def',
    pivotalIsoApp_tensorHom_comp_evaluation]

theorem pivotalCap_unit :
    evalP (𝟙_ C) = 𝟙_ C ◁ (rightDualUnitIso C).hom ≫ (λ_ (𝟙_ C)).hom := by
  rw [evalP, pivotalExactPairing_evaluation, pivotalIsoApp_unit_hom, doubleRightDualFunctor_ε,
    comp_whiskerRight, Category.assoc, rightMate_comp_evaluation]
  rw [← whisker_exchange_assoc]
  have e := rightDualIso_inv_whiskerRight_evaluation
    (RightRigidCategory.rightDual (𝟙_ C)).exact (@exactPairingUnit C _ _)
  rw [e, ExactPairing.unit_evaluation, unitors_equal, rightDualUnitIso_hom]

theorem wordCap_pairing (n : ℕ) :
    tensorPow Vᘁ n ◁ (wordDualIso V n).hom ≫ wordCap V n =
      evalP (tensorPow Vᘁ n) := by
  induction n with
  | zero => exact pivotalCap_unit.symm
  | succ n ih =>
    simp only [wordCap, wordDualIso, tensorPow, rightAppendPow, Iso.trans_hom]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    symm
    rw [evalP, pivotalExactPairing_tensor_evaluation]
    dsimp only [monoidalComp]
    congr 1
    rw [@tensor_evaluation _ _ _ _ _ _ _ (pivotalExactPairing (tensorPow Vᘁ n))
      (pivotalExactPairing Vᘁ)]
    rw [← evalP, ← ih]
    have hr : (Vᘁ : C) ◁ (pivotalIsoApp V).inv ≫ ε_ V Vᘁ = evalP (Vᘁ : C) := by
      rw [← pivotalCap_dual, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    have ht : (wordDualIso V n ⊗ᵢ (pivotalIsoApp V).symm).hom =
        (wordDualIso V n).hom ⊗ₘ (pivotalIsoApp V).inv := rfl
    rw [ht]
    simpa only [evalP, monoidalComp, Category.assoc] using
      cap_tensorTransport (wordCap V n) (evalP (Vᘁ : C)) (ε_ V Vᘁ)
        (pivotalIsoApp V).inv (wordDualIso V n).hom hr

end SpectralBounds.Arithmetic.IndicatorIdentity
