module
public import TauCeti.CategoryTheory.Monoidal.Center.Induction.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Center.Pivotal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! Transport a central twist across an end projection by naturality. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.IndicatorIdentity
open CategoryTheory CategoryTheory.Limits CategoryTheory.Center TauCeti MonoidalCategory
open scoped Classical
variable {C : Type} [SmallCategory C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategory C]

def coevP (B : C) :=
  @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B)

/-- Move the final leg of the inverse twist back across its cup. -/
theorem untwist (Z : Center C) {B : C} (f : Z.1 ⟶ B) :
    ((balancedOfBraidedPivotal (Center C)).twist.inv.app Z).f ≫ f =
      𝟙 Z.1 ⊗≫ Z.1 ◁ coevP B ⊗≫
        ((Z.2.β Bᘁ).hom ≫ Bᘁ ◁ f) ▷ B ⊗≫ ε_ B Bᘁ ▷ B ⊗≫ 𝟙 B := by
  let A : C := Z.1
  have h := Z.2.naturality (rightAdjointMate f)
  rw [balancedOfBraidedPivotal_twist_inv_app_f]
  change ((ρ_ A).inv ≫ A ◁ coevP A ≫ (α_ A Aᘁ A).inv ≫ (Z.2.β Aᘁ).hom ▷ A ≫
    ε_ A Aᘁ ▷ A ≫ (λ_ A).hom) ≫ f = _
  calc
    _ = 𝟙 A ⊗≫ A ◁ (coevP A ≫ Aᘁ ◁ f) ⊗≫ (Z.2.β Aᘁ).hom ▷ B ⊗≫ ε_ A Aᘁ ▷ B ⊗≫ 𝟙 B := by
      simp only [Category.assoc]
      erw [← leftUnitor_naturality, ← whisker_exchange_assoc (ε_ A Aᘁ) f,
        ← whisker_exchange_assoc (Z.2.β Aᘁ).hom f,
        ← associator_inv_naturality_right_assoc]
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
      monoidal
    _ = 𝟙 A ⊗≫ A ◁ (coevP B ≫ (rightAdjointMate f) ▷ B) ⊗≫ (Z.2.β Aᘁ).hom ▷ B ⊗≫ ε_ A Aᘁ ▷ B ⊗≫ 𝟙 B := by
      rw [coevP, coevP, pivotalExactPairing_coevaluation_comp_rightAdjointMate_whiskerRight]
    _ = 𝟙 A ⊗≫ A ◁ coevP B ⊗≫ ((A ◁ (rightAdjointMate f)) ≫ (Z.2.β Aᘁ).hom) ▷ B ⊗≫ ε_ A Aᘁ ▷ B ⊗≫ 𝟙 B := by
      rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
      monoidal
    _ = 𝟙 A ⊗≫ A ◁ coevP B ⊗≫ (Z.2.β Bᘁ).hom ▷ B ⊗≫ ((rightAdjointMate f) ▷ A ≫ ε_ A Aᘁ) ▷ B ⊗≫ 𝟙 B := by
      rw [h, comp_whiskerRight, comp_whiskerRight]
      monoidal
    _ = _ := by
      rw [rightAdjointMate_comp_evaluation, comp_whiskerRight, comp_whiskerRight]
      monoidal


section Fusion
variable (k : Type) [Field k] [IsAlgClosed k]
  [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [Fintype (SimpleClasses C)]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
attribute [local instance] Abelian.hasFiniteBiproducts
variable (V : C)

/-- The half braiding followed by the projection to the unit summand. -/
def uncurried (Y : C) : inductionObj V ⊗ Y ⟶ Y ⊗ V :=
  inductionβHom k V Y ≫ Y ◁ (forgetInductionAdjunction k C).counit.app V

omit [PivotalCategory C] [Simple (𝟙_ C)] in
theorem endπ_uncurried (Y : C) :
    inductionEndπ V Y =
      (tensorRightHomEquiv (inductionObj V) Y Yᘁ (Y ⊗ V)) (uncurried k V Y) ≫
        (α_ Y V Yᘁ).hom := by
  let L := forgetInductionAdjunction k C
  let u : inductionObj V ⟶ inductionObj (inductionObj V) :=
    (L.unit.app (inductionCenterObj k V)).f
  let p : inductionObj V ⟶ V := L.counit.app V
  have tri : u ≫ inductionMap p = 𝟙 (inductionObj V) :=
    congrArg (fun g : inductionCenterObj k V ⟶ inductionCenterObj k V => g.f)
      (L.right_triangle_components V)
  have ht :
      u ≫ inductionEndπ (inductionObj V) Y =
        (ρ_ _).inv ≫ inductionObj V ◁ η_ Y Yᘁ ≫ (α_ (inductionObj V) Y Yᘁ).inv ≫
          inductionβHom k V Y ▷ Yᘁ ≫ (α_ Y (inductionObj V) Yᘁ).hom :=
    by
      have e := forgetInductionAdjunction_unit_app_f_comp_endπ k C (inductionCenterObj k V) Y
      rw [inductionCenterObj_snd, inductionHalfBraiding_β_hom] at e
      exact e
  calc
    _ = (u ≫ inductionMap p) ≫ inductionEndπ V Y := by rw [tri, Category.id_comp]
    _ = (u ≫ inductionEndπ (inductionObj V) Y) ≫ Y ◁ p ▷ Yᘁ := by
      have e := inductionMap_comp_inductionEndπ p Y
      exact (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) e).trans (Category.assoc _ _ _).symm)
    _ = _ := by
      rw [ht]
      simp only [uncurried, tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight]
      monoidal

def inverseTwist : inductionCenterObj k V ⟶ inductionCenterObj k V :=
  (balancedOfBraidedPivotal (Center C)).twist.inv.app _

/-- Close the two new strands around the middle letter. -/
def contract (Y : C) (g : inductionObj V ⊗ (Y ⊗ Vᘁ) ⟶ (Y ⊗ Vᘁ) ⊗ V) :
    inductionObj V ⊗ Y ⟶ Y ⊗ V :=
  𝟙 _ ⊗≫ (inductionObj V ⊗ Y) ◁ coevP V ⊗≫ g ▷ V ⊗≫ Y ◁ (ε_ V Vᘁ ▷ V) ⊗≫ 𝟙 _

omit [Simple (𝟙_ C)] in
theorem inverseTwist_uncurried (Y : C) :
    (inverseTwist k V).f ▷ Y ≫ uncurried k V Y =
      contract V Y (uncurried k V (Y ⊗ Vᘁ)) := by
  let A := inductionObj V
  let p : A ⟶ V := (forgetInductionAdjunction k C).counit.app V
  have hcentral :
      (inverseTwist k V).f ▷ Y ≫ inductionβHom k V Y =
        inductionβHom k V Y ≫ Y ◁ (inverseTwist k V).f :=
    by
      have e := (inverseTwist k V).comm Y
      rw [inductionCenterObj_snd, inductionHalfBraiding_β_hom] at e
      exact e
  have htw :
      (inverseTwist k V).f ≫ p =
        𝟙 A ⊗≫ A ◁ coevP V ⊗≫ uncurried k V Vᘁ ▷ V ⊗≫ ε_ V Vᘁ ▷ V ⊗≫ 𝟙 V :=
    by
      have e := untwist (inductionCenterObj k V) p
      rw [inductionCenterObj_snd, inductionHalfBraiding_β_hom] at e
      exact e
  change (inverseTwist k V).f ▷ Y ≫ (inductionβHom k V Y ≫ Y ◁ p) = _
  erw [← Category.assoc, hcentral, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, htw]
  let b : A ⊗ Y ⟶ Y ⊗ A := inductionβHom k V Y
  let t : A ⊗ Vᘁ ⟶ Vᘁ ⊗ V := uncurried k V Vᘁ
  have hβ : uncurried k V (Y ⊗ Vᘁ) =
      (α_ A Y Vᘁ).inv ≫ b ▷ Vᘁ ≫ (α_ Y A Vᘁ).hom ≫ Y ◁ t ≫ (α_ Y Vᘁ V).inv := by
    rw [uncurried, inductionβHom_tensor]
    change ((α_ A Y Vᘁ).inv ≫ b ▷ Vᘁ ≫ (α_ Y A Vᘁ).hom ≫
      Y ◁ inductionβHom k V Vᘁ ≫ (α_ Y Vᘁ A).inv) ≫ (Y ⊗ Vᘁ) ◁ p = _
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← associator_inv_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc]
    rfl
  have cup_exchange : b ≫ (ρ_ (Y ⊗ A)).inv ≫ (Y ⊗ A) ◁ coevP V =
      (ρ_ (A ⊗ Y)).inv ≫ (A ⊗ Y) ◁ coevP V ≫ b ▷ (Vᘁ ⊗ V) := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange]
  calc
    _ = (b ≫ (ρ_ (Y ⊗ A)).inv ≫ (Y ⊗ A) ◁ coevP V) ⊗≫
        Y ◁ t ▷ V ⊗≫ Y ◁ (ε_ V Vᘁ ▷ V) ⊗≫ 𝟙 (Y ⊗ V) := by monoidal
    _ = _ := by
      rw [cup_exchange, contract, hβ, comp_whiskerRight, comp_whiskerRight,
        comp_whiskerRight, comp_whiskerRight]
      monoidal

/-- Uncurried twist powers carry a sequence of closures of adjacent strands. -/
def contractIterate : (n : ℕ) → (Y : C) → (inductionObj V ⊗ Y ⟶ Y ⊗ V)
  | 0, Y => uncurried k V Y
  | n+1, Y => contract V Y (contractIterate n (Y ⊗ Vᘁ))

omit [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] in
theorem contract_precomp {Y : C} (d : inductionObj V ⟶ inductionObj V)
    (g : inductionObj V ⊗ (Y ⊗ Vᘁ) ⟶ (Y ⊗ Vᘁ) ⊗ V) :
    d ▷ Y ≫ contract V Y g = contract V Y (d ▷ (Y ⊗ Vᘁ) ≫ g) := by
  unfold contract
  rw [comp_whiskerRight]
  have h := whisker_exchange (d ▷ Y) (coevP V)
  calc
    _ = (d ▷ Y ≫ (ρ_ (inductionObj V ⊗ Y)).inv ≫ (inductionObj V ⊗ Y) ◁ coevP V) ⊗≫
        g ▷ V ⊗≫ Y ◁ (ε_ V Vᘁ ▷ V) ⊗≫ 𝟙 (Y ⊗ V) := by monoidal
    _ = _ := by
      rw [rightUnitor_inv_naturality_assoc, ← h]
      monoidal

theorem inverseTwist_iterate (n : ℕ) (Y : C) :
    (((CategoryTheory.End.of (inverseTwist k V)) ^ n).asHom).f ▷ Y ≫ uncurried k V Y =
      contractIterate k V n Y := by
  induction n generalizing Y with
  | zero => simp [contractIterate]
  | succ n ih =>
    rw [pow_succ, CategoryTheory.End.mul_asHom, Center.comp_f]
    change (((inverseTwist k V).f ≫ (((CategoryTheory.End.of (inverseTwist k V)) ^ n).asHom).f)) ▷ Y ≫
      uncurried k V Y = _
    have h : (((((CategoryTheory.End.of (inverseTwist k V)) ^ n).asHom).f) ≫
          (inverseTwist k V).f) =
        (inverseTwist k V).f ≫ (((CategoryTheory.End.of (inverseTwist k V)) ^ n).asHom).f := by
      exact congrArg (fun e : CategoryTheory.End (inductionCenterObj k V) => e.asHom.f)
        (Commute.pow_left (Commute.refl _) n).eq.symm
    erw [← h, comp_whiskerRight, Category.assoc, inverseTwist_uncurried, contract_precomp, ih]
    rfl

end Fusion
end SpectralBounds.Arithmetic.IndicatorIdentity
