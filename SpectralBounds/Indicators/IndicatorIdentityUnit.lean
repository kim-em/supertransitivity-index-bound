module
public import SpectralBounds.Indicators.IndicatorIdentityTwist
public import TauCeti.CategoryTheory.Monoidal.Center.Induction.LeftAdjunction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! The component from the tensor-unit summand, written using any basis
of the maps out of the unit. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.IndicatorIdentity
open CategoryTheory CategoryTheory.Limits CategoryTheory.Center MonoidalCategory TauCeti
open scoped Classical
variable {C : Type} [SmallCategory C] [MonoidalCategory C] [RigidCategory C]
variable (k : Type) [Field k] [IsAlgClosed k]
  [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [Fintype (SimpleClasses C)]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
attribute [local instance] Abelian.hasFiniteBiproducts

def unitMate {Y : C} (f : Y ⟶ 𝟙_ C) : 𝟙_ C ⟶ Yᘁ :=
  η_ Y Yᘁ ≫ f ▷ Yᘁ ≫ (λ_ Yᘁ).hom

omit [Abelian C] [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] [Fintype (SimpleClasses C)] in
private theorem unitMate_eq {Y : C} (f : Y ⟶ 𝟙_ C) :
    unitMate f = @rightAdjointMate C _ _ Y (𝟙_ C)
      (RightRigidCategory.rightDual Y) hasRightDualUnit f := by
  have n := @coevaluation_comp_rightAdjointMate C _ _ Y (𝟙_ C)
    (RightRigidCategory.rightDual Y) hasRightDualUnit f
  unfold unitMate
  rw [← Category.assoc, ← n]
  change (@ExactPairing.coevaluation C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit ≫
    𝟙_ C ◁ (@rightAdjointMate C _ _ Y (𝟙_ C) (RightRigidCategory.rightDual Y) hasRightDualUnit f)) ≫
      (λ_ Yᘁ).hom = _
  rw [ExactPairing.unit_coevaluation]
  monoidal

def unitInclusion (V : C) : V ⟶ inductionObj V :=
  (inductionForgetAdjunction k C).unit.app V

theorem unit_endπ (V Y : C) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (𝟙_ C ⟶ Y)) :
    unitInclusion k V ≫ inductionEndπ V Y =
      ∑ i, 𝟙 V ⊗≫ b i ▷ (V ⊗ 𝟙_ C) ⊗≫ Y ◁ V ◁
        (unitMate (b.homDual i)) ⊗≫ 𝟙 (Y ⊗ V ⊗ Yᘁ) := by
  let S := SimpleClasses.classOf (𝟙_ C)
  let e := SimpleClasses.classOfReprIso (𝟙_ C)
  let a := b.map (Linear.homCongr k e.symm (Iso.refl Y))
  have ha (i : ι) : a i = e.hom ≫ b i := by
    simp [a, Linear.homCongr_apply]
  have hd (i : ι) : a.homDual i = b.homDual i ≫ e.inv := by
    symm
    apply (a.eq_homDual_iff _ i).mpr
    intro j
    rw [ha, Category.assoc, ← Category.assoc (b j), b.apply_comp_homDual]
    split <;> simp
  have hu : unitInclusion k V = (inductionUnitSummandIso V).inv ≫
      biproduct.ι (inductionSummand V) S := inductionForgetAdjunction_unit_app k V
  rw [hu, Category.assoc, ι_comp_inductionEndπ k V Y S a, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha, hd, inductionUnitSummandIso_inv, comp_rightAdjointMate, comp_whiskerRight, unitMate_eq]
  let m := @rightAdjointMate C _ _ S.repr (𝟙_ C) (RightRigidCategory.rightDual S.repr)
    hasRightDualUnit e.hom
  let n := @rightAdjointMate C _ _ (𝟙_ C) S.repr hasRightDualUnit
    (RightRigidCategory.rightDual S.repr) e.inv
  let t := @rightAdjointMate C _ _ Y (𝟙_ C) (RightRigidCategory.rightDual Y)
    hasRightDualUnit (b.homDual i)
  change ((ρ_ V).inv ≫ (λ_ (V ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ V ◁ m ≫
    e.inv ▷ (V ⊗ S.reprᘁ)) ≫ (e.hom ▷ (V ⊗ S.reprᘁ) ≫ b i ▷ (V ⊗ S.reprᘁ)) ≫
    Y ◁ V ◁ (n ≫ t) = _
  have hf : m ≫ n = 𝟙 (𝟙_ C) := by
    unfold m n
    rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
    rfl
  have hmn : V ◁ m ≫ V ◁ n = 𝟙 (V ⊗ 𝟙_ C) := by
    rw [← MonoidalCategory.whiskerLeft_comp, hf]
    exact MonoidalCategory.whiskerLeft_id V (𝟙_ C)
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hmn, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  monoidal

theorem unit_uncurried (V Y : C) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (𝟙_ C ⟶ Y)) :
    unitInclusion k V ▷ Y ≫ uncurried k V Y =
      ∑ i, 𝟙 (V ⊗ Y) ⊗≫ V ◁ b.homDual i ⊗≫ b i ▷ V ⊗≫ 𝟙 (Y ⊗ V) := by
  let r := tensorRightHomLinearEquiv k V Y Yᘁ (Y ⊗ V)
  apply r.injective
  rw [map_sum]
  have h (g : V ⊗ Y ⟶ Y ⊗ V) : r g = tensorRightHomEquiv V Y Yᘁ (Y ⊗ V) g :=
    tensorRightHomLinearEquiv_apply k V Y Yᘁ (Y ⊗ V) g
  simp_rw [h]
  rw [tensorRightHomEquiv_whiskerRight_comp, ← cancel_mono (α_ Y V Yᘁ).hom,
    Category.assoc, ← endπ_uncurried k, unit_endπ k V Y b, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  symm
  calc
    _ = 𝟙 V ⊗≫ V ◁ (η_ Y Yᘁ ≫ b.homDual i ▷ Yᘁ) ⊗≫
        b i ▷ (V ⊗ Yᘁ) ⊗≫ 𝟙 (Y ⊗ V ⊗ Yᘁ) := by monoidal
    _ = 𝟙 V ⊗≫ V ◁ unitMate (b.homDual i) ⊗≫
        b i ▷ (V ⊗ Yᘁ) ⊗≫ 𝟙 (Y ⊗ V ⊗ Yᘁ) := by rw [unitMate]; monoidal
    _ = _ := by
      have h := whisker_exchange (b i) (V ◁ unitMate (b.homDual i))
      calc
        _ = 𝟙 V ⊗≫ (𝟙_ C ◁ (V ◁ unitMate (b.homDual i)) ≫ b i ▷ (V ⊗ Yᘁ)) ⊗≫
            𝟙 (Y ⊗ V ⊗ Yᘁ) := by monoidal
        _ = _ := by rw [h]; monoidal

end SpectralBounds.Arithmetic.IndicatorIdentity
