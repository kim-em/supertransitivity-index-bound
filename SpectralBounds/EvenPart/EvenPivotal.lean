module
public import SpectralBounds.EvenPart.EvenRigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Basic
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-! Pivotal rotation and the trace restrict to the even corner. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.EvenCorner
open CategoryTheory MonoidalCategory TauCeti
open ExactPairing Functor.LaxMonoidal ObjectProperty

variable {ι : Type} {T : Triangle.Cups ι} {u : ℝ} (W : ShadedTower T u)

/-- The ambient pivotal isomorphism has both endpoints in the corner. -/
def pivot : 𝟭 (Corner W) ≅ doubleRightDualFunctor (Corner W) :=
  NatIso.ofComponents (fun X => (support W).isoMk (pivotalIsoApp X.obj)) (by
    intro X Y f
    apply ObjectProperty.hom_ext (support W)
    change f.hom ≫ (pivotalIsoApp Y.obj).hom =
      (pivotalIsoApp X.obj).hom ≫ ((fᘁ)ᘁ).hom
    rw [mate_hom, mate_hom, pivotalIsoApp_hom_naturality])

instance : NatTrans.IsMonoidal (pivot W).hom := by
  have : IsIso ((pivot W).hom.app (𝟙_ (Corner W))) := inferInstance
  apply NatTrans.IsMonoidal.of_tensor
  intro X Y
  rw [Functor.LaxMonoidal.id_μ, Category.id_comp, doubleRightDualFunctor_μ]
  apply ObjectProperty.hom_ext (support W)
  change (pivotalIsoApp (X.obj ⊗ Y.obj)).hom =
      ((pivotalIsoApp X.obj).hom ⊗ₘ (pivotalIsoApp Y.obj).hom) ≫
        (rightDualTensorIso (Yᘁ : Corner W) (Xᘁ : Corner W)).inv.hom ≫
        ((rightDualTensorIso X Y).homᘁ).hom
  rw [mate_hom, tensorDual_hom, tensorDual_inv, pivotalIsoApp_tensor_hom,
    doubleRightDualFunctor_μ]
  rfl

instance : RigidCategory (Corner W) := rigidCategoryOfIsoDoubleRightDual (pivot W).app

instance : PivotalCategory (Corner W) := pivotalCategoryOfRightRigid (pivot W)

@[simp] theorem pivotalIsoApp_hom_hom (X : Corner W) :
    (pivotalIsoApp X).hom.hom = (pivotalIsoApp X.obj).hom := by
  rw [pivotalIsoApp_pivotalCategoryOfRightRigid]
  rfl

@[simp] theorem pivotalIsoApp_inv_hom (X : Corner W) :
    (pivotalIsoApp X).inv.hom = (pivotalIsoApp X.obj).inv := by
  rw [pivotalIsoApp_pivotalCategoryOfRightRigid]
  rfl

theorem pivotalCoev_hom (X : Corner W) :
    (@coevaluation (Corner W) _ _ (Xᘁ : Corner W) X (pivotalExactPairing X)).hom =
      W.inc true ≫ @coevaluation T.S.C _ _ X.objᘁ X.obj (pivotalExactPairing X.obj) := by
  rw [pivotalExactPairing_coevaluation, pivotalExactPairing_coevaluation]
  simp only [ObjectProperty.FullSubcategory.comp_hom, whiskerLeft_hom, rightCoev_hom,
    rightDual_obj, pivotalIsoApp_inv_hom]
  exact Category.assoc _ _ _

theorem pivotalEval_hom (X : Corner W) :
    (@evaluation (Corner W) _ _ (Xᘁ : Corner W) X (pivotalExactPairing X)).hom =
      @evaluation T.S.C _ _ X.objᘁ X.obj (pivotalExactPairing X.obj) ≫ W.ret true := by
  rw [pivotalExactPairing_evaluation, pivotalExactPairing_evaluation]
  simp only [ObjectProperty.FullSubcategory.comp_hom, whiskerRight_hom, rightEval_hom,
    rightDual_obj, pivotalIsoApp_hom_hom, Category.assoc]
  rfl

theorem leftTrace_hom {X : Corner W} (f : X ⟶ X) :
    (leftTrace f).hom = W.inc true ≫ leftTrace f.hom ≫ W.ret true := by
  rw [leftTrace_def, leftTrace_def]
  simp only [ObjectProperty.FullSubcategory.comp_hom, pivotalCoev_hom, whiskerLeft_hom, rightEval_hom,
    rightDual_obj, Category.assoc]
  exact Category.assoc _ _ _

theorem rightTrace_hom {X : Corner W} (f : X ⟶ X) :
    (rightTrace f).hom = W.inc true ≫ rightTrace f.hom ≫ W.ret true := by
  rw [rightTrace_def, rightTrace_def]
  simp only [ObjectProperty.FullSubcategory.comp_hom, rightCoev_hom, whiskerRight_hom, pivotalEval_hom,
    rightDual_obj, Category.assoc]
  exact Category.assoc _ _ _

theorem leftDim_hom (X : Corner W) :
    (leftDim X).hom = W.inc true ≫ leftDim X.obj ≫ W.ret true := by
  rw [← leftTrace_id, ← leftTrace_id]
  exact leftTrace_hom W (𝟙 X)

theorem leftTrace_scalar {X : Corner W} (f : X ⟶ X) :
    leftTrace f = T.S.scalar (leftTrace f.hom) • 𝟙 _ := by
  apply ObjectProperty.hom_ext (support W)
  change (leftTrace f).hom = T.S.scalar (leftTrace f.hom) • 𝟙 _
  have h : leftTrace f.hom = T.S.scalar (leftTrace f.hom) • W.shade true := by
    apply W.on_shade
    · intro b g
      let := W.simpleSeed b
      exact endomorphism_simple_eq_smul_id ℂ g
    · rw [← leftTrace_comp_whiskerLeft_scalar, X.property.2, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  rw [leftTrace_hom]
  conv_lhs => rw [h]
  change W.inc true ≫ (T.S.scalar (leftTrace f.hom) • W.shade true) ≫ W.ret true =
    T.S.scalar (leftTrace f.hom) • 𝟙 (W.seed true)
  have e : (W.inc true ≫ W.shade true) ≫ W.ret true = 𝟙 _ := by
    rw [RootPair.shade, ← Category.assoc (W.inc true) (W.ret true) (W.inc true),
      W.retract, Category.id_comp, W.retract]
  simp only [Linear.smul_comp, Linear.comp_smul]
  exact congrArg (fun a : W.seed true ⟶ W.seed true => T.S.scalar (leftTrace f.hom) • a)
    ((Category.assoc _ _ _).symm.trans e)

theorem shade_comp {X : T.S.C} (h : W.shade true ▷ X = 𝟙 _)
    (f : 𝟙_ T.S.C ⟶ X) : W.shade true ≫ f = f := by
  have e := whisker_exchange (W.shade true) f
  rw [h,Category.comp_id] at e
  calc
    W.shade true ≫ f =
        W.shade true ≫ (λ_ (𝟙_ T.S.C)).inv ≫ (𝟙_ T.S.C) ◁ f ≫ (λ_ X).hom := by
      rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = (λ_ (𝟙_ T.S.C)).inv ≫ W.shade true ▷ (𝟙_ T.S.C) ≫
        (𝟙_ T.S.C) ◁ f ≫ (λ_ X).hom := by
      rw [unitors_inv_equal, rightUnitor_inv_naturality_assoc]
    _ = f := by
      rw [← Category.assoc (W.shade true ▷ (𝟙_ T.S.C)), ← e, leftUnitor_naturality,
        Iso.inv_hom_id_assoc]

section
variable {C : Type} [Category C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

theorem pivotalRotate_explicit {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) :
    pivotalRotate f = @coevaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫
      ((ρ_ (Xᘁ : C)).inv ≫ (Xᘁ : C) ◁ f ≫ (α_ (Xᘁ : C) X Y).inv ≫
        ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom) ▷ X := by
  rw [pivotalRotate_def]
  monoidal

end

theorem pivotalRotate_hom {X Y : Corner W} (f : 𝟙_ (Corner W) ⟶ X ⊗ Y) :
    W.ret true ≫ (pivotalRotate f).hom = pivotalRotate (W.ret true ≫ f.hom) := by
  rw [pivotalRotate_explicit, pivotalRotate_explicit]
  simp only [ObjectProperty.FullSubcategory.comp_hom, pivotalCoev_hom, whiskerLeft_hom,
    whiskerRight_hom, rightUnitor_inv, leftUnitor_hom, associator_inv, rightEval_hom, rightDual_obj]
  let A : T.S.C := X.obj
  let B : T.S.C := Y.obj
  let v : T.S.C := Aᘁ
  let e : v ⊗ A ⟶ 𝟙_ T.S.C := ε_ A Aᘁ
  let q : 𝟙_ T.S.C ⟶ v ⊗ A := @coevaluation T.S.C _ _ Aᘁ A (pivotalExactPairing A)
  let i := W.inc true
  let r := W.ret true
  let g : W.seed true ⟶ A ⊗ B := f.hom
  change r ≫ (i ≫ q) ≫ (((ρ_ v).inv ≫ v ◁ r) ≫ v ◁ g ≫ (α_ v A B).inv ≫
      (e ≫ r) ▷ B ≫ i ▷ B ≫ (λ_ B).hom) ▷ A =
    q ≫ ((ρ_ v).inv ≫ v ◁ (r ≫ g) ≫ (α_ v A B).inv ≫ e ▷ B ≫ (λ_ B).hom) ▷ A
  have hq : r ≫ i ≫ q = q := by
    rw [← Category.assoc r]
    exact shade_comp W ((Xᘁ : Corner W) ⊗ X).property.1 q
  have he : (e ≫ r) ▷ B ≫ i ▷ B ≫ (λ_ B).hom = e ▷ B ≫ (λ_ B).hom := by
    rw [← comp_whiskerRight_assoc, Category.assoc]
    change (e ≫ W.shade true) ▷ B ≫ (λ_ B).hom = _
    exact congrArg (fun d : v ⊗ A ⟶ 𝟙_ T.S.C => d ▷ B ≫ (λ_ B).hom)
      (comp_shade W ((Xᘁ : Corner W) ⊗ X).property.1 e)
  simp only [Category.assoc, he, whiskerLeft_comp]
  rw [← Category.assoc i q, ← Category.assoc r (i ≫ q), hq]

end SpectralBounds.Spectral.EvenCorner
