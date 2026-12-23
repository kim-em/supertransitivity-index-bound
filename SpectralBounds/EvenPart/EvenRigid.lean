module
public import SpectralBounds.EvenPart.EvenCornerMonoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

/-! Dual objects and exact pairings in the even corner. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.EvenCorner
open CategoryTheory MonoidalCategory TauCeti
open ExactPairing

section
variable {C : Type} [Category C] [MonoidalCategory C]

/-- The self-pairing of the unit sends every scalar to itself under adjunction. -/
theorem rightMate_unit_scalar (p : 𝟙_ C ⟶ 𝟙_ C) :
    rightMate exactPairingUnit exactPairingUnit p = p := by
  apply rightHom_ext (X := 𝟙_ C)
  rw [rightMate_comp_evaluation, TauCeti.ExactPairing.unit_evaluation,
    ← unitors_equal, leftUnitor_naturality, unitors_equal, rightUnitor_naturality]

/-- Support on the two ends of a paired object is interchanged by duality. -/
theorem rightSupport {X Y : C} [ExactPairing X Y] (p : 𝟙_ C ⟶ 𝟙_ C)
    (h : p ▷ X = 𝟙 _) : Y ◁ p = 𝟙 _ := by
  have hm := congrArg (rightMate (ExactPairing.tensor : ExactPairing (𝟙_ C ⊗ X) (Y ⊗ 𝟙_ C))
    (ExactPairing.tensor : ExactPairing (𝟙_ C ⊗ X) (Y ⊗ 𝟙_ C))) h
  rw [rightMate_whiskerRight, rightMate_id, rightMate_unit_scalar] at hm
  exact hm

theorem leftSupport {X Y : C} [ExactPairing X Y] (p : 𝟙_ C ⟶ 𝟙_ C)
    (h : X ◁ p = 𝟙 _) : p ▷ Y = 𝟙 _ := by
  have hm := congrArg (rightMate (ExactPairing.tensor : ExactPairing (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y))
    (ExactPairing.tensor : ExactPairing (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y))) h
  rw [rightMate_whiskerLeft, rightMate_id, rightMate_unit_scalar] at hm
  exact hm

end


variable {ι : Type} {T : Triangle.Cups ι} {u : ℝ} (W : ShadedTower T u)

abbrev dual (X : Corner W) : Corner W :=
  ⟨X.objᘁ, ⟨leftSupport (W.shade true) X.property.2, rightSupport (W.shade true) X.property.1⟩⟩

@[instance_reducible]
def restrictPairing (X Y : Corner W) [ExactPairing X.obj Y.obj] : ExactPairing X Y where
  coevaluation' := ⟨W.inc true ≫ η_ X.obj Y.obj⟩
  evaluation' := ⟨ε_ X.obj Y.obj ≫ W.ret true⟩
  coevaluation_evaluation' := by
    apply (inclusion W).map_injective
    change Y.obj ◁ (W.inc true ≫ η_ X.obj Y.obj) ≫ (α_ _ _ _).inv ≫
      (ε_ X.obj Y.obj ≫ W.ret true) ▷ Y.obj =
      (Y.obj ◁ W.inc true ≫ (ρ_ Y.obj).hom) ≫ ((λ_ Y.obj).inv ≫ W.ret true ▷ Y.obj)
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, coevaluation_evaluation_assoc]
  evaluation_coevaluation' := by
    apply (inclusion W).map_injective
    change (W.inc true ≫ η_ X.obj Y.obj) ▷ X.obj ≫ (α_ _ _ _).hom ≫
      X.obj ◁ (ε_ X.obj Y.obj ≫ W.ret true) =
      (W.inc true ▷ X.obj ≫ (λ_ X.obj).hom) ≫ ((ρ_ X.obj).inv ≫ X.obj ◁ W.ret true)
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, evaluation_coevaluation_assoc]

instance : RightRigidCategory (Corner W) where
  rightDual X := {
    rightDual := dual W X
    exact := @restrictPairing _ _ _ W X (dual W X) (inferInstanceAs (ExactPairing X.obj X.objᘁ))
  }

@[simp] theorem rightDual_obj (X : Corner W) : (Xᘁ : Corner W).obj = X.objᘁ := rfl

@[simp] theorem rightCoev_hom (X : Corner W) :
    (η_ X (Xᘁ : Corner W)).hom = W.inc true ≫ η_ X.obj X.objᘁ := rfl

@[simp] theorem rightEval_hom (X : Corner W) :
    (ε_ X (Xᘁ : Corner W)).hom = ε_ X.obj X.objᘁ ≫ W.ret true := rfl

/-- Maps from objects of the corner to the ambient unit land in its even summand. -/
theorem comp_shade {X : T.S.C} (h : W.shade true ▷ X = 𝟙 _)
    (f : X ⟶ 𝟙_ T.S.C) : f ≫ W.shade true = f := by
  have e := whisker_exchange (W.shade true) f
  rw [h,Category.id_comp] at e
  calc
    f ≫ W.shade true =
        (λ_ X).inv ≫ (𝟙_ T.S.C) ◁ f ≫ (λ_ (𝟙_ T.S.C)).hom ≫ W.shade true := by
      rw [leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
    _ = (λ_ X).inv ≫ (𝟙_ T.S.C) ◁ f ≫ W.shade true ▷ (𝟙_ T.S.C) ≫
        (λ_ (𝟙_ T.S.C)).hom := by rw [unitors_equal, rightUnitor_naturality]
    _ = f := by
      rw [← Category.assoc ((𝟙_ T.S.C) ◁ f), e, leftUnitor_naturality,
        Iso.inv_hom_id_assoc]

theorem cancel_ret {X : T.S.C} (h : W.shade true ▷ X = 𝟙 _)
    {f g : X ⟶ 𝟙_ T.S.C} (e : f ≫ W.ret true = g ≫ W.ret true) : f = g := by
  calc
    f = (f ≫ W.ret true) ≫ W.inc true := by rw [Category.assoc, ← RootPair.shade, comp_shade W h]
    _ = (g ≫ W.ret true) ≫ W.inc true := congrArg (fun a => a ≫ W.inc true) e
    _ = g := by rw [Category.assoc, ← RootPair.shade, comp_shade W h]

theorem mate_hom {X Y : Corner W} (f : X ⟶ Y) : (fᘁ).hom = f.homᘁ := by
  refine rightHom_ext (X := X.obj) (Y := X.objᘁ) ?_
  rw [rightAdjointMate_comp_evaluation]
  have h := congrArg (fun g : (Yᘁ : Corner W) ⊗ X ⟶ 𝟙_ (Corner W) => g.hom)
    (rightAdjointMate_comp_evaluation f)
  change (fᘁ).hom ▷ X.obj ≫ (ε_ X.obj X.objᘁ ≫ W.ret true) =
    (Y.objᘁ : T.S.C) ◁ f.hom ≫ (ε_ Y.obj Y.objᘁ ≫ W.ret true) at h
  apply cancel_ret W ((Yᘁ : Corner W) ⊗ X).property.1
  exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)


theorem tensorEval_hom (X Y : Corner W) :
    (@ExactPairing.evaluation (Corner W) _ _ (X ⊗ Y) ((Yᘁ : Corner W) ⊗ (Xᘁ : Corner W))
      ExactPairing.tensor).hom =
    @ExactPairing.evaluation T.S.C _ _ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ) ExactPairing.tensor ≫
      W.ret true := by
  rw [@tensor_evaluation_eq_comp (Corner W), @tensor_evaluation_eq_comp T.S.C]
  change (α_ _ _ _).hom ≫ (Y.objᘁ : T.S.C) ◁ (α_ _ _ _).inv ≫
    (Y.objᘁ : T.S.C) ◁ (ε_ X.obj X.objᘁ ≫ W.ret true) ▷ Y.obj ≫
    (Y.objᘁ : T.S.C) ◁ (W.inc true ▷ Y.obj ≫ (λ_ Y.obj).hom) ≫ ε_ Y.obj Y.objᘁ ≫ W.ret true = _
  have e : (Y.objᘁ : T.S.C) ◁ (ε_ X.obj X.objᘁ ≫ W.ret true) ▷ Y.obj ≫
      (Y.objᘁ : T.S.C) ◁ (W.inc true ▷ Y.obj ≫ (λ_ Y.obj).hom) =
      (Y.objᘁ : T.S.C) ◁ (ε_ X.obj X.objᘁ ▷ Y.obj) ≫ (Y.objᘁ : T.S.C) ◁ (λ_ Y.obj).hom := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight_assoc,
      Category.assoc]
    have hp := comp_shade W ((Xᘁ : Corner W) ⊗ X).property.1 (ε_ X.obj X.objᘁ)
    erw [hp]
  rw [← Category.assoc ((Y.objᘁ : T.S.C) ◁ (ε_ X.obj X.objᘁ ≫ W.ret true) ▷ Y.obj), e]
  simp only [Category.assoc]

theorem tensorDual_hom (X Y : Corner W) :
    (rightDualTensorIso X Y).hom.hom = (rightDualTensorIso X.obj Y.obj).hom := by
  apply @rightHom_ext T.S.C _ _ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ) _ ExactPairing.tensor
  erw [TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation X.obj Y.obj]
  have h := congrArg (fun g : ((X ⊗ Y)ᘁ : Corner W) ⊗ (X ⊗ Y) ⟶ 𝟙_ (Corner W) => g.hom)
    (TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation X Y)
  change (rightDualTensorIso X Y).hom.hom ▷ (X.obj ⊗ Y.obj) ≫
    (@ExactPairing.evaluation (Corner W) _ _ (X ⊗ Y) ((Yᘁ : Corner W) ⊗ (Xᘁ : Corner W))
      ExactPairing.tensor).hom =
    ε_ (X.obj ⊗ Y.obj) (X.obj ⊗ Y.obj)ᘁ ≫ W.ret true at h
  rw [tensorEval_hom] at h
  apply cancel_ret W (((X ⊗ Y)ᘁ : Corner W) ⊗ (X ⊗ Y)).property.1
  exact (Category.assoc _ _ _).trans h


theorem tensorDual_inv (X Y : Corner W) :
    (rightDualTensorIso X Y).inv.hom = (rightDualTensorIso X.obj Y.obj).inv := by
  let e := (inclusion W).mapIso (rightDualTensorIso X Y)
  exact congrArg Iso.inv (Iso.ext (tensorDual_hom W X Y) :
    e = rightDualTensorIso X.obj Y.obj)

end SpectralBounds.Spectral.EvenCorner
