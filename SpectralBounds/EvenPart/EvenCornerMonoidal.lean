module
public import SpectralBounds.EvenPart.EvenCorner
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-! The corner uses the inherited tensor product. The unitors restrict
along the inclusion of the even summand of the ambient unit. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.EvenCorner
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti
open ObjectProperty

variable {ι : Type} {T : Triangle.Cups ι} {u : ℝ} (W : ShadedTower T u)

def leftIso (X : T.S.C) (h : W.shade true ▷ X = 𝟙 _) : W.seed true ⊗ X ≅ X where
  hom := W.inc true ▷ X ≫ (λ_ X).hom
  inv := (λ_ X).inv ≫ W.ret true ▷ X
  hom_inv_id := by simp [← comp_whiskerRight, W.retract]
  inv_hom_id := by
    rw [Category.assoc, ← comp_whiskerRight_assoc, ← RootPair.shade, h,
      Category.id_comp, Iso.inv_hom_id]

abbrev rightIso (X : T.S.C) (h : X ◁ W.shade true = 𝟙 _) : X ⊗ W.seed true ≅ X :=
  rightShadeIso W true X h

@[reassoc]
theorem rightIso_naturality {X Y : Corner W} (f : X ⟶ Y) :
    f.hom ▷ W.seed true ≫ (rightIso W Y.obj Y.property.2).hom =
      (rightIso W X.obj X.property.2).hom ≫ f.hom := by
  change f.hom ▷ W.seed true ≫ Y.obj ◁ W.inc true ≫ (ρ_ Y.obj).hom =
    (X.obj ◁ W.inc true ≫ (ρ_ X.obj).hom) ≫ f.hom
  rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

instance monoidalStruct : MonoidalCategoryStruct (Corner W) where
  tensorObj := tensor W
  whiskerLeft X _ _ f := homMk (X.obj ◁ f.hom)
  whiskerRight f X := homMk (f.hom ▷ X.obj)
  tensorHom f g := homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := unit W
  associator X Y Z := (support W).isoMk (α_ X.obj Y.obj Z.obj)
  leftUnitor X := (support W).isoMk (leftIso W X.obj X.property.1)
  rightUnitor X := (support W).isoMk (rightIso W X.obj X.property.2)

instance monoidal : MonoidalCategory (Corner W) where
  toMonoidalCategoryStruct := monoidalStruct W
  tensorHom_def f g := by
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalCategory.tensorHom_def f.hom g.hom
  id_tensorHom_id X Y := by
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalCategory.id_tensorHom_id X.obj Y.obj
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalCategory.tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom
  whiskerLeft_id X Y := by
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalCategory.whiskerLeft_id X.obj Y.obj
  id_whiskerRight X Y := by
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalCategory.id_whiskerRight X.obj Y.obj
  associator_naturality f₁ f₂ f₃ := by
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalCategory.associator_naturality f₁.hom f₂.hom f₃.hom
  leftUnitor_naturality f := by
    apply ObjectProperty.hom_ext (support W)
    change W.seed true ◁ f.hom ≫ W.inc true ▷ _ ≫ (λ_ _).hom =
      (W.inc true ▷ _ ≫ (λ_ _).hom) ≫ f.hom
    rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
  rightUnitor_naturality f := by
    apply ObjectProperty.hom_ext (support W)
    change f.hom ▷ W.seed true ≫ _ ◁ W.inc true ≫ (ρ_ _).hom =
      (_ ◁ W.inc true ≫ (ρ_ _).hom) ≫ f.hom
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  pentagon V X Y Z := by
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalCategory.pentagon V.obj X.obj Y.obj Z.obj
  triangle X Y := by
    apply ObjectProperty.hom_ext (support W)
    change (α_ X.obj (W.seed true) Y.obj).hom ≫
      X.obj ◁ (W.inc true ▷ Y.obj ≫ (λ_ Y.obj).hom) =
      (X.obj ◁ W.inc true ≫ (ρ_ X.obj).hom) ▷ Y.obj
    rw [whiskerLeft_comp, ← associator_naturality_middle_assoc, triangle, comp_whiskerRight]

instance monoidalPreadditive : MonoidalPreadditive (Corner W) where
  whiskerLeft_zero := by
    intro X Y Z
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalPreadditive.whiskerLeft_zero (X := X.obj) (Y := Y.obj) (Z := Z.obj)
  zero_whiskerRight := by
    intro X Y Z
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalPreadditive.zero_whiskerRight (X := X.obj) (Y := Y.obj) (Z := Z.obj)
  whiskerLeft_add f g := by
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalPreadditive.whiskerLeft_add f.hom g.hom
  add_whiskerRight f g := by
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalPreadditive.add_whiskerRight f.hom g.hom

instance monoidalLinear : MonoidalLinear ℂ (Corner W) where
  whiskerLeft_smul := by
    intro X Y Z r f
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalLinear.whiskerLeft_smul X.obj r f.hom
  smul_whiskerRight := by
    intro r Y Z f X
    apply ObjectProperty.hom_ext (support W)
    exact MonoidalLinear.smul_whiskerRight r f.hom X.obj

@[simp] theorem tensor_obj (X Y : Corner W) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

@[simp] theorem unit_obj : (𝟙_ (Corner W)).obj = W.seed true := rfl

@[simp] theorem whiskerLeft_hom (X : Corner W) {Y Z : Corner W} (f : Y ⟶ Z) :
    (X ◁ f).hom = X.obj ◁ f.hom := rfl

@[simp] theorem whiskerRight_hom {X Y : Corner W} (f : X ⟶ Y) (Z : Corner W) :
    (f ▷ Z).hom = f.hom ▷ Z.obj := rfl

@[simp] theorem tensor_hom {X Y Z R : Corner W} (f : X ⟶ Y) (g : Z ⟶ R) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

@[simp] theorem associator_hom (X Y Z : Corner W) :
    (α_ X Y Z).hom.hom = (α_ X.obj Y.obj Z.obj).hom := rfl

@[simp] theorem associator_inv (X Y Z : Corner W) :
    (α_ X Y Z).inv.hom = (α_ X.obj Y.obj Z.obj).inv := rfl

@[simp] theorem leftUnitor_hom (X : Corner W) :
    (λ_ X).hom.hom = W.inc true ▷ X.obj ≫ (λ_ X.obj).hom := rfl

@[simp] theorem leftUnitor_inv (X : Corner W) :
    (λ_ X).inv.hom = (λ_ X.obj).inv ≫ W.ret true ▷ X.obj := rfl

@[simp] theorem rightUnitor_hom (X : Corner W) :
    (ρ_ X).hom.hom = X.obj ◁ W.inc true ≫ (ρ_ X.obj).hom := rfl

@[simp] theorem rightUnitor_inv (X : Corner W) :
    (ρ_ X).inv.hom = (ρ_ X.obj).inv ≫ X.obj ◁ W.ret true := rfl

/-- Tensoring by the strand pair is two successive ambient strand steps. -/
def stepIso (X : Corner W) :
    X.obj ⊗ (power W 1).obj ≅ (X.obj ⊗ T.U) ⊗ T.U :=
  (α_ X.obj (W.seed true ⊗ T.U) T.U).symm ≪≫
    (tensorRight T.U).mapIso ((α_ X.obj (W.seed true) T.U).symm ≪≫
      (tensorRight T.U).mapIso (rightIso W X.obj X.property.2))

@[reassoc]
theorem stepIso_naturality {X Y : Corner W} (f : X ⟶ Y) :
    f.hom ▷ (power W 1).obj ≫ (stepIso W Y).hom =
      (stepIso W X).hom ≫ f.hom ▷ T.U ▷ T.U := by
  have a := congrArg (fun g => g ▷ T.U)
    (associator_inv_naturality_left f.hom (W.seed true) T.U)
  have e := congrArg (fun g => g ▷ T.U ▷ T.U) (rightIso_naturality W f)
  simp only [comp_whiskerRight] at a e
  change f.hom ▷ ((W.seed true ⊗ T.U) ⊗ T.U) ≫
      ((α_ Y.obj (W.seed true ⊗ T.U) T.U).inv ≫
        ((α_ Y.obj (W.seed true) T.U).inv ≫ (rightIso W Y.obj Y.property.2).hom ▷ T.U) ▷ T.U) =
    ((α_ X.obj (W.seed true ⊗ T.U) T.U).inv ≫
      ((α_ X.obj (W.seed true) T.U).inv ≫ (rightIso W X.obj X.property.2).hom ▷ T.U) ▷ T.U) ≫
      f.hom ▷ T.U ▷ T.U
  simp only [comp_whiskerRight, Category.assoc, associator_inv_naturality_left_assoc, reassoc_of% a, e]

def powerIso (m : ℕ) : (tensorPow (power W 1) m).obj ≅ (power W m).obj := by
  induction m with
  | zero => exact Iso.refl _
  | succ m ih =>
    let X := tensorPow (power W 1) m
    let f := (inclusion W).mapIso (tensorPowSuccIso (power W 1) m).symm
    let g := (tensorRight T.U).mapIso ((tensorRight T.U).mapIso ih)
    have h : (FirstSplit.power T (W.seed true) (m+m) ⊗ T.U) ⊗ T.U =
        FirstSplit.power T (W.seed true) (m+1+(m+1)) := by
      rw [show m+1+(m+1) = (m+m)+1+1 by omega]
      rfl
    exact f ≪≫ stepIso W X ≪≫ g ≪≫ eqToIso h

end SpectralBounds.Spectral.EvenCorner
