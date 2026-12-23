module
public import SpectralBounds.Diagrams.DiagramTurn
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor

/-! A monoidal interpretation transports the two diagrams obtained by moving
the first pair to the end. Only pivotal compatibility on that pair is needed. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Arithmetic.Rotation
open CategoryTheory MonoidalCategory TauCeti ExactPairing
open CategoryTheory.Functor.Monoidal CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace MonoidalInterpretation
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [RigidCategory C] [RigidCategory D] [PivotalCategory C] [PivotalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- Interpret a morphism from the unit using the monoidal comparisons. -/
def diskMap {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) :
    𝟙_ D ⟶ F.obj X ⊗ F.obj Y :=
  ε F ≫ F.map f ≫ δ F X Y

omit [PivotalCategory C] [PivotalCategory D] in
theorem diskMap_coevaluation_comp {X Y : C} (g : Xᘁ ⟶ Y) :
    diskMap F (η_ X Xᘁ ≫ X ◁ g) =
      η_ (F.obj X) (F.obj X)ᘁ ≫ F.obj X ◁ ((F.mapRightDualIso X).inv ≫ F.map g) := by
  rw [diskMap,Functor.map_comp,map_whiskerLeft]
  simp only [Category.assoc,μ_δ,Category.comp_id]
  rw [← Functor.coevaluation_whiskerLeft_mapRightDualIso_inv_assoc,whiskerLeft_comp]

theorem inv_comparison (X : C)
    (h : F.map (pivotalIsoApp X).hom ≫ (F.mapRightDualIso Xᘁ).hom =
      (pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ) :
    (F.mapRightDualIso Xᘁ).inv ≫ F.map (pivotalIsoApp X).inv =
      ((F.mapRightDualIso X).inv)ᘁ ≫ (pivotalIsoApp (F.obj X)).inv := by
  have e : F.mapIso (pivotalIsoApp X) ≪≫ F.mapRightDualIso Xᘁ =
      pivotalIsoApp (F.obj X) ≪≫ (F.mapRightDualIso X).rightAdjointMate :=
    Iso.ext (by simpa only [Iso.trans_hom,Functor.mapIso_hom,Iso.rightAdjointMate_hom] using h)
  simpa only [Iso.trans_inv,Functor.mapIso_inv,Iso.rightAdjointMate_inv] using congrArg Iso.inv e

theorem diskMap_pivotalCoevaluation (X : C)
    (h : F.map (pivotalIsoApp X).hom ≫ (F.mapRightDualIso Xᘁ).hom =
      (pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ) :
    diskMap F (@coevaluation C _ _ Xᘁ X (pivotalExactPairing X)) =
      @coevaluation D _ _ (F.obj X)ᘁ (F.obj X) (pivotalExactPairing (F.obj X)) ≫
        (F.mapRightDualIso X).inv ▷ F.obj X := by
  rw [pivotalExactPairing_coevaluation,diskMap_coevaluation_comp,inv_comparison F X h,
    whiskerLeft_comp,coevaluation_comp_rightAdjointMate_assoc,← whisker_exchange,
    pivotalExactPairing_coevaluation,Category.assoc]

omit [RigidCategory C] [RigidCategory D] [PivotalCategory C] [PivotalCategory D] in
theorem diskMap_comp_whiskerRight {X Y Z : C} (f : 𝟙_ C ⟶ X ⊗ Z) (g : X ⟶ Y) :
    diskMap F (f ≫ g ▷ Z) = diskMap F f ≫ F.map g ▷ F.obj Z := by
  rw [diskMap,Functor.map_comp,map_whiskerRight]
  simp only [diskMap,Category.assoc,μ_δ,Category.comp_id]

/-- The canonical monoidal transport of pivotal rotation at one object. -/
theorem rotate {X Y : C}
    (h : F.map (pivotalIsoApp X).hom ≫ (F.mapRightDualIso Xᘁ).hom =
      (pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ)
    (f : 𝟙_ C ⟶ X ⊗ Y) :
    pivotalRotate (diskMap F f) = diskMap F (pivotalRotate f) := by
  let E := tensorLeftHomEquiv (𝟙_ C) X Xᘁ Y
  let g : Xᘁ ⟶ Y := (ρ_ _).inv ≫ E.symm f
  have hf : f = η_ X Xᘁ ≫ X ◁ g := by
    apply E.symm.injective
    change E.symm f = (tensorLeftHomEquiv _ _ _ _).symm (η_ X Xᘁ ≫ X ◁ g)
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft]
    simp [g]
  rw [hf,diskMap_coevaluation_comp,pivotalRotate_comp_whiskerLeft,pivotalRotate_coevaluation,
    pivotalRotate_comp_whiskerLeft,pivotalRotate_coevaluation,diskMap_comp_whiskerRight,
    diskMap_pivotalCoevaluation F X h,comp_whiskerRight,Category.assoc]

omit [RigidCategory C] [RigidCategory D] [PivotalCategory C] [PivotalCategory D] in
theorem append (X : C) (n : ℕ) :
    δ F (tensorPow X n) X ≫ (F.mapTensorPowIso X n).hom ▷ F.obj X ≫
        (tensorPowSuccIso (F.obj X) n).hom =
      F.map (tensorPowSuccIso X n).hom ≫ (F.mapTensorPowIso X (n+1)).hom := by
  induction n with
  | zero =>
    simp only [tensorPowSuccIso_zero_hom,Functor.mapTensorPowIso_zero,
      Iso.symm_hom,CategoryTheory.Functor.Monoidal.εIso_inv,Functor.map_comp,Category.assoc,
      map_leftUnitor,map_rightUnitor_inv,Functor.mapTensorPowIso_succ_hom,μ_δ_assoc,
      whiskerLeft_ε_η,Category.comp_id]
  | succ n ih =>
    simp only [tensorPowSuccIso_succ_hom,Functor.mapTensorPowIso_succ_hom,
      Functor.map_comp,map_associator,map_whiskerLeft,comp_whiskerRight,Category.assoc,
      μ_δ_assoc]
    have ih' := congrArg (fun g => F.obj X ◁ (μ F (tensorPow X n) X ≫ g)) ih
    simp only [μ_δ_assoc,Functor.mapTensorPowIso_succ_hom] at ih'
    rw [associator_naturality_middle_assoc,← whiskerLeft_comp,ih']
    simp only [whiskerLeft_comp]

/-- Transport the rotation of tensor powers through a monoidal functor. -/
theorem rotatePow (X : C)
    (h : F.map (pivotalIsoApp X).hom ≫ (F.mapRightDualIso Xᘁ).hom =
      (pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ)
    (n : ℕ) (f : 𝟙_ C ⟶ tensorPow X (n+1)) :
    frobeniusSchurRotate (F.obj X) n
        (ε F ≫ F.map f ≫ (F.mapTensorPowIso X (n+1)).hom) =
      ε F ≫ F.map (frobeniusSchurRotate X n f) ≫ (F.mapTensorPowIso X (n+1)).hom := by
  rw [frobeniusSchurRotate_def,frobeniusSchurRotate_def]
  have e : ε F ≫ F.map f ≫ (F.mapTensorPowIso X (n+1)).hom =
      diskMap F (X := X) (Y := tensorPow X n) f ≫ F.obj X ◁ (F.mapTensorPowIso X n).hom := by
    simp only [Functor.mapTensorPowIso_succ_hom,diskMap,Category.assoc]
  rw [e,pivotalRotate_comp_whiskerLeft,rotate F h,diskMap,Category.assoc,Category.assoc,
    Category.assoc,append F,Functor.map_comp,Category.assoc]

end MonoidalInterpretation
end SpectralBounds.Arithmetic.Rotation
