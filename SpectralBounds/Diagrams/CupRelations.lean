module
public import SpectralBounds.Diagrams.WordAction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
/-! The two curls are inverse even for a nonsymmetric choice of self-duality.
This proves both adjacent Temperley–Lieb relations without a sign convention. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Rotation
open CategoryTheory MonoidalCategory ExactPairing TauCeti TauCeti.TemperleyLieb Spectral
variable {ι : Type} (T : Triangle.Cups ι)

theorem bubble {δ : ℂ} (loop : rightDim T.U = δ • 𝟙 _) (X : T.S.C) :
    insert T X ≫ remove T X = δ • 𝟙 X := by
  rw [← rightTrace_id,rightTrace_def,id_whiskerRight,Category.id_comp] at loop
  simp only [insert, remove,Category.assoc,← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id,whiskerLeft_id,Category.id_comp,Iso.inv_hom_id_assoc,loop,
    MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,Iso.inv_hom_id]

theorem square_last {δ : ℂ} (loop : rightDim T.U = δ • 𝟙 _) (X : T.S.C) :
    (remove T X ≫ insert T X) ≫ (remove T X ≫ insert T X) =
      δ • (remove T X ≫ insert T X) := by
  rw [Category.assoc,← Category.assoc (insert T X),bubble T loop,Linear.smul_comp,
    Category.id_comp,Linear.comp_smul]

theorem insert_natural {X Y : T.S.C} (f : X ⟶ Y) :
    insert T X ≫ (f ▷ T.U) ▷ T.U = f ≫ insert T Y := by
  unfold insert
  simp only [Category.assoc,whisker_exchange,whisker_exchange_assoc,← associator_inv_naturality_left_assoc,
    rightUnitor_inv_naturality_assoc]

theorem remove_natural {X Y : T.S.C} (f : X ⟶ Y) :
    (f ▷ T.U) ▷ T.U ≫ remove T Y = remove T X ≫ f := by
  unfold remove
  simp only [Category.assoc,← whisker_exchange_assoc,associator_naturality_left_assoc,
    rightUnitor_naturality]

theorem distant_last {X : T.S.C} (f : X ⟶ X) :
    (remove T X ≫ insert T X) ≫ (f ▷ T.U) ▷ T.U =
      ((f ▷ T.U) ▷ T.U) ≫ (remove T X ≫ insert T X) := by
  rw [Category.assoc,insert_natural,← Category.assoc,← remove_natural,Category.assoc]

def transposed : T.U ≅ T.Uᘁ where
  hom := (pivotalIsoApp T.U).hom ≫ T.selfDual.invᘁ
  inv := T.selfDual.homᘁ ≫ (pivotalIsoApp T.U).inv
  hom_inv_id := by
    rw [Category.assoc,← Category.assoc (T.selfDual.invᘁ),← comp_rightAdjointMate,
      Iso.hom_inv_id,rightAdjointMate_id,Category.id_comp,Iso.hom_inv_id]
  inv_hom_id := by
    rw [Category.assoc,Iso.inv_hom_id_assoc,← comp_rightAdjointMate,
      Iso.inv_hom_id,rightAdjointMate_id]

abbrev ev := @evaluation T.S.C _ _ T.Uᘁ T.U (pivotalExactPairing T.U)
abbrev coev := @coevaluation T.S.C _ _ T.Uᘁ T.U (pivotalExactPairing T.U)

theorem turn_cap : T.U ◁ T.selfDual.inv ≫ ev T =
    (transposed T).hom ▷ T.U ≫ ε_ T.U T.Uᘁ := by
  unfold ev transposed
  dsimp only
  rw [pivotalExactPairing_evaluation,comp_whiskerRight,Category.assoc,
    rightAdjointMate_comp_evaluation,whisker_exchange_assoc]

theorem turn_cup : η_ T.U T.Uᘁ ≫ T.U ◁ T.selfDual.hom =
    coev T ≫ (transposed T).inv ▷ T.U := by
  unfold coev transposed
  dsimp only
  rw [comp_whiskerRight,← Category.assoc,
    pivotalExactPairing_coevaluation_comp_rightAdjointMate_whiskerRight,
    pivotalExactPairing_coevaluation,pivotalIsoApp_rightDual_inv,Category.assoc,
    whisker_exchange,← Category.assoc,
    coevaluation_comp_rightAdjointMate]
  simp only [Category.assoc,← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,Category.id_comp]

theorem insert_alt (X : T.S.C) :
    insert T X = (ρ_ X).inv ≫ X ◁ coev T ≫ X ◁ ((transposed T).inv ▷ T.U) ≫
      (α_ X T.U T.U).inv := by
  rw [insert,← associator_inv_naturality_right,← MonoidalCategory.whiskerLeft_comp_assoc,
    turn_cup,MonoidalCategory.whiskerLeft_comp_assoc]

theorem remove_alt (X : T.S.C) :
    remove T X = (α_ X T.U T.U).hom ≫ X ◁ ((transposed T).hom ▷ T.U) ≫
      X ◁ ε_ T.U T.Uᘁ ≫ (ρ_ X).hom := by
  rw [remove,associator_naturality_right_assoc,← MonoidalCategory.whiskerLeft_comp_assoc,
    turn_cap,MonoidalCategory.whiskerLeft_comp_assoc]

variable {C : Type} [SmallCategory C] [MonoidalCategory C] {A B D Y Z : C}

def addPair (X : C) (f : 𝟙_ C ⟶ A ⊗ B) : X ⟶ (X ⊗ A) ⊗ B :=
  (ρ_ X).inv ≫ X ◁ f ≫ (α_ X A B).inv

def dropPair (X : C) (f : A ⊗ B ⟶ 𝟙_ C) : (X ⊗ A) ⊗ B ⟶ X :=
  (α_ X A B).hom ≫ X ◁ f ≫ (ρ_ X).hom

theorem add_natural (f : Y ⟶ Z) (g : 𝟙_ C ⟶ A ⊗ B) :
    addPair Y g ≫ (f ▷ A) ▷ B = f ≫ addPair Z g := by
  unfold addPair
  simp only [Category.assoc,← associator_inv_naturality_left,whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

theorem drop_natural (f : Y ⟶ Z) (g : A ⊗ B ⟶ 𝟙_ C) :
    (f ▷ A) ▷ B ≫ dropPair Z g = dropPair Y g ≫ f := by
  unfold dropPair
  simp only [Category.assoc,associator_naturality_left_assoc,← whisker_exchange_assoc,
    rightUnitor_naturality]

theorem snake₁ (X A B : C) [ExactPairing A B] :
    addPair X (η_ A B) ▷ A ≫ dropPair (X ⊗ A) (ε_ A B) = 𝟙 _ := by
  unfold addPair dropPair
  calc
    _ = X ◁ ((λ_ A).inv ≫ (η_ A B) ▷ A ≫ (α_ A B A).hom ≫ A ◁ ε_ A B ≫ (ρ_ A).hom) := by monoidal
    _ = _ := by rw [evaluation_coevaluation_assoc]; simp

theorem snake₂ (X A B : C) [ExactPairing A B] :
    addPair (X ⊗ B) (η_ A B) ≫ dropPair X (ε_ A B) ▷ B = 𝟙 _ := by
  unfold addPair dropPair
  calc
    _ = X ◁ ((ρ_ B).inv ≫ B ◁ η_ A B ≫ (α_ B A B).inv ≫ (ε_ A B) ▷ B ≫ (λ_ B).hom) := by monoidal
    _ = _ := by rw [coevaluation_evaluation_assoc]; simp

theorem cup_form (X : T.S.C) : insert T X =
    addPair X (coev T) ≫ (X ◁ (transposed T).inv) ▷ T.U := by
  rw [insert_alt,addPair]
  monoidal

theorem cap_form (X : T.S.C) : remove T X =
    (X ◁ (transposed T).hom) ▷ T.U ≫ dropPair X (ε_ T.U T.Uᘁ) := by
  rw [remove_alt,dropPair]
  monoidal

theorem curl₁ (X : T.S.C) :
    insert T X ▷ T.U ≫ remove T (X ⊗ T.U) =
      X ◁ (T.selfDual.inv ≫ (transposed T).inv) := by
  rw [cup_form,comp_whiskerRight,Category.assoc]
  change _ ≫ _ ≫ ((X ⊗ T.U) ⊗ T.U) ◁ T.selfDual.inv ≫ dropPair (X ⊗ T.U) (ev T) = _
  rw [← whisker_exchange_assoc,drop_natural,← Category.assoc,← whisker_exchange,
    Category.assoc,← Category.assoc (addPair _ _ ▷ _),
    @snake₁ T.S.C _ _ X T.Uᘁ T.U (pivotalExactPairing T.U),Category.id_comp,
    MonoidalCategory.whiskerLeft_comp]

theorem curl₂ (X : T.S.C) :
    insert T (X ⊗ T.U) ≫ remove T X ▷ T.U =
      X ◁ ((transposed T).hom ≫ T.selfDual.hom) := by
  rw [cap_form,comp_whiskerRight]
  rw [insert,← Category.assoc (_ ◁ η_ _ _),← Category.assoc (ρ_ _).inv]
  change (addPair (X ⊗ T.U) (η_ T.U T.Uᘁ) ≫ _ ◁ T.selfDual.hom) ≫ _ = _
  rw [Category.assoc,whisker_exchange_assoc,whisker_exchange,← Category.assoc,
    add_natural,Category.assoc,← Category.assoc (addPair _ _),snake₂,Category.id_comp,
    MonoidalCategory.whiskerLeft_comp]

def lastPair (X : T.S.C) := remove T X ≫ insert T X

theorem adjacent₁ (X : T.S.C) :
    lastPair T X ▷ T.U ≫ lastPair T (X ⊗ T.U) ≫ lastPair T X ▷ T.U =
      lastPair T X ▷ T.U := by
  unfold lastPair
  rw [comp_whiskerRight,Category.assoc,Category.assoc,← Category.assoc (insert T X ▷ _),
    curl₁,← Category.assoc (insert T (X ⊗ T.U)),curl₂,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp

theorem adjacent₂ (X : T.S.C) :
    lastPair T (X ⊗ T.U) ≫ lastPair T X ▷ T.U ≫ lastPair T (X ⊗ T.U) =
      lastPair T (X ⊗ T.U) := by
  unfold lastPair
  rw [comp_whiskerRight,Category.assoc,Category.assoc,← Category.assoc (insert T (X ⊗ T.U)),
    curl₂,← Category.assoc (insert T X ▷ _),curl₁,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp
end SpectralBounds.Arithmetic.Rotation
