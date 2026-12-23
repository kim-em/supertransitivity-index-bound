module
public import SpectralBounds.Indicators.IndicatorIdentityTwist
public import SpectralBounds.Indicators.IndicatorIdentityRotate
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! Group consecutive closures into a single pair of tensor powers. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.IndicatorIdentity
open CategoryTheory CategoryTheory.Limits CategoryTheory.Center MonoidalCategory TauCeti
open scoped Classical
variable {C : Type} [SmallCategory C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
variable (V : C)

/-- Tensor powers formed by appending each factor on the right. -/
def rightAppendPow : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => rightAppendPow n ⊗ V

def appendPowIso : ∀ n, rightAppendPow V n ≅ tensorPow V n
  | 0 => Iso.refl _
  | n+1 => whiskerRightIso (appendPowIso n) V ≪≫ tensorPowSuccIso V n

def reorder : ∀ n, V ⊗ rightAppendPow V n ≅ rightAppendPow V n ⊗ V
  | 0 => ρ_ V ≪≫ (λ_ V).symm
  | n+1 => (α_ V (rightAppendPow V n) V).symm ≪≫ whiskerRightIso (reorder n) V

omit [RigidCategory C] [PivotalCategory C] in
theorem reorder_compat (n : ℕ) :
    (reorder V n).hom ≫ (appendPowIso V n).hom ▷ V =
      V ◁ (appendPowIso V n).hom ≫ (tensorPowSuccIso V n).inv := by
  induction n with
  | zero => simp [rightAppendPow, reorder, appendPowIso]
  | succ n ih =>
    have hc : (tensorPowSuccIso V (n+1)).inv =
        V ◁ (tensorPowSuccIso V n).inv ≫ (α_ V (tensorPow V n) V).inv := by
      let i : (V ⊗ tensorPow V n) ⊗ V ≅ V ⊗ tensorPow V (n+1) :=
        (α_ V (tensorPow V n) V).trans (whiskerLeftIso V (tensorPowSuccIso V n))
      have e : tensorPowSuccIso V (n+1) = i := by
        apply Iso.ext
        exact tensorPowSuccIso_succ_hom V n
      exact congrArg Iso.inv e
    rw [hc]
    simp only [reorder, appendPowIso, rightAppendPow, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [whiskerLeft_hom_inv_assoc, associator_inv_naturality_middle,
      ← comp_whiskerRight_assoc, ih, comp_whiskerRight, Category.assoc,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

def wordCup : ∀ n, 𝟙_ C ⟶ tensorPow Vᘁ n ⊗ rightAppendPow V n
  | 0 => (λ_ (𝟙_ C)).inv
  | n+1 => show 𝟙_ C ⟶ (Vᘁ ⊗ tensorPow Vᘁ n) ⊗ (rightAppendPow V n ⊗ V) from
      coevP V ⊗≫ (Vᘁ ◁ wordCup n) ▷ V ⊗≫ 𝟙 _

def wordCap : ∀ n, tensorPow Vᘁ n ⊗ rightAppendPow V n ⟶ 𝟙_ C
  | 0 => (λ_ (𝟙_ C)).hom
  | n+1 => show (Vᘁ ⊗ tensorPow Vᘁ n) ⊗ (rightAppendPow V n ⊗ V) ⟶ 𝟙_ C from
      𝟙 _ ⊗≫ (Vᘁ ◁ wordCap n) ▷ V ⊗≫ ε_ V Vᘁ

def closeMany (A Y : C) (n : ℕ)
    (g : A ⊗ (Y ⊗ tensorPow Vᘁ n) ⟶ (Y ⊗ tensorPow Vᘁ n) ⊗ V) :
    A ⊗ Y ⟶ Y ⊗ V :=
  𝟙 _ ⊗≫ (A ⊗ Y) ◁ wordCup V n ⊗≫
    g ▷ rightAppendPow V n ⊗≫ (Y ⊗ tensorPow Vᘁ n) ◁ (reorder V n).hom ⊗≫
      Y ◁ (wordCap V n ▷ V) ⊗≫ 𝟙 _

theorem closeMany_zero (A Y : C) (g : A ⊗ Y ⟶ Y ⊗ V) :
    closeMany V A Y 0 ((A ◁ (ρ_ Y).hom) ≫ g ≫ (ρ_ Y).inv ▷ V) = g := by
  simp only [closeMany, wordCup, wordCap, reorder, tensorPow, rightAppendPow, Iso.trans_hom, Iso.symm_hom, comp_whiskerRight]
  monoidal

theorem closeMany_succ (A Y : C) (n : ℕ)
    (g : A ⊗ (Y ⊗ tensorPow Vᘁ (n+1)) ⟶ (Y ⊗ tensorPow Vᘁ (n+1)) ⊗ V) :
    (𝟙 (A ⊗ Y) ⊗≫ (A ⊗ Y) ◁ coevP V ⊗≫
      (closeMany V A (Y ⊗ Vᘁ) n
        ((A ◁ (α_ Y Vᘁ (tensorPow Vᘁ n)).hom) ≫ g ≫
          (α_ Y Vᘁ (tensorPow Vᘁ n)).inv ▷ V)) ▷ V ⊗≫
      Y ◁ (ε_ V Vᘁ ▷ V) ⊗≫ 𝟙 (Y ⊗ V)) =
    closeMany V A Y (n+1) g := by
  simp only [closeMany, wordCup, wordCap, reorder, tensorPow, rightAppendPow, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  dsimp only [monoidalComp]
  monoidal


section Fusion
variable (k : Type) [Field k] [IsAlgClosed k]
  [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
attribute [local instance] Abelian.hasFiniteBiproducts

omit [PivotalCategory C] in
theorem uncurried_naturality {Y Y' : C} (f : Y ⟶ Y') :
    inductionObj V ◁ f ≫ uncurried k V Y' = uncurried k V Y ≫ f ▷ V := by
  unfold uncurried
  rw [← Category.assoc, inductionβHom_naturality, Category.assoc, Category.assoc]
  exact congrArg (inductionβHom k V Y ≫ ·)
    (whisker_exchange f ((forgetInductionAdjunction k C).counit.app V)).symm

omit [PivotalCategory C] in
theorem uncurried_unit :
    uncurried k V (𝟙_ C) = (ρ_ (inductionObj V)).hom ≫
      (forgetInductionAdjunction k C).counit.app V ≫ (λ_ V).inv := by
  rw [uncurried, inductionβHom_tensorUnit]
  monoidal

theorem contractIterate_closeMany (n : ℕ) (Y : C) :
    contractIterate k V n Y = closeMany V (inductionObj V) Y n
      (uncurried k V (Y ⊗ tensorPow Vᘁ n)) := by
  induction n generalizing Y with
  | zero =>
    change uncurried k V Y = closeMany V (inductionObj V) Y 0 (uncurried k V (Y ⊗ 𝟙_ C))
    have hu : uncurried k V (Y ⊗ 𝟙_ C) =
        inductionObj V ◁ (ρ_ Y).hom ≫ uncurried k V Y ≫ (ρ_ Y).inv ▷ V := by
      rw [← Category.assoc, uncurried_naturality, Category.assoc, ← comp_whiskerRight,
        Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
    rw [hu]
    exact (closeMany_zero V (inductionObj V) Y (uncurried k V Y)).symm
  | succ n ih =>
    rw [contractIterate, ih, contract]
    let Y' := Y ⊗ tensorPow Vᘁ (n+1)
    have h : uncurried k V ((Y ⊗ Vᘁ) ⊗ tensorPow Vᘁ n) =
        (inductionObj V ◁ (α_ Y Vᘁ (tensorPow Vᘁ n)).hom) ≫ uncurried k V Y' ≫
          (α_ Y Vᘁ (tensorPow Vᘁ n)).inv ▷ V := by
      rw [← Category.assoc, uncurried_naturality, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
        id_whiskerRight, Category.comp_id]
    rw [h]
    exact closeMany_succ V (inductionObj V) Y n (uncurried k V Y')

/-- Compression into the unit summand leaves an endomorphism of the original object. -/
def finalClosure {A : C} (n : ℕ) (g : A ⊗ tensorPow Vᘁ n ⟶ tensorPow Vᘁ n ⊗ V) : A ⟶ V :=
  𝟙 _ ⊗≫ A ◁ wordCup V n ⊗≫ g ▷ rightAppendPow V n ⊗≫
    tensorPow Vᘁ n ◁ (reorder V n).hom ⊗≫ wordCap V n ▷ V ⊗≫ 𝟙 _

omit [Abelian C] [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C]
  [Fintype (SimpleClasses C)] in
theorem closeMany_unit {A : C} (n : ℕ) (g : A ⊗ tensorPow Vᘁ n ⟶ tensorPow Vᘁ n ⊗ V) :
    (ρ_ A).inv ≫ closeMany V A (𝟙_ C) n
        ((A ◁ (λ_ (tensorPow Vᘁ n)).hom) ≫ g ≫ (λ_ (tensorPow Vᘁ n)).inv ▷ V) ≫ (λ_ V).hom =
      finalClosure V n g := by
  unfold closeMany finalClosure
  dsimp only [monoidalComp]
  simp only [comp_whiskerRight]
  monoidal

variable [Simple (𝟙_ C)]

theorem twist_finalClosure (n : ℕ) :
    (((CategoryTheory.End.of (inverseTwist k V)) ^ n).asHom).f ≫
        (forgetInductionAdjunction k C).counit.app V =
      finalClosure V n (uncurried k V (tensorPow Vᘁ n)) := by
  rw [← closeMany_unit V n]
  have hn : uncurried k V ((𝟙_ C) ⊗ tensorPow Vᘁ n) =
      inductionObj V ◁ (λ_ (tensorPow Vᘁ n)).hom ≫ uncurried k V (tensorPow Vᘁ n) ≫
        (λ_ (tensorPow Vᘁ n)).inv ▷ V := by
    rw [← Category.assoc, uncurried_naturality, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  rw [← hn, ← contractIterate_closeMany, ← inverseTwist_iterate, uncurried_unit]
  let f : inductionObj V ⟶ inductionObj V :=
    (((CategoryTheory.End.of (inverseTwist k V)) ^ n).asHom).f
  let p : inductionObj V ⟶ V := (forgetInductionAdjunction k C).counit.app V
  change f ≫ p = (ρ_ (inductionObj V)).inv ≫
    (f ▷ 𝟙_ C ≫ (ρ_ (inductionObj V)).hom ≫ p ≫ (λ_ V).inv) ≫ (λ_ V).hom
  monoidal

end Fusion

end SpectralBounds.Arithmetic.IndicatorIdentity
