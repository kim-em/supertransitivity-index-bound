module
public import SpectralBounds.Indicators.IndicatorIdentityClosure
public import SpectralBounds.Indicators.IndicatorIdentityUnit
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! Read the trace contribution from each basis vector of the unit summand. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.IndicatorIdentity
open CategoryTheory CategoryTheory.Limits CategoryTheory.Center MonoidalCategory TauCeti
open scoped Classical
variable {C : Type} [SmallCategory C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
variable (V : C)

theorem finalClosure_precomp {A A' : C} (n : ℕ) (f : A' ⟶ A)
    (g : A ⊗ tensorPow Vᘁ n ⟶ tensorPow Vᘁ n ⊗ V) :
    f ≫ finalClosure V n g = finalClosure V n (f ▷ tensorPow Vᘁ n ≫ g) := by
  unfold finalClosure
  rw [comp_whiskerRight]
  have he : f ≫ (ρ_ A).inv ≫ A ◁ wordCup V n =
      (ρ_ A').inv ≫ A' ◁ wordCup V n ≫ f ▷ (tensorPow Vᘁ n ⊗ rightAppendPow V n) := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange]
  calc
    _ = (f ≫ (ρ_ A).inv ≫ A ◁ wordCup V n) ⊗≫
        g ▷ rightAppendPow V n ⊗≫ tensorPow Vᘁ n ◁ (reorder V n).hom ⊗≫
        wordCap V n ▷ V ⊗≫ 𝟙 V := by monoidal
    _ = _ := by rw [he]; monoidal

def out (n : ℕ) (g : tensorPow Vᘁ n ⟶ 𝟙_ C) : 𝟙_ C ⟶ rightAppendPow V n :=
  wordCup V n ≫ g ▷ rightAppendPow V n ≫ (λ_ _).hom

def inp (n : ℕ) (f : 𝟙_ C ⟶ tensorPow Vᘁ n) : rightAppendPow V n ⟶ 𝟙_ C :=
  (λ_ _).inv ≫ f ▷ rightAppendPow V n ≫ wordCap V n

def rankOne {D : C} (f : 𝟙_ C ⟶ D) (g : D ⟶ 𝟙_ C) : V ⊗ D ⟶ D ⊗ V :=
  𝟙 _ ⊗≫ V ◁ g ⊗≫ f ▷ V ⊗≫ 𝟙 _

theorem closure_rankOne (n : ℕ) (f : 𝟙_ C ⟶ tensorPow Vᘁ n) (g : tensorPow Vᘁ n ⟶ 𝟙_ C) :
    finalClosure V n (rankOne V f g) =
      𝟙 V ⊗≫ V ◁ out V n g ⊗≫ (reorder V n).hom ⊗≫ inp V n f ▷ V ⊗≫ 𝟙 V := by
  have h := whisker_exchange f (reorder V n).hom
  unfold finalClosure rankOne out inp
  dsimp only [monoidalComp]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  calc
    _ = 𝟙 V ⊗≫ V ◁ wordCup V n ⊗≫ (V ◁ g) ▷ rightAppendPow V n ⊗≫
        (f ▷ (V ⊗ rightAppendPow V n) ≫ tensorPow Vᘁ n ◁ (reorder V n).hom) ⊗≫ wordCap V n ▷ V ⊗≫ 𝟙 V := by
      dsimp only [monoidalComp]
      monoidal
    _ = _ := by rw [← h]; dsimp only [monoidalComp]; monoidal

variable (k : Type) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

def finalClosureLinear (A : C) (n : ℕ) :
    (A ⊗ tensorPow Vᘁ n ⟶ tensorPow Vᘁ n ⊗ V) →ₗ[k] (A ⟶ V) where
  toFun := finalClosure V n
  map_add' f g := by
    unfold finalClosure
    simp only [monoidalComp, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add,
      Preadditive.add_comp]
  map_smul' c f := by
    unfold finalClosure
    simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
      Linear.smul_comp]
    rfl

section Fusion
variable [IsAlgClosed k] [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

theorem compressed_inverseTwist (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (𝟙_ C ⟶ tensorPow Vᘁ n)) :
    unitInclusion k V ≫ (((CategoryTheory.End.of (inverseTwist k V)) ^ n).asHom).f ≫
        (forgetInductionAdjunction k C).counit.app V =
      ∑ i, 𝟙 V ⊗≫ V ◁ out V n (b.homDual i) ⊗≫ (reorder V n).hom ⊗≫
        inp V n (b i) ▷ V ⊗≫ 𝟙 V := by
  let := Abelian.hasFiniteBiproducts (C := C)
  erw [twist_finalClosure, finalClosure_precomp, unit_uncurried k V _ b]
  change finalClosureLinear V k V n (∑ i, rankOne V (b i) (b.homDual i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => closure_rankOne V n (b i) (b.homDual i)

end Fusion
end SpectralBounds.Arithmetic.IndicatorIdentity
