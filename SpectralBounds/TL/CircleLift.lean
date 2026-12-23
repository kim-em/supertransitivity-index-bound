/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Ported from Tau Ceti PR #66279 at 065a53d500bf6df72364182d4464c03ce20666d9.
https://github.com/TauCetiProject/TauCeti/pull/66279
Source module: CategoryTheory/Monoidal/Free/CircleCentral. -/
module

public import TauCeti.CategoryTheory.Monoidal.Free.CircleCentral
import all TauCeti.CategoryTheory.Monoidal.Free.CircleCentral

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
universe v u
namespace TauCeti.CircleCentralSelfDualityCat
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : C) [ExactPairing V V]
variable (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V)

/-- The interpretation preserves left whiskering strictly. -/
@[simp]
theorem lift_map_whiskerLeft (X : CircleCentralSelfDualityCat)
    {Y Z : CircleCentralSelfDualityCat} (f : Y ⟶ Z) :
    (lift V hc).map (X ◁ f) = (lift V hc).obj X ◁ (lift V hc).map f := by
  rw [Functor.Monoidal.map_whiskerLeft, lift_μ, lift_δ]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The interpretation preserves right whiskering strictly. -/
@[simp]
theorem lift_map_whiskerRight {Y Z : CircleCentralSelfDualityCat} (f : Y ⟶ Z)
    (X : CircleCentralSelfDualityCat) :
    (lift V hc).map (f ▷ X) = (lift V hc).map f ▷ (lift V hc).obj X := by
  rw [Functor.Monoidal.map_whiskerRight, lift_μ, lift_δ]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The interpretation sends the forward associator to the forward associator. -/
@[simp]
theorem lift_map_associator_hom (X Y Z : CircleCentralSelfDualityCat) :
    (lift V hc).map (α_ X Y Z).hom =
      (α_ ((lift V hc).obj X) ((lift V hc).obj Y) ((lift V hc).obj Z)).hom :=
  TensorSignature.FreeMonoidal.lift_map_associator_hom _ _ X.as.as Y.as.as Z.as.as

/-- The interpretation sends the inverse associator to the inverse associator. -/
@[simp]
theorem lift_map_associator_inv (X Y Z : CircleCentralSelfDualityCat) :
    (lift V hc).map (α_ X Y Z).inv =
      (α_ ((lift V hc).obj X) ((lift V hc).obj Y) ((lift V hc).obj Z)).inv :=
  TensorSignature.FreeMonoidal.lift_map_associator_inv _ _ X.as.as Y.as.as Z.as.as

/- The unitor lemmas are not `@[simp]`, matching `TensorSignature.FreeMonoidal.lift`. -/

/-- The interpretation sends the forward left unitor to the forward left unitor. -/
theorem lift_map_leftUnitor_hom (X : CircleCentralSelfDualityCat) :
    (lift V hc).map (λ_ X).hom = (λ_ ((lift V hc).obj X)).hom :=
  TensorSignature.FreeMonoidal.lift_map_leftUnitor_hom _ _ X.as.as

/-- The interpretation sends the inverse left unitor to the inverse left unitor. -/
theorem lift_map_leftUnitor_inv (X : CircleCentralSelfDualityCat) :
    (lift V hc).map (λ_ X).inv = (λ_ ((lift V hc).obj X)).inv :=
  TensorSignature.FreeMonoidal.lift_map_leftUnitor_inv _ _ X.as.as

/-- The interpretation sends the forward right unitor to the forward right unitor. -/
theorem lift_map_rightUnitor_hom (X : CircleCentralSelfDualityCat) :
    (lift V hc).map (ρ_ X).hom = (ρ_ ((lift V hc).obj X)).hom :=
  TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom _ _ X.as.as

/-- The interpretation sends the inverse right unitor to the inverse right unitor. -/
theorem lift_map_rightUnitor_inv (X : CircleCentralSelfDualityCat) :
    (lift V hc).map (ρ_ X).inv = (ρ_ ((lift V hc).obj X)).inv :=

  TensorSignature.FreeMonoidal.lift_map_rightUnitor_inv _ _ X.as.as

end TauCeti.CircleCentralSelfDualityCat
