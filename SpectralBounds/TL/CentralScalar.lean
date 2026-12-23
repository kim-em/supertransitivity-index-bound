/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Ported from Tau Ceti PR #66279 at 065a53d500bf6df72364182d4464c03ce20666d9.
https://github.com/TauCetiProject/TauCeti/pull/66279
Source module: CategoryTheory/Monoidal/Scalar. -/
module

public import TauCeti.CategoryTheory.Monoidal.Scalar

public section

open CategoryTheory MonoidalCategory
universe v u
namespace TauCeti
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A scalar central at `X` acting from the left on `Y`, tensored on the left with `X`, is its left
action on `X ⊗ Y`. -/
theorem CirclesCommuteAt.whiskerLeft_leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom
    {d : 𝟙_ C ⟶ 𝟙_ C} {X : C} (h : CirclesCommuteAt d X) (Y : C) :
    X ◁ ((λ_ Y).inv ≫ d ▷ Y ≫ (λ_ Y).hom) =
      (λ_ (X ⊗ Y)).inv ≫ d ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom := by
  rw [circlesCommuteAt_iff] at h
  -- Move the scalar across the middle unit, then through `X`.
  calc
    _ = ((ρ_ X).inv ≫ X ◁ d ≫ (ρ_ X).hom) ▷ Y := by monoidal
    _ = ((λ_ X).inv ≫ d ▷ X ≫ (λ_ X).hom) ▷ Y := congrArg (· ▷ Y) h
    _ = _ := by monoidal

end TauCeti
