/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Ported from Tau Ceti PR #66279 at 065a53d500bf6df72364182d4464c03ce20666d9.
https://github.com/TauCetiProject/TauCeti/pull/66279
Source module: CategoryTheory/Monoidal/Category. -/
module

public import TauCeti.CategoryTheory.Monoidal.Category

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Iso

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A A' B B' D P P' Q Q' S S' : C}

/-- Conjugating a left whiskering by `A ⊗ B` amounts to conjugating it by `B` and then by `A`. -/
theorem conj_associator_trans_tensor_whiskerLeft (a : B ⊗ P ≅ Q) (a' : B ⊗ P' ≅ Q')
    (b : A ⊗ Q ≅ S) (b' : A ⊗ Q' ≅ S') (f : P ⟶ P') :
    (α_ A B P ≪≫ whiskerLeftIso A a ≪≫ b).inv ≫ (A ⊗ B) ◁ f ≫
        (α_ A B P' ≪≫ whiskerLeftIso A a' ≪≫ b').hom =
      b.inv ≫ A ◁ (a.inv ≫ B ◁ f ≫ a'.hom) ≫ b'.hom := by
  simp

/-- A morphism on the second factor of `A ⊗ B` is conjugated inside the whiskering by `A`. -/
theorem conj_associator_trans_whiskerLeft_whiskerRight (a : B ⊗ P ≅ Q) (a' : B' ⊗ P ≅ Q')
    (b : A ⊗ Q ≅ S) (b' : A ⊗ Q' ≅ S') (f : B ⟶ B') :
    (α_ A B P ≪≫ whiskerLeftIso A a ≪≫ b).inv ≫ (A ◁ f) ▷ P ≫
        (α_ A B' P ≪≫ whiskerLeftIso A a' ≪≫ b').hom =
      b.inv ≫ A ◁ (a.inv ≫ f ▷ P ≫ a'.hom) ≫ b'.hom := by
  simp

/-- A morphism on the first factor of `A ⊗ B` does not see the absorption of the second. -/
theorem conj_associator_trans_whiskerRight_whiskerRight (a : B ⊗ P ≅ Q) (b : A ⊗ Q ≅ S)
    (b' : A' ⊗ Q ≅ S') (f : A ⟶ A') :
    (α_ A B P ≪≫ whiskerLeftIso A a ≪≫ b).inv ≫ (f ▷ B) ▷ P ≫
        (α_ A' B P ≪≫ whiskerLeftIso A' a ≪≫ b').hom =
      b.inv ≫ f ▷ Q ≫ b'.hom := by
  simp only [trans_inv, trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc,
    associator_naturality_left_assoc, inv_hom_id_assoc, whisker_exchange_assoc,
    whiskerLeft_inv_hom_assoc]

/-- Conjugating the right whiskering of a composite is the composite of the conjugates, for any
choice of the isomorphism at the middle object. -/
theorem conj_whiskerRight_comp (a : A ⊗ P ≅ Q) (b : B ⊗ P ≅ Q') (c : D ⊗ P ≅ S) (f : A ⟶ B)
    (g : B ⟶ D) : a.inv ≫ (f ≫ g) ▷ P ≫ c.hom =
      (a.inv ≫ f ▷ P ≫ b.hom) ≫ b.inv ≫ g ▷ P ≫ c.hom := by
  simp

/-- Absorbing `D`, then `B`, then `A` commutes with reassociating `(A ⊗ B) ⊗ D`. -/
theorem associator_hom_whiskerRight_comp_associator_trans (a : D ⊗ P ≅ Q) (b : B ⊗ Q ≅ Q')
    (c : A ⊗ Q' ≅ S) :
    (α_ A B D).hom ▷ P ≫ (α_ A (B ⊗ D) P ≪≫
        whiskerLeftIso A (α_ B D P ≪≫ whiskerLeftIso B a ≪≫ b) ≪≫ c).hom =
      (α_ (A ⊗ B) D P ≪≫ whiskerLeftIso (A ⊗ B) a ≪≫
        α_ A B Q ≪≫ whiskerLeftIso A b ≪≫ c).hom := by
  simp

/-- Absorbing the unit on the left of `A` amounts to removing it. -/
theorem leftUnitor_hom_whiskerRight_comp_hom (a : A ⊗ P ≅ Q) :
    (λ_ A).hom ▷ P ≫ a.hom = (α_ (𝟙_ C) A P ≪≫ whiskerLeftIso (𝟙_ C) a ≪≫ λ_ Q).hom := by
  simp

/-- Absorbing the unit on the right of `A` amounts to removing it. -/
theorem rightUnitor_hom_whiskerRight_comp_hom (a : A ⊗ P ≅ Q) :
    (ρ_ A).hom ▷ P ≫ a.hom = (α_ A (𝟙_ C) P ≪≫ whiskerLeftIso A (λ_ P) ≪≫ a).hom := by
  simp

/-- Morphisms `f : S ⟶ S'` and `g : A ⟶ B` intertwined by isomorphisms `i` and `j` stay so after
adding a unit factor on the right and composing with `a` and `b`. -/
theorem conj_rightUnitor_symm_of_comp_eq (i : S ≅ A) (j : S' ≅ B) (a : A ⊗ 𝟙_ C ≅ Q)
    (b : B ⊗ 𝟙_ C ≅ Q') {f : S ⟶ S'} {g : A ⟶ B} (h : f ≫ j.hom = i.hom ≫ g) :
    (i ≪≫ (ρ_ A).symm ≪≫ a).inv ≫ f ≫ (j ≪≫ (ρ_ B).symm ≪≫ b).hom =
      a.inv ≫ g ▷ 𝟙_ C ≫ b.hom := by
  simp [reassoc_of% h]

end CategoryTheory.Iso
