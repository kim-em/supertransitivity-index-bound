/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Ported from Tau Ceti PR #66279 at 065a53d500bf6df72364182d4464c03ce20666d9.
https://github.com/TauCetiProject/TauCeti/pull/66279
Source module: CategoryTheory/Monoidal/Rigid/Functor. -/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
universe v₁ v₂ u₁ u₂
namespace TauCeti
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- If the functor of a monoidal equivalence `E` sends the self-duality of `g` to that of `W`, then
the inverse of `E` sends the self-duality of `W` to that of `g`. The identification is the image of
`e.symm` under `E.inverse`, followed by the inverse unit of `E` at `g`. -/
theorem SendsSelfDuality.inverse {g : C} [ExactPairing g g] {W : D} [ExactPairing W W]
    {E : C ≌ D} [E.functor.Monoidal] [E.inverse.Monoidal] [E.IsMonoidal]
    {e : E.functor.obj g ≅ W} (h : SendsSelfDuality E.functor W e) :
    SendsSelfDuality E.inverse g (E.inverse.mapIso e.symm ≪≫ (E.unitIso.app g).symm) where
  coevaluation := by
    have hδ : ε E.functor ≫ E.functor.map (η_ g g) ≫ δ E.functor g g ≫ (e.hom ⊗ₘ e.hom) =
        η_ W W := by
      rw [reassoc_of% h.coevaluation]
      simp
    have hε : ε E.inverse ≫ E.inverse.map (ε E.functor) = E.unitIso.hom.app (𝟙_ C) :=
      E.toAdjunction.ε_comp_map_ε
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Functor.mapIso_inv,
      ← tensorHom_comp_tensorHom, Category.assoc, μ_natural]
    rw [← E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc,
      ← E.unit_naturality_assoc, ← hδ]
    simp [reassoc_of% hε]
  evaluation := by
    have hδ : δ E.functor g g ≫ (e.hom ⊗ₘ e.hom) ≫ ε_ W W =
        E.functor.map (ε_ g g) ≫ η E.functor := by
      rw [← h.evaluation]
      simp
    have hmap := congrArg E.inverse.map hδ
    simp only [Functor.map_comp] at hmap
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Functor.mapIso_inv,
      ← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc]
    rw [← E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc, reassoc_of% hmap,
      E.unit_naturality_assoc, E.unitIso_hom_app_comp_inverse_map_η_functor_assoc]
    simp

end TauCeti
