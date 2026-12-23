/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Ported from Tau Ceti PR #66279 at 065a53d500bf6df72364182d4464c03ce20666d9.
https://github.com/TauCetiProject/TauCeti/pull/66279
Source module: Combinatorics/PlanarMatching/Generator. -/
module

public import TauCeti.Combinatorics.PlanarMatching.Generator
import all TauCeti.Combinatorics.PlanarMatching.Generator

public section

open CategoryTheory MonoidalCategory
namespace TauCeti.TLDiagCat

/-- Adding a straight strand on the left shifts the generators by one place. -/
theorem cast_id_tensor_diagram_e (n : ℕ) (i : Fin (n - 1)) :
    TLDiagram.cast (Nat.add_comm 1 n) (Nat.add_comm 1 n)
        ((TLDiagram.id 1).tensor (e n i).diagram) =
      (e (n + 1) ⟨i + 1, by omega⟩).diagram := by
  -- The numbers of straight strands agree, but not by definition.
  have key (D : TLDiagram 2 2) {a j k k' : ℕ} (hj : j = 1 + a) (hk : k' = k) {N : ℕ}
      (h₁ : 1 + (a + 2 + k) = N) (h₂ : j + 2 + k' = N) :
      TLDiagram.cast h₁ h₁ ((TLDiagram.id 1).tensor (((TLDiagram.id a).tensor D).tensor
        (TLDiagram.id k))) =
        TLDiagram.cast h₂ h₂ (((TLDiagram.id j).tensor D).tensor (TLDiagram.id k')) := by
    subst hj hk
    simp only [← TLDiagram.id_tensor_id, TLDiagram.tensor_assoc, TLDiagram.tensor_cast,
      TLDiagram.cast_tensor, TLDiagram.cast_cast]
  simp only [diagram_e, TLDiagram.tensor_cast, TLDiagram.cast_cast]
  exact key _ (Nat.add_comm i 1) (by dsimp only; omega) _ _

/-- The first generator on `n + 2` points is the composite `cap ≫ cup` to the left of `n`
straight strands. -/
theorem e_zero {n : ℕ} :
    e (n + 2) (0 : Fin (n + 1)) =
      eqToHom (TLDiagCat.ext (Nat.add_comm n 2)) ≫ (cap ≫ cup) ▷ of n ≫
        eqToHom (TLDiagCat.ext (Nat.add_comm 2 n)) := by
  ext1
  simp [e_eq_pad, diagram_pad, TLDiagram.tensor_comp_tensor]

end TauCeti.TLDiagCat
