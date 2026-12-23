module
public import SpectralBounds.Graphs.RootedComponentPrincipal
public import SpectralBounds.Assembly.Realization
import Mathlib.Tactic.Linarith

/-! The two external subfactor results, specialized to a single inclusion.
The record contains observations of an inclusion. It is not a definition of
a II₁ factor or an assertion that arbitrary data come from one. -/
@[expose] public section
noncomputable section
namespace SpectralBounds
open Spectral Real

/-- Jones index, positive box dimensions and the two rooted principal graphs. -/
structure SubfactorData where
  index : ℝ
  box : ℕ → ℕ
  box_zero : box 0 = 1
  Vertex : Bool → Type
  root : ∀ b, Vertex b
  edges : ∀ b, Vertex b → Vertex b → ℕ

namespace SubfactorData

def First (D : SubfactorData) (s : ℕ) : Prop :=
  (∀ j ≤ s, D.box j = catalan j) ∧ D.box (s+1) ≠ catalan (s+1)

def FiniteDepth (D : SubfactorData) : Prop := ∀ b, Finite (D.Vertex b)

/-- In the classified range the maximum finite supertransitivity is seven,
attained by extended Haagerup. Temperley–Lieb has no first discrepancy. -/
def SmallIndexClassification (D : SubfactorData) : Prop :=
  4 < D.index → D.index ≤ 21/4 → ∀ s : ℕ, D.First s → s ≤ 7

theorem SmallIndexClassification.index_gt {D : SubfactorData}
    (small : D.SmallIndexClassification) (hi : 4 < D.index)
    {s : ℕ} (first : D.First s) (hs : 8 ≤ s) : 21/4 < D.index := by
  exact lt_of_not_ge fun h => (Nat.not_succ_le_self 7) (hs.trans (small hi h s first))

/-- Identification of rooted multigraphs, including parallel edges. -/
def GraphsAgree (D : SubfactorData) {J : Type} {T : Triangle.Cups J} {u : ℝ} (W : ShadedTower T u) : Prop :=
  ∀ b, ∃ e : D.Vertex b ≃ W.PrincipalVertex b, e (D.root b) = W.principalRoot b ∧
    ∀ x y, D.edges b x y = (W.principalGraph b).multiplicity (e x) (e y)

/-- The bimodule standard invariant, needed only in the irreducible case.
The first box detects irreducibility. No indicator or rotation formula is assumed. -/
structure HasStandardInvariant (D : SubfactorData) : Prop where
  box_one_edges : ∀ b, D.box 1 = ∑ᶠ y, (D.edges b (D.root b) y)^2
  tower :
    4 < D.index → D.box 1 = 1 →
    ∃ (u : ℝ) (J : Type) (T : Triangle.Cups J) (W : ShadedTower T u),
      0 ≤ u ∧ 2*cosh u = √D.index ∧ T.Generated ∧ D.box = W.box ∧ D.GraphsAgree W

end SubfactorData
end SpectralBounds
