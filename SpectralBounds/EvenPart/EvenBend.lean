module
public import SpectralBounds.Diagrams.CupAction
public import TauCeti.CategoryTheory.Linear.FullyFaithful
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-! Bending through the inclusion of the even category. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Rotation
open CategoryTheory MonoidalCategory TauCeti Spectral FirstSplit Real
variable {ι : Type} {T : Triangle.Cups ι} {s : ℕ} {I u : ℝ}

structure Even (W : ShadedTower T u) (G : Generator I) where
  F : G.V ⥤ T.S.C
  [add : F.Additive]
  [lin : F.Linear ℂ]
  [full : F.Full]
  [faithful : F.Faithful]
  unit : F.obj (𝟙_ G.V) ≅ W.seed true
  step : ∀ Y, F.obj (Y ⊗ pair G) ≅ (F.obj Y ⊗ T.U) ⊗ T.U

namespace Even
attribute [instance] add lin full faithful
variable {W : ShadedTower T u} {G : Generator I} (P : Even W G)

def words (j : ℕ) : P.F.obj (tensorPow (pair G) j) ≅ power T (W.seed true) (j+j) := by
  induction j with
  | zero => exact P.unit
  | succ j ih =>
    rw [show j+1+(j+1) = (j+j)+1+1 by omega]
    exact P.F.mapIso (tensorPowSuccIso (pair G) j).symm ≪≫ P.step _ ≪≫
      (tensorRight T.U).mapIso ((tensorRight T.U).mapIso ih)

def bend (j : ℕ) (hj : 1 ≤ j) : CategoryTheory.End (power T (W.seed true) j) ≃ₗ[ℂ]
    (𝟙_ G.V ⟶ tensorPow (pair G) (j-1+1)) :=
  CategoryTheory.End.linearEquiv.trans ((bendEquiv T (W.seed true) j j).trans
    ((Linear.homCongr ℂ P.unit.symm ((P.words j).symm ≪≫
      P.F.mapIso (eqToIso (by rw [Nat.sub_add_cancel hj])))).trans
      (P.F.homLinearEquiv ℂ _ _).symm))


def Turns (s : ℕ) : Prop :=
  ∀ j (hj : 1 ≤ j), j ≤ s → ∀ x : diagrams (2*cosh u) j,
    frobeniusSchurRotate (pair G) (j-1)
      (P.bend j hj ((tower T (W.seed true) W.loop).act j (CategoryTheory.End.of x))) =
      P.bend j hj ((tower T (W.seed true) W.loop).act j (CategoryTheory.End.of (rotatePair x)))

def box (h : W.First s) (r : P.Turns s) (j : ℕ) (hj : 1 ≤ j) (hs : j ≤ s) :
    Box (ShadedWords.words (⟨W,h⟩ : ShadedWords T u s)) G j where
  act := (tower T (W.seed true) W.loop).act j
  preserve x := by
    rw [T.S.balance,← (tower T (W.seed true) W.loop).preserve (W.root true) W.loop]
    rfl
  bend := P.bend j hj
  turn := r j hj hs

end Even
end SpectralBounds.Arithmetic.Rotation
