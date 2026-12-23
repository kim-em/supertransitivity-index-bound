module
public import SpectralBounds.SubfactorTheorems
public import SpectralBounds.Rotation.EvenRotationCanonical
public import SpectralBounds.EvenPart.StrandSymmetry

/-! Making the strand symmetric and taking the even corner gives the
cyclic matching basis at every level before the first discrepancy. -/
@[expose] public section
noncomputable section
namespace SpectralBounds
open Spectral Arithmetic Real CategoryTheory TauCeti

namespace Spectral.ShadedWords
open EvenCorner
variable {u I : ℝ} {k : ℕ} {J : Type} [Finite J] {T : Triangle.Cups J}
    (W : ShadedWords T u k) (two : 2 ≤ k) (hi : 0 ≤ I)
    (eq : 2*cosh u = √I) (gen : T.Generated)

abbrev evenGenerator : Generator I :=
  generator (symmetricTower W.toShadedTower) (symmetricWords W).first two hi eq gen

theorem normalized : (W.evenGenerator two hi eq gen).Normalized :=
  generator_normalized _ _ _ _ _ _

theorem matching (j : ℕ) (hj : 1 ≤ j) (ht : j ≤ k) :
    Nonempty (Rotation.MatchingBasis (W.evenGenerator two hi eq gen) j) := by
  cases j with
  | zero => exact (Nat.not_succ_le_zero _ hj).elim
  | succ n =>
    exact ⟨Rotation.MonoidalInterpretation.canonicalMatching
      (symmetricCups W.toShadedTower) (symmetricTower W.toShadedTower)
      (symmetricWords W).first two hi eq gen (strand_symmetry W.toShadedTower) n ht⟩

end Spectral.ShadedWords
end SpectralBounds
