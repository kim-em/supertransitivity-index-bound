module
public import SpectralBounds.Rotation.EvenRotationInterpretation
public import SpectralBounds.TL.UniversalProperty

/-! Interpret Temperley–Lieb diagrams by the strand self-duality and take the
even corner. This gives the cyclic matching basis without local transport tests. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Arithmetic.Rotation.MonoidalInterpretation
open CategoryTheory MonoidalCategory TauCeti ExactPairing
open Spectral EvenCorner Real

variable {J : Type} (T : Triangle.Cups J) {d : ℂ}
variable (loop : rightDim T.U = d • 𝟙 _) (hsym : (transposed T).inv = T.selfDual.hom)

include loop hsym in
theorem strandCircleCentral :
    letI := strandPairing T
    CirclesCommuteAt (η_ T.U T.U ≫ ε_ T.U T.U) T.U := by
  let := strandPairing T
  rw [strand_loop T loop hsym]
  exact circlesCommuteAt_smul_id d T.U

def ordinaryInterpretation : TLDiagCat ⥤ T.S.C :=
  letI := strandPairing T
  TLDiagCat.lift T.U (strandCircleCentral T loop hsym)

instance : (ordinaryInterpretation T loop hsym).Monoidal := by
  unfold ordinaryInterpretation
  infer_instance

def ordinaryInterpretation_strandIso :
    (ordinaryInterpretation T loop hsym).obj (TLDiagCat.of 1) ≅ T.U :=
  letI := strandPairing T
  TLDiagCat.liftObjIso T.U (strandCircleCentral T loop hsym)

theorem ordinaryInterpretation_pairing :
    letI := strandPairing T
    SendsSelfDuality (ordinaryInterpretation T loop hsym) T.U
      (ordinaryInterpretation_strandIso T loop hsym) :=
  letI := strandPairing T
  TLDiagCat.lift_sendsSelfDuality T.U (strandCircleCentral T loop hsym)

variable {u I : ℝ} {s : ℕ} [Finite J] (W : ShadedTower T u)
variable (initial : W.First s) (hs : 2 ≤ s) (hi : 0 ≤ I) (index : 2*cosh u = √I)
variable (generated : ∀ y : SimpleClasses T.S.C, ∃ n, simpleMultiplicities (tensorPow T.U n) y ≠ 0)

/-- In every degree before the first discrepancy, the even-corner invariant
space has the matching basis and pivotal rotation permutes it by two steps. -/
def canonicalMatching (hsym : (transposed T).inv = T.selfDual.hom)
    (n : ℕ) (hn : n+1 ≤ s) : MatchingBasis (generator W initial hs hi index generated) (n+1) :=
  interpretedMatching T
    (ordinaryInterpretation T W.loop hsym) (ordinaryInterpretation_strandIso T W.loop hsym)
    W initial hs hi index generated (ordinaryInterpretation_pairing T W.loop hsym) hsym n hn

end SpectralBounds.Arithmetic.Rotation.MonoidalInterpretation
