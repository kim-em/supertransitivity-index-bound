module
public import SpectralBounds.EvenPart.SecondDimension
public import SpectralBounds.EvenPart.EvenGeneration
public import SpectralBounds.Indicators.GeneratorDim
public import SpectralBounds.EvenPart.EvenBend

/-! The complement of the cup generates the even corner.
Its pivotal dimension and Frobenius–Perron dimension are both the index minus one. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.EvenCorner
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti Real
open SpectralBounds.Arithmetic
attribute [local instance] Abelian.hasFiniteBiproducts
variable {ι : Type} {T : Triangle.Cups ι} {u I : ℝ} {s : ℕ} (W : ShadedTower T u)
  [Finite ι]
  (first : W.First s) (hs : 2 ≤ s) (hi : 0 ≤ I) (index : 2*cosh u = √I)
  (generated : ∀ y : SimpleClasses T.S.C, ∃ n, simpleMultiplicities (tensorPow T.U n) y ≠ 0)

/-- The simple class of the nontrivial part of the strand pair. -/
abbrev generator : Generator I := by
  letI : Simple (SecondSimple.corner W) := SecondSimple.simple_corner W first hs
  let x := SimpleClasses.classOf (SecondSimple.corner W)
  let e : x.repr ≅ SecondSimple.corner W := SimpleClasses.classOfReprIso _
  refine {
    V := Corner W
    X := x
    dim := (frobeniusPerronDim_eq_of_iso ℂ e).trans (SecondSimple.fpdim W hi index)
    generated := fun y => ?_ }
  obtain ⟨j,hj⟩ := second_generated W generated y
  exact ⟨j,by rwa [simpleMultiplicities_eq_of_iso (tensorPowMapIso e j)]⟩

def generatorIso : (generator W first hs hi index generated).X.repr ≅ SecondSimple.corner W := by
  letI : Simple (SecondSimple.corner W) := SecondSimple.simple_corner W first hs
  exact SimpleClasses.classOfReprIso (SecondSimple.corner W)

theorem generator_normalized : (generator W first hs hi index generated).Normalized := by
  unfold Generator.Normalized
  rw [leftDim_congr (generatorIso W first hs hi index generated),
    SecondSimple.leftDim_corner W hi index]

def pairIso : Rotation.pair (generator W first hs hi index generated) ≅ power W 1 :=
  biprod.mapIso (Iso.refl _) (generatorIso W first hs hi index generated) ≪≫ (SecondSimple.split_corner W).symm

/-- The inclusion of the even corner and the identification of tensoring with the
strand pair with two successive strand steps. -/
def even : Rotation.Even W (generator W first hs hi index generated) where
  F := inclusion W
  unit := Iso.refl _
  step Y := (inclusion W).mapIso ((tensorLeft Y).mapIso (pairIso W first hs hi index generated)) ≪≫
    stepIso W Y

end SpectralBounds.Spectral.EvenCorner
