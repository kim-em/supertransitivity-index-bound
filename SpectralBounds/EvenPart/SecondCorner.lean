module
public import SpectralBounds.EvenPart.SecondSimple
public import SpectralBounds.EvenPart.EvenCornerMonoidal
public import SpectralBounds.EvenPart.EvenAbelian

/-! The complement of the cup belongs to the even corner. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.SecondSimple
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti Real
attribute [local instance] Abelian.hasFiniteBiproducts
variable {ι : Type} {T : Triangle.Cups ι} {u : ℝ} (W : ShadedTower T u)

theorem support : EvenCorner.support W (obj W) := by
  let e := split W
  refine EvenCorner.support_retract W (biprod.inr ≫ e.inv) (e.hom ≫ biprod.snd) ?_ ?_
  · simp [Category.assoc]
  · exact EvenCorner.support_power W 1

def corner : EvenCorner.Corner W := ⟨obj W,support W⟩

theorem leftDim_ambient : leftDim (obj W) = (((2*cosh u)^2-1 : ℝ) : ℂ) • W.shade true := by
  rw [leftDim_of_support W (support W).2,dimension W]

theorem simple_corner {s : ℕ} (h : W.First s) (hs : 2 ≤ s) :
    Simple (corner W) :=
  (EvenCorner.simple_iff W (corner W)).mpr (simple W h hs)

/-- The length-two word splits in the even corner itself. -/
def split_corner : EvenCorner.power W 1 ≅ (𝟙_ (EvenCorner.Corner W)) ⊞ corner W := by
  let := preservesBinaryBiproduct_of_preservesBinaryProduct (EvenCorner.inclusion W)
    (X := 𝟙_ (EvenCorner.Corner W)) (Y := corner W)
  exact (EvenCorner.inclusion W).preimageIso
    (split W ≪≫ ((EvenCorner.inclusion W).mapBiprod (𝟙_ (EvenCorner.Corner W)) (corner W)).symm)


end SpectralBounds.Spectral.SecondSimple
