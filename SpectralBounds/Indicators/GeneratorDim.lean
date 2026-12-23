module
public import SpectralBounds.Indicators.Perron
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Character

/-! Checking the pivotal normalization on one generator suffices. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Generator
open CategoryTheory MonoidalCategory TauCeti SplitK0 Finset
variable {I : ℝ} (G : Generator I)

def Normalized : Prop := leftDim G.X.repr = ((I-1 : ℝ) : ℂ) • 𝟙 (𝟙_ G.V)

theorem character (ψ : SplitK0 G.V →+* ℂ)
    (h : ψ (simpleBasis G.V G.X) = ((I-1 : ℝ) : ℂ)) (x : SimpleClasses G.V) :
    ψ (simpleBasis G.V x) = (G.d x : ℂ) := by
  let v (y : SimpleClasses G.V) := ψ (simpleBasis G.V y)
  have unit : v G.unit = 1 := by
    have u : simpleBasis G.V G.unit = 1 := by rw [one_def,of_eq_simpleBasis]
    unfold v
    rw [u,map_one]
  have eq (y) : ∑ i, (fusionCoeff ℂ G.X y i : ℂ) * v i = ((I-1 : ℝ) : ℂ) * v y := by
    have t := congrFun (fusionMatrix_map_mulVec_ringHom ℂ ψ G.X) y
    rw [h] at t
    simpa only [Matrix.mulVec,dotProduct,Matrix.map_apply,fusionMatrix_apply,Pi.smul_apply,
      smul_eq_mul] using t
  have re (y) : (v y).re = G.d y := by
    apply G.unique (fun i => (v i).re) (by simp [unit])
    intro z
    simpa using congrArg Complex.re (eq z)
  have both : (v x).re + (v x).im = G.d x := by
    apply G.unique (fun i => (v i).re + (v i).im) (by simp [unit])
    intro z
    simpa [mul_add,sum_add_distrib] using congrArg (fun w : ℂ => w.re+w.im) (eq z)
  change v x = _
  apply Complex.ext
  · exact re x
  · rw [Complex.ofReal_im]
    linarith [re x]

theorem normalized_simple (h : G.Normalized) (i : SimpleClasses G.V) :
    leftDim i.repr = (G.d i : ℂ) • 𝟙 (𝟙_ G.V) := by
  have e : leftDimChar ℂ G.V (simpleBasis G.V G.X) = ((I-1 : ℝ) : ℂ) := by
    apply smul_left_injective ℂ (id_ne_zero (𝟙_ G.V))
    dsimp only
    rw [simpleBasis_apply,leftDimChar_of_smul_id]
    exact h
  rw [← G.character _ e,simpleBasis_apply,leftDimChar_of_smul_id]

end SpectralBounds.Arithmetic.Generator
