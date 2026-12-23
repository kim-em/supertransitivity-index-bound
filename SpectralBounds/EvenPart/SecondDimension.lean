module
public import SpectralBounds.EvenPart.SecondCorner
public import SpectralBounds.EvenPart.EvenPivotal
public import SpectralBounds.EvenPart.PositivePivotalDim

/-! The ambient trace identifies the pivotal and Frobenius–Perron dimensions
in the even corner, including the simple summand of the strand pair. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti Real
variable {ι : Type} {T : Triangle.Cups ι} {u : ℝ} (W : ShadedTower T u)

namespace EvenCorner

instance simpleUnit : Simple (𝟙_ (Corner W)) := simpleRoot W

theorem simple_dimension (p : SimpleClasses (Corner W)) :
    ∃ d : ℝ, 0 < d ∧ leftDim p.repr = (d : ℂ) • 𝟙 _ := by
  let : Simple p.repr.obj := (simple_iff W p.repr).mp inferInstance
  let j := T.S.label.symm (SimpleClasses.classOf p.repr.obj)
  let e : T.S.obj j ≅ p.repr.obj := by
    change (T.S.label (T.S.label.symm (SimpleClasses.classOf p.repr.obj))).repr ≅ _
    rw [Equiv.apply_symm_apply]
    exact SimpleClasses.classOfReprIso _
  refine ⟨T.S.d j,T.S.pos j,?_⟩
  rw [← leftTrace_id,leftTrace_scalar W]
  change T.S.scalar (leftTrace (𝟙 p.repr.obj)) • 𝟙 _ = _
  rw [leftTrace_id,← leftDim_congr e,← leftTrace_id,T.S.size]

theorem leftDim_frobeniusPerronDim [Finite ι] (X : Corner W) :
    leftDim X = (frobeniusPerronDim ℂ X : ℂ) • 𝟙 _ :=
  leftDim_eq_frobeniusPerronDim (fun x =>
    let ⟨d,hd,h⟩ := simple_dimension W x
    ⟨d,hd.le,h⟩) X

end EvenCorner

namespace SecondSimple

theorem leftDim_corner {I : ℝ} (hi : 0 ≤ I) (h : 2*cosh u = √I) :
    leftDim (corner W) = ((I-1 : ℝ) : ℂ) • 𝟙 _ := by
  rw [← leftTrace_id,EvenCorner.leftTrace_scalar W]
  change T.S.scalar (leftTrace (𝟙 (obj W))) • 𝟙 _ = _
  rw [leftTrace_id,dimension_index W hi h]

theorem fpdim [Finite ι] {I : ℝ} (hi : 0 ≤ I) (h : 2*cosh u = √I) :
    frobeniusPerronDim ℂ (corner W) = I-1 := by
  apply Complex.ofReal_injective
  apply smul_left_injective ℂ (id_ne_zero (𝟙_ (EvenCorner.Corner W)))
  change (frobeniusPerronDim ℂ (corner W) : ℂ) • 𝟙 _ = ((I-1 : ℝ) : ℂ) • 𝟙 _
  exact (EvenCorner.leftDim_frobeniusPerronDim W (corner W)).symm.trans (leftDim_corner W hi h)

end SecondSimple
end SpectralBounds.Spectral
