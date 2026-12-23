module
public import SpectralBounds.EvenPart.EvenPivotal
public import SpectralBounds.Rotation.EvenRotationFunctor

/-! Projecting into the even corner commutes with rotation. In the zeroth
power this projection is the retraction onto the even tensor-unit summand. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Spectral.EvenCorner
open CategoryTheory MonoidalCategory TauCeti ObjectProperty
open CategoryTheory.Functor.LaxMonoidal
open SpectralBounds.Arithmetic.Rotation

variable {J : Type} {T : Triangle.Cups J} {u : ℝ} (W : ShadedTower T u)
variable (Q : Corner W)

def powRet : (n : ℕ) → tensorPow Q.obj n ⟶ (tensorPow Q n).obj
  | 0 => W.ret true
  | n+1 => Q.obj ◁ powRet n

def powInc : (n : ℕ) → (tensorPow Q n).obj ⟶ tensorPow Q.obj n
  | 0 => W.inc true
  | n+1 => Q.obj ◁ powInc n

@[simp] theorem powInc_ret (n : ℕ) : powInc W Q n ≫ powRet W Q n = 𝟙 _ := by
  induction n with
  | zero => exact W.retract true
  | succ n ih => erw [powInc,powRet,← whiskerLeft_comp,ih,whiskerLeft_id]
                 rfl

@[simp] theorem powRet_inc (n : ℕ) : powRet W Q (n+1) ≫ powInc W Q (n+1) = 𝟙 _ := by
  induction n with
  | zero => erw [powRet,powInc,← whiskerLeft_comp,powRet,powInc]
            exact Q.property.2
  | succ n ih => erw [powInc,powRet,← whiskerLeft_comp,ih,whiskerLeft_id]

theorem powRet_append (n : ℕ) :
    (tensorPowSuccIso Q.obj n).hom ≫ powRet W Q (n+1) =
      powRet W Q n ▷ Q.obj ≫ (tensorPowSuccIso Q n).hom.hom := by
  induction n with
  | zero =>
    rw [tensorPowSuccIso_zero_hom,tensorPowSuccIso_zero_hom,powRet,powRet]
    simp only [ObjectProperty.FullSubcategory.comp_hom,leftUnitor_hom,rightUnitor_inv]
    erw [Category.assoc,powRet,Category.assoc,
      ← comp_whiskerRight_assoc,← RootPair.shade,Q.property.1,Category.id_comp]
    rfl
  | succ n ih =>
    rw [tensorPowSuccIso_succ_hom,tensorPowSuccIso_succ_hom,powRet,powRet]
    simp only [ObjectProperty.FullSubcategory.comp_hom,associator_hom,whiskerLeft_hom]
    erw [Category.assoc,associator_naturality_middle_assoc]
    have h := congrArg (fun f => (α_ Q.obj (tensorPow Q.obj n) Q.obj).hom ≫ Q.obj ◁ f) ih
    erw [powRet,whiskerLeft_comp,whiskerLeft_comp] at h
    exact h

def projectDisk (n : ℕ) (f : 𝟙_ T.S.C ⟶ tensorPow Q.obj n) :
    𝟙_ (Corner W) ⟶ tensorPow Q n :=
  ObjectProperty.homMk (W.inc true ≫ f ≫ powRet W Q n)

theorem ret_projectDisk (n : ℕ) (f : 𝟙_ T.S.C ⟶ tensorPow Q.obj n) :
    W.ret true ≫ (projectDisk W Q n f).hom = f ≫ powRet W Q n := by
  change W.ret true ≫ W.inc true ≫ f ≫ powRet W Q n = _
  rw [← Category.assoc (W.ret true),← RootPair.shade]
  exact shade_comp W (tensorPow Q n).property.1 _

theorem rotate_projectDisk (n : ℕ) (f : 𝟙_ T.S.C ⟶ tensorPow Q.obj (n+1)) :
    frobeniusSchurRotate Q n (projectDisk W Q (n+1) f) =
      projectDisk W Q (n+1) (frobeniusSchurRotate Q.obj n f) := by
  apply ObjectProperty.hom_ext (support W)
  have : Epi (W.ret true) := epi_of_epi_fac (W.retract true)
  apply (cancel_epi (W.ret true)).mp
  erw [frobeniusSchurRotate_def,frobeniusSchurRotate_def,
    ObjectProperty.FullSubcategory.comp_hom,← Category.assoc,pivotalRotate_hom,
    ret_projectDisk,ret_projectDisk,powRet,pivotalRotate_comp_whiskerLeft,Category.assoc]
  exact congrArg (pivotalRotate f ≫ ·) (powRet_append W Q n).symm |>.trans
    (Category.assoc _ _ _).symm

end SpectralBounds.Spectral.EvenCorner
