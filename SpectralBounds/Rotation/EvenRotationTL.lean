module
public import SpectralBounds.Rotation.EvenRotationFunctor

/-! In the linear Temperley–Lieb category the Frobenius–Schur rotation of the
two-strand object moves exactly two boundary points. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Arithmetic.Rotation.Diagram
open CategoryTheory MonoidalCategory TauCeti TLCat

variable {R : Type} [CommRing R] {δ : R}

theorem power_count (x : TLCat R δ) (n : ℕ) : (tensorPow x n).as = x.as*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tensorPow_succ,tensorObj_as,ih,Nat.mul_succ,Nat.add_comm]

def power_iso (x : TLCat R δ) (n : ℕ) :
    of (x.as*n) ≅ tensorPow x n :=
  eqToIso (TLCat.ext (power_count x n).symm)

theorem tensorPowSucc_hom (x : TLCat R δ) (n : ℕ) :
    (tensorPowSuccIso x n).hom = eqToHom (TLCat.ext (by
      simp only [tensorObj_as,power_count]
      exact Nat.add_comm _ _)) := by
  induction n with
  | zero =>
    rw [tensorPowSuccIso_zero_hom,TLCat.leftUnitor_hom,TLCat.rightUnitor_inv,eqToHom_trans]
  | succ n ih =>
    rw [tensorPowSuccIso_succ_hom,TLCat.associator_hom,ih,
      whiskerLeft_eqToHom,eqToHom_trans]

theorem two_cast {m : ℕ} {Y : TLCat R δ} (h : Y.as = m)
    (f : (of 0 : TLCat R δ) ⟶ of (m+2)) :
    pivotalRotate (X := of 2) (Y := Y) (f ≫ eqToHom (TLCat.ext (by simp [h]; omega))) =
      rotateHom 0 (m+2) (rotateHom 0 (m+2) f) ≫ eqToHom (TLCat.ext (by simp [h])) := by
  have e : Y = of m := TLCat.ext h
  subst Y
  exact (two f).trans (Category.comp_id _).symm

theorem rotate_power_two (n : ℕ) (f : (of 0 : TLCat R δ) ⟶ of (2*(n+1))) :
    frobeniusSchurRotate (of 2) n (f ≫ (power_iso (of 2) (n+1)).hom) =
      rotateHom 0 (2*(n+1)) (rotateHom 0 (2*(n+1)) f) ≫ (power_iso (of 2) (n+1)).hom := by
  rw [frobeniusSchurRotate_def,tensorPowSucc_hom]
  unfold power_iso
  rw [eqToIso.hom,two_cast (power_count (of 2) n),Category.assoc,eqToHom_trans]
  rfl

end SpectralBounds.Arithmetic.Rotation.Diagram
