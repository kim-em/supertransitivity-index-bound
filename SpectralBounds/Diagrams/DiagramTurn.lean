module
public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal
public import TauCeti.Algebra.TemperleyLieb.Category.CornerDrag
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Basic

/-! Moving the leftmost tensor factor past the remaining factors
in the pivotal Temperley–Lieb category. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Rotation.Diagram
open CategoryTheory MonoidalCategory ExactPairing TauCeti TLCat
variable {R : Type} [CommRing R] {δ : R}

theorem cup_turn :
    pivotalRotate (X := (of 1 : TLCat R δ)) (Y := of 1) cup = cup := by
  have h := pivotalRotate_coevaluation (of 1 : TLCat R δ)
  rw [pivotalExactPairing_coevaluation,pivotalIsoApp_inv] at h
  change pivotalRotate (X := of 1) (Y := of 1) (η_ (of 1 : TLCat R δ) (of 1)) =
    η_ (of 1 : TLCat R δ) (of 1) ≫ (of 1) ◁ 𝟙 (of 1) at h
  erw [coevaluation_one,whiskerLeft_id,Category.comp_id] at h
  exact h

theorem left_cup :
    (of 0 : TLCat R δ) ◁ (cup : of 0 ⟶ of 2) = cup := by
  have h := leftUnitor_naturality (cup : (of 0 : TLCat R δ) ⟶ of 2)
  simpa only [TLCat.leftUnitor_hom,tensorUnit_eq,tensorObj_of,eqToHom_refl,
    Category.comp_id,Category.id_comp] using h

theorem right_cup :
    (cup : (of 0 : TLCat R δ) ⟶ of 2) ▷ of 0 = cup := by
  have h := rightUnitor_naturality (cup : (of 0 : TLCat R δ) ⟶ of 2)
  simpa only [TLCat.rightUnitor_hom,tensorUnit_eq,tensorObj_of,eqToHom_refl,
    Category.comp_id,Category.id_comp] using h

theorem one {m : ℕ} (f : (of 0 : TLCat R δ) ⟶ of (m+1)) :
    pivotalRotate (X := of 1) (Y := of m)
      (f ≫ eqToHom (TLCat.ext (by simp; omega))) = rotateHom 0 (m+1) f := by
  obtain ⟨g,rfl⟩ := (dragLeft (R := R) (δ := δ) 0 m).surjective f
  have e : rotateHom 0 (m+1) (dragLeft 0 m g) = dragRight 0 m g := by
    induction g using hom_induction with
    | zero => simp
    | add _ _ a b => simp [a,b]
    | smul _ _ h => simp [h]
    | basis x =>
      rw [dragLeft_diagBasis,rotateHom_diagBasis,dragRight_diagBasis]
      congr 1
      erw [PlanarMatching.cast_rotate_symm,Equiv.apply_symm_apply]
  rw [e,dragLeft_apply,dragRight_apply,right_cup,left_cup]
  simp only [TLCat.leftUnitor_inv,TLCat.rightUnitor_inv,tensorUnit_eq,tensorObj_of,
    Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp,Category.comp_id]
  erw [pivotalRotate_comp_whiskerLeft (X := of 1) (Y := of 1) cup g,cup_turn]

theorem single {m : ℕ} {Y : TLCat R δ} (h : Y.as = m)
    (f : (of 0 : TLCat R δ) ⟶ of (m+1)) :
    pivotalRotate (X := of 1) (Y := Y)
      (f ≫ eqToHom (TLCat.ext (by simp [h]; omega))) =
      rotateHom 0 (m+1) f ≫ eqToHom (TLCat.ext (by simp [h])) := by
  have e : Y = of m := TLCat.ext h
  subst Y
  exact (one f).trans (Category.comp_id _).symm

theorem two {m : ℕ} (f : (of 0 : TLCat R δ) ⟶ of (m+2)) :
    pivotalRotate (X := of 2) (Y := of m)
      (f ≫ eqToHom (TLCat.ext (by simp; omega))) =
      rotateHom 0 (m+2) (rotateHom 0 (m+2) f) := by
  erw [pivotalRotate_tensor (X := of 1) (X' := of 1), TLCat.associator_hom,
    Category.assoc,eqToHom_trans,single (Y := of 1 ⊗ of m) (m := m+1) (by simp; omega) f,
    TLCat.associator_hom,Category.assoc,eqToHom_trans,one,
    TLCat.associator_hom]
  exact Category.comp_id _

theorem drag_rotate {n m : ℕ} (f : (of (n+1) : TLCat R δ) ⟶ of m) :
    dragRight n m (rotateHom (n+1) m f) = rotateHom n (m+1) (dragRight n m f) := by
  induction f using hom_induction with
  | zero => simp
  | add _ _ a b => simp [a,b]
  | smul _ _ h => simp [h]
  | basis x =>
    rw [rotateHom_diagBasis,dragRight_diagBasis,dragRight_diagBasis,rotateHom_diagBasis,
      PlanarMatching.cast_rotate]
    rfl

/-- Move the lower boundary up along the right side. This keeps
the cyclic numbering used by the matching basis. -/
def flat (n m : ℕ) : ((of n : TLCat R δ) ⟶ of m) ≃ₗ[R] ((of 0 : TLCat R δ) ⟶ of (m+n)) :=
  match n with
  | 0 => LinearEquiv.refl _ _
  | n+1 => (dragRight n m).trans ((flat n (m+1)).trans
    (Linear.homCongr R (Iso.refl _) (eqToIso (TLCat.ext (by simp; omega)))))

theorem rot_cast {a b : ℕ} (e : a = b) (f : (of 0 : TLCat R δ) ⟶ of a) :
    Linear.homCongr R (Iso.refl _) (eqToIso (congrArg of e)) (rotateHom 0 a f) =
      rotateHom 0 b (Linear.homCongr R (Iso.refl _) (eqToIso (congrArg of e)) f) := by
  subst b
  simp [Linear.homCongr]

theorem flat_rotate {n m : ℕ} (f : (of n : TLCat R δ) ⟶ of m) :
    flat n m (rotateHom n m f) = rotateHom 0 (m+n) (flat n m f) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [flat,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.trans_apply,drag_rotate,ih]
    exact rot_cast (by omega) _

variable {m : ℕ}

abbrev Leg (δ : R) (m : ℕ) := (of 2 : TLCat R δ) ⟶ of m
abbrev Disk (δ : R) (m : ℕ) := (of 0 : TLCat R δ) ⟶ of (m+2)

def front (f : Leg δ m) : Disk δ m :=
  η_ (of 2 : TLCat R δ) (of 2) ≫ of 2 ◁ f ≫ eqToHom (TLCat.ext (by simp; omega))

def back (f : Leg δ m) : Disk δ m :=
  η_ (of 2 : TLCat R δ) (of 2) ≫ f ▷ of 2

theorem front_onto : Function.Surjective (front (δ := δ) (m := m)) := by
  intro x
  let E := tensorLeftHomEquiv (𝟙_ (TLCat R δ)) (of 2) (of 2) (of m)
  let i : (of 2 ⊗ of m : TLCat R δ) ≅ of (m+2) := eqToIso (TLCat.ext (by simp; omega))
  let f := E.symm (x ≫ i.inv)
  refine ⟨(ρ_ _).inv ≫ f,?_⟩
  unfold front
  rw [← Category.assoc]
  apply (cancel_mono i.inv).mp
  rw [Category.assoc]
  change _ ≫ i.hom ≫ i.inv = _
  rw [i.hom_inv_id,Category.comp_id]
  apply E.symm.injective
  change (tensorLeftHomEquiv _ _ _ _).symm _ = f
  erw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,Iso.hom_inv_id_assoc]

theorem pair_turn (f : Leg δ m) :
    rotateHom 0 (m+2) (rotateHom 0 (m+2) (front f)) = back f := by
  have t : pivotalRotate (X := of 2) (Y := of 2) (η_ (of 2 : TLCat R δ) (of 2)) =
      η_ (of 2 : TLCat R δ) (of 2) := by
    have h := pivotalRotate_coevaluation (of 2 : TLCat R δ)
    rw [pivotalExactPairing_coevaluation,pivotalIsoApp_inv] at h
    erw [whiskerLeft_id,Category.comp_id] at h
    exact h
  rw [← two,front,Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]
  erw [pivotalRotate_comp_whiskerLeft,t]
  rfl

end SpectralBounds.Arithmetic.Rotation.Diagram
