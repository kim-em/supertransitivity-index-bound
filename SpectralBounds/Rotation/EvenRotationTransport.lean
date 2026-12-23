module
public import SpectralBounds.Rotation.EvenRotationCorner
public import SpectralBounds.Rotation.EvenRotationTL
public import SpectralBounds.EvenPart.EvenGenerator

/-! Even words inherit their cyclic rotation from the Temperley–Lieb category.
The tensor powers of a single projection into the corner intertwine rotation. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Arithmetic.Rotation
open CategoryTheory MonoidalCategory TauCeti TLCat
open CategoryTheory.Functor.LaxMonoidal
open Spectral EvenCorner

variable {J : Type} {T : Triangle.Cups J} {u : ℝ} (W : ShadedTower T u)
variable {loopValue : ℂ}
variable (F : TLCat ℂ loopValue ⥤ T.S.C) [F.Monoidal]
variable (Q : Corner W) (projectPair : F.obj (of 2) ⟶ Q.obj)

abbrev TwoStrands := (of 2 : TLCat ℂ loopValue)

def liftDisk {n : ℕ} (f : (of 0 : TLCat ℂ loopValue) ⟶ of (2*n)) :
    𝟙_ T.S.C ⟶ tensorPow (F.obj TwoStrands) n :=
  ε F ≫ F.map (f ≫ (Diagram.power_iso TwoStrands n).hom) ≫ (F.mapTensorPowIso TwoStrands n).hom

def readDisk {n : ℕ} (f : (of 0 : TLCat ℂ loopValue) ⟶ of (2*n)) :
    𝟙_ (Corner W) ⟶ tensorPow Q n :=
  projectDisk W Q n (liftDisk F f ≫ tensorPowMap projectPair n)

theorem readDisk_rotate (n : ℕ)
    (h : F.map (pivotalIsoApp TwoStrands).hom ≫ (F.mapRightDualIso (TwoStrands (loopValue := loopValue))ᘁ).hom =
      (pivotalIsoApp (F.obj TwoStrands)).hom ≫ ((F.mapRightDualIso TwoStrands).hom)ᘁ)
    (f : (of 0 : TLCat ℂ loopValue) ⟶ of (2*(n+1))) :
    frobeniusSchurRotate Q n (readDisk W F Q projectPair f) =
      readDisk W F Q projectPair (rotateHom _ _ (rotateHom _ _ f)) := by
  unfold readDisk liftDisk
  rw [rotate_projectDisk,frobeniusSchurRotate_comp_tensorPowMap,
    MonoidalInterpretation.rotatePow F TwoStrands h,Diagram.rotate_power_two]

variable [F.Linear ℂ] [F.Additive]

def diskLinear (n : ℕ) : ((of 0 : TLCat ℂ loopValue) ⟶ of (2*n)) →ₗ[ℂ]
    (𝟙_ (Corner W) ⟶ tensorPow Q n) where
  toFun := readDisk W F Q projectPair
  map_add' f g := by
    apply ObjectProperty.hom_ext (support W)
    change _ = (readDisk W F Q projectPair f).hom + (readDisk W F Q projectPair g).hom
    simp only [readDisk,projectDisk,ObjectProperty.homMk_hom,liftDisk,
      Preadditive.add_comp, F.map_add,Preadditive.comp_add]
    erw [Preadditive.comp_add]
  map_smul' a f := by
    apply ObjectProperty.hom_ext (support W)
    change _ = a • (readDisk W F Q projectPair f).hom
    simp only [readDisk,projectDisk,ObjectProperty.homMk_hom,liftDisk,
      Linear.smul_comp,Functor.map_smul,Linear.comp_smul]
    erw [Linear.comp_smul]

section Matching
open Real FirstSplit

variable {I : ℝ} {s : ℕ} [Finite J] (initial : W.First s) (hs : 2 ≤ s) (hi : 0 ≤ I)
  (index : 2*cosh u = √I)
  (generated : ∀ y : SimpleClasses T.S.C, ∃ n, simpleMultiplicities (tensorPow T.U n) y ≠ 0)

omit [Finite J] in
include initial in
theorem corner_rank {n : ℕ} (hn : n ≤ s) :
    Module.finrank ℂ (𝟙_ (Corner W) ⟶ tensorPow (EvenCorner.power W 1) n) = catalan n :=
  ((inclusion W).homLinearEquiv ℂ _ _).finrank_eq.trans
    ((Linear.homCongr ℂ (Iso.refl (W.seed true)) (powerIso W n)).finrank_eq.trans
      ((bendEquiv T (W.seed true) n n).finrank_eq.symm.trans (initial.1 n hn)))

theorem disk_rank (n : ℕ) :
    Module.finrank ℂ ((of 0 : TLCat ℂ loopValue) ⟶ of (2*n)) = catalan n :=
  finrank_hom_of_add_eq_two_mul (Nat.zero_add _)

include initial in
def diskEquiv {n : ℕ} (hn : n ≤ s)
    (projectPair : F.obj TwoStrands ⟶ (EvenCorner.power W 1).obj)
    (inj : Function.Injective (diskLinear W F (EvenCorner.power W 1) projectPair n)) :
    ((of 0 : TLCat ℂ loopValue) ⟶ of (2*n)) ≃ₗ[ℂ]
      (𝟙_ (Corner W) ⟶ tensorPow (EvenCorner.power W 1) n) :=
  LinearEquiv.ofBijective _ ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((disk_rank (loopValue := loopValue) n).trans (corner_rank W initial hn).symm)).mp inj⟩

/-- Use the matching basis on a disk directly, and transport it through the
identification of the two-strand object with the unit plus its simple complement. -/
def generatorMatching {n : ℕ} (hn : n+1 ≤ s)
    (projectPair : F.obj TwoStrands ⟶ (EvenCorner.power W 1).obj)
    (inj : Function.Injective (diskLinear W F (EvenCorner.power W 1) projectPair (n+1)))
    (h : F.map (pivotalIsoApp TwoStrands).hom ≫ (F.mapRightDualIso (TwoStrands (loopValue := loopValue))ᘁ).hom =
      (pivotalIsoApp (F.obj TwoStrands)).hom ≫ ((F.mapRightDualIso TwoStrands).hom)ᘁ) :
      MatchingBasis (generator W initial hs hi index generated) (n+1) := by
  let Q := EvenCorner.power W 1
  let e := pairIso W initial hs hi index generated
  let a := (TLCat.diagBasis (R:=ℂ) (δ:=loopValue) (of 0) (of (2*(n+1)))).reindex
    (PlanarMatching.cast (Nat.zero_add _))
  let b := a.map ((diskEquiv W F initial hn projectPair inj).trans
    (Linear.homCongr ℂ (Iso.refl _) (tensorPowMapIso e (n+1)).symm))
  have move (x : PlanarMatching (2*(n+1))) :
      frobeniusSchurRotate (pair (generator W initial hs hi index generated)) n (b x) =
        b (shift (n+1) x) := by
    simp only [b,Module.Basis.map_apply,LinearEquiv.trans_apply,Linear.homCongr_apply,Iso.refl_inv,
      Iso.symm_hom,tensorPowMapIso_inv,Category.id_comp]
    change frobeniusSchurRotate (pair (generator W initial hs hi index generated)) n
      (readDisk W F Q projectPair (a x) ≫ tensorPowMap e.inv (n+1)) =
      readDisk W F Q projectPair (a (shift (n+1) x)) ≫ tensorPowMap e.inv (n+1)
    rw [frobeniusSchurRotate_comp_tensorPowMap,readDisk_rotate W F Q projectPair n h]
    simp only [a,Module.Basis.reindex_apply,shift,Equiv.trans_apply,
      PlanarMatching.cast_symm,PlanarMatching.cast_rotate]
    erw [TLCat.rotateHom_diagBasis,TLCat.rotateHom_diagBasis]
  refine ⟨b,?_⟩
  ext x y
  change (LinearMap.toMatrix b b (frobeniusSchurEnd ℂ _ n)) x y = _
  erw [LinearMap.toMatrix_apply,congrFun (coe_frobeniusSchurEnd ℂ _ n),
    move,Module.Basis.repr_self]
  simp [turnMatrix,Matrix.one_apply,Finsupp.single_apply]

end Matching

end SpectralBounds.Arithmetic.Rotation
