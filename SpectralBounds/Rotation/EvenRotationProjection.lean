module
public import SpectralBounds.Rotation.EvenRotationTransport
public import SpectralBounds.Rotation.EvenRotationFaithful
public import SpectralBounds.EvenPart.ShadeScalars

/-! The even summand of the ambient two-strand object is the range of the
even unit idempotent on either side. Tensoring these projections is the
same as imposing the even shade once. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Spectral.EvenCorner
open CategoryTheory MonoidalCategory TauCeti
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open SpectralBounds.Arithmetic.Rotation



variable {J : Type} {T : Triangle.Cups J} {u : ℝ} (W : ShadedTower T u)

theorem shade_idempotent (b : Bool) : W.shade b ≫ W.shade b = W.shade b := by
  rw [RootPair.shade,Category.assoc,← Category.assoc (W.inc b),W.retract,Category.id_comp]

abbrev Pair := T.U ⊗ T.U

def collapsePair (b : Bool) : Pair (T:=T) ⟶ FirstSplit.power T (W.seed b) 2 :=
  (λ_ _).inv ≫ W.ret b ▷ (T.U ⊗ T.U) ≫ (α_ (W.seed b) T.U T.U).inv

def includePair (b : Bool) : FirstSplit.power T (W.seed b) 2 ⟶ Pair (T:=T) :=
  (α_ (W.seed b) T.U T.U).hom ≫ W.inc b ▷ (T.U ⊗ T.U) ≫ (λ_ _).hom

@[simp] theorem include_collapse (b : Bool) : includePair W b ≫ collapsePair W b = 𝟙 _ := by
  unfold includePair collapsePair Pair
  erw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,W.retract,
    id_whiskerRight,Category.id_comp,Iso.hom_inv_id]

theorem collapse_include (b : Bool) :
    collapsePair W b ≫ includePair W b = lscalar (W.shade b) (Pair (T:=T)) := by
  unfold collapsePair includePair lscalar Pair RootPair.shade
  erw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,← comp_whiskerRight_assoc]

theorem lscalar_resolve : lscalar (W.shade true) (Pair (T:=T)) +
    lscalar (W.shade false) (Pair (T:=T)) = 𝟙 _ := by
  unfold lscalar
  rw [← Preadditive.comp_add,← Preadditive.add_comp,← MonoidalPreadditive.add_whiskerRight,
    W.partition,id_whiskerRight,Category.id_comp,Iso.inv_hom_id]

theorem rscalar_true_eq : rscalar (W.shade true) (Pair (T:=T)) =
    lscalar (W.shade true) (Pair (T:=T)) := by
  let q := W.shade true
  have plus :
      (FirstSplit.power T (W.seed true) 2) ◁ q = 𝟙 _ := right_even_power W true 1
  have minus :
      (FirstSplit.power T (W.seed false) 2) ◁ q = 0 := by
    let X := FirstSplit.power T (W.seed false) 2
    have hx := right_even_power W false 1
    have h := congrArg (fun f => X ◁ f) W.partition
    erw [MonoidalPreadditive.whiskerLeft_add,hx,whiskerLeft_id,add_eq_right] at h
    exact h
  have resolve := lscalar_resolve W
  rw [← collapse_include W true,← collapse_include W false] at resolve
  unfold q at plus minus
  conv_lhs => rw [← Category.id_comp (rscalar q _),← resolve,Preadditive.add_comp]
  rw [Category.assoc,Category.assoc,← rscalar_comm,← rscalar_comm]
  simp only [rscalar,q,plus,minus,Category.assoc,Category.id_comp,Iso.inv_hom_id_assoc,
    Limits.zero_comp,Limits.comp_zero,add_zero]
  rw [collapse_include]

variable {d : ℝ}
variable (F : TLCat ℂ (d : ℂ) ⥤ T.S.C) [F.Monoidal]
variable (strandIso : F.obj (TLCat.of 1) ≅ T.U)

def ambientPairIso : F.obj (TLCat.of 2) ≅ Pair (T:=T) :=
  (Functor.Monoidal.μIso F (TLCat.of 1) (TLCat.of 1)).symm ≪≫ tensorIso strandIso strandIso

def evenProjection : F.obj (TLCat.of 2) ⟶ (EvenCorner.power W 1).obj :=
  (ambientPairIso F strandIso).hom ≫ collapsePair W true

def evenInclusion : (EvenCorner.power W 1).obj ⟶ F.obj (TLCat.of 2) :=
  includePair W true ≫ (ambientPairIso F strandIso).inv

theorem evenProjection_range :
    evenProjection W F strandIso ≫ evenInclusion W F strandIso =
      lscalar (W.shade true) (F.obj (TLCat.of 2)) := by
  unfold evenProjection evenInclusion
  have h := congrArg (fun g => g ≫ (ambientPairIso F strandIso).inv)
    (lscalar_comm (W.shade true) _ (ambientPairIso F strandIso).hom)
  erw [Category.assoc,Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id] at h
  erw [Category.assoc,← Category.assoc (collapsePair W true),collapse_include]
  exact (Category.assoc _ _ _).symm.trans h.symm

include strandIso in
theorem ambientPair_balanced :
    rscalar (W.shade true) (F.obj (TLCat.of 2)) = lscalar (W.shade true) (F.obj (TLCat.of 2)) := by
  apply (cancel_mono (ambientPairIso F strandIso).hom).mp
  rw [rscalar_comm,lscalar_comm,rscalar_true_eq]

variable [F.Linear ℂ] [F.Additive]

/-- Evaluating a disk in the even corner is faithful. Closing with any other
disk gives a scalar on the tensor unit and hence on the nonzero even unit. -/
theorem evenProjection_disk_injective (hd : 2 ≤ d) (n : ℕ) :
    Function.Injective (diskLinear W F (EvenCorner.power W 1) (evenProjection W F strandIso) (n+1)) := by
  let Q := EvenCorner.power W 1
  let p := evenProjection W F strandIso
  let i := evenInclusion W F strandIso
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  change readDisk W F Q p f = 0 at hf
  unfold readDisk at hf
  have h := ret_projectDisk W Q (n+1) (liftDisk F f ≫ tensorPowMap p (n+1))
  rw [hf] at h
  change W.ret true ≫ 0 = _ at h
  rw [Limits.comp_zero] at h
  have hh := congrArg (fun g => g ≫ powInc W Q (n+1) ≫ tensorPowMap i (n+1)) h.symm
  erw [Limits.zero_comp,Category.assoc,← Category.assoc (powRet W Q (n+1)),powRet_inc,
    Category.id_comp,Category.assoc,← tensorPowMap_comp] at hh
  change liftDisk F f ≫ tensorPowMap (evenProjection W F strandIso ≫ evenInclusion W F strandIso) (n+1) = 0 at hh
  erw [evenProjection_range W F strandIso,
    pow_lscalar _ _ (shade_idempotent W true) (ambientPair_balanced W F strandIso)] at hh
  rw [← lscalar_comm,lscalar_unit] at hh
  have hh := congrArg (fun g => W.inc true ≫ g) hh
  have inc_q : W.inc true ≫ W.shade true = W.inc true := by
    rw [RootPair.shade,← Category.assoc,W.retract,Category.id_comp]
  erw [← Category.assoc (W.inc true),inc_q,Limits.comp_zero] at hh
  have mapped : W.inc true ≫ ε F ≫ F.map f = 0 := by
    apply (cancel_mono ((F.mapIso (Diagram.power_iso TwoStrands (n+1))) ≪≫
      F.mapTensorPowIso TwoStrands (n+1)).hom).mp
    simpa only [Iso.trans_hom,Functor.mapIso_hom,Category.assoc,Limits.zero_comp,
      liftDisk,Functor.map_comp] using hh
  let K := eqToIso (TLCat.ext (R:=ℂ) (δ:=(d:ℂ)) (two_mul (n+1)))
  have closed (g : TLCat.of (2*(n+1)) ⟶ (TLCat.of 0 : TLCat ℂ (d:ℂ))) : f ≫ g = 0 := by
    have k := congrArg (fun t => t ≫ F.map g ≫ η F ≫ W.ret true) mapped
    simp only [Category.assoc,Limits.zero_comp] at k
    erw [← Functor.map_comp_assoc,TLCat.end_zero_eq_smul_id (f ≫ g),Functor.map_smul,F.map_id (TLCat.of 0),
      Linear.smul_comp,Linear.comp_smul,Category.id_comp,Functor.Monoidal.ε_η_assoc,Linear.comp_smul,W.retract] at k
    rw [TLCat.end_zero_eq_smul_id (f ≫ g),(smul_eq_zero.mp k).resolve_right
      (by let := W.simpleSeed true; exact id_ne_zero _),zero_smul]
  have hf := Diagram.disk_faithful hd (n+1) (f ≫ K.hom) (fun g => by rw [Category.assoc]; exact closed _)
  have hr := congrArg (fun z => z ≫ K.inv) hf
  simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id,Limits.zero_comp] using hr

end SpectralBounds.Spectral.EvenCorner
