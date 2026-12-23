module
public import SpectralBounds.Rotation.EvenRotationFunctor
public import SpectralBounds.Diagrams.CupRelations
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Monoidal

/-! A symmetric self-duality makes a Temperley–Lieb interpretation pivotal
on the strand pair. Pivotal compatibility is checked on the single strand
and then preserved under tensoring. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Arithmetic.Rotation.MonoidalInterpretation
open CategoryTheory MonoidalCategory TauCeti ExactPairing
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal PivotalCategory
open Spectral

section General
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [RigidCategory C] [RigidCategory D] [PivotalCategory C] [PivotalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

def PivotalAt (X : C) : Prop :=
  F.map (pivotalIsoApp X).hom ≫ (F.mapRightDualIso Xᘁ).hom =
    (pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ

theorem pivotalAt_double (X : C) :
    PivotalAt F X ↔ F.map (pivotalIsoApp X).hom ≫ (F.mapDoubleRightDualIso X).hom =
      (pivotalIsoApp (F.obj X)).hom := by
  rw [PivotalAt,Functor.mapDoubleRightDualIso_hom]
  constructor
  · intro h
    rw [← Category.assoc,h,Category.assoc,← comp_rightAdjointMate,Iso.inv_hom_id,rightAdjointMate_id,
      Category.comp_id]
  · intro h
    have e := congrArg (· ≫ ((F.mapRightDualIso X).hom)ᘁ) h
    simpa only [Category.assoc,← comp_rightAdjointMate,Iso.hom_inv_id,rightAdjointMate_id,Category.comp_id] using e

theorem pivotalAt_tensor {X Y : C} (hx : PivotalAt F X) (hy : PivotalAt F Y) :
    PivotalAt F (X ⊗ Y) := by
  rw [pivotalAt_double] at hx hy ⊢
  let a := Functor.whiskerRight (pivotalIso (C:=C)).hom F ≫ F.mapDoubleRightDualNatIso.hom
  let b := Functor.whiskerLeft F (pivotalIso (C:=D)).hom
  have ha := NatTrans.IsMonoidal.tensor (τ:=a) X Y
  have hb := NatTrans.IsMonoidal.tensor (τ:=b) X Y
  have a_eval (Z : C) : a.app Z =
      F.map (pivotalIsoApp Z).hom ≫ (F.mapDoubleRightDualIso Z).hom := by
    simp only [a,NatTrans.comp_app,Functor.whiskerRight_app,pivotalIso_hom_app,
      Functor.mapDoubleRightDualNatIso_hom_app]
    rfl
  have b_eval (Z : C) : b.app Z = (pivotalIsoApp (F.obj Z)).hom := by
    simp only [b,Functor.whiskerLeft_app,pivotalIso_hom_app]
    rfl
  have e : μ F X Y ≫ a.app (X ⊗ Y) = μ F X Y ≫ b.app (X ⊗ Y) := by
    simp only [comp_μ,id_μ] at ha hb
    erw [F.map_id,Category.comp_id] at ha
    erw [Functor.id_map,Category.id_comp] at hb
    erw [ha,hb,show a.app X = b.app X by rw [a_eval,b_eval,hx],
      show a.app Y = b.app Y by rw [a_eval,b_eval,hy]]
  have h := (cancel_epi (μ F X Y)).mp e
  erw [a_eval,b_eval] at h
  exact h

end General

variable {J : Type} (T : Triangle.Cups J)

@[instance_reducible] def strandPairing : ExactPairing T.U T.U := exactPairingCongrRight T.selfDual.symm

theorem strand_loop {d : ℂ} (loop : rightDim T.U = d • 𝟙 _)
    (hsym : (transposed T).inv = T.selfDual.hom) :
    letI := strandPairing T
    η_ T.U T.U ≫ ε_ T.U T.U = d • 𝟙 _ := by
  let := strandPairing T
  have hs : (transposed T).hom = T.selfDual.inv := by
    rw [← cancel_mono T.selfDual.hom,← hsym,Iso.hom_inv_id,hsym,Iso.inv_hom_id]
  change (η_ T.U T.Uᘁ ≫ T.U ◁ T.selfDual.hom) ≫ T.selfDual.inv ▷ T.U ≫ ε_ T.U T.Uᘁ = _
  rw [Category.assoc,← hs,← turn_cap,← whiskerLeft_comp_assoc,Iso.hom_inv_id,whiskerLeft_id,
    Category.id_comp,show η_ T.U T.Uᘁ ≫ ev T = rightDim T.U by simp [← rightTrace_id,rightTrace_def],
    loop]

variable {d : ℂ} (F : TLCat ℂ d ⥤ T.S.C) [F.Monoidal]
variable (e : F.obj (TLCat.of 1) ≅ T.U)

theorem strandComparison
    (hEval : letI := strandPairing T; SendsSelfDuality F T.U e) :
    (F.mapRightDualIso (TLCat.of 1)).hom = e.hom ≫ T.selfDual.inv ≫ e.homᘁ := by
  let X : TLCat ℂ d := TLCat.of 1
  let := strandPairing T
  have h : (F.mapRightDualIso X).hom ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
      μ F X X ≫ F.map (ε_ X X) ≫ η F := by
    exact Functor.mapRightDualIso_hom_whiskerRight_evaluation X
  apply ExactPairing.rightHom_ext (X := F.obj X)
  rw [h]
  have hh := congrArg (fun f => (e.hom ⊗ₘ e.hom) ≫ f) hEval.evaluation
  change (e.hom ⊗ₘ e.hom) ≫ (e.inv ⊗ₘ e.inv) ≫ μ F X X ≫ F.map (ε_ X X) ≫ η F =
    (e.hom ⊗ₘ e.hom) ≫ T.selfDual.inv ▷ T.U ≫ ε_ T.U T.Uᘁ at hh
  rw [tensorHom_comp_tensorHom_assoc,e.hom_inv_id,id_tensorHom_id,Category.id_comp] at hh
  rw [hh,tensorHom_def,comp_whiskerRight,comp_whiskerRight]
  simp only [Category.assoc]
  erw [rightAdjointMate_comp_evaluation,whisker_exchange_assoc]

theorem strandPivotal (hEval : letI := strandPairing T; SendsSelfDuality F T.U e)
    (hsym : (transposed T).inv = T.selfDual.hom) : PivotalAt F (TLCat.of 1) := by
  have hs : (transposed T).hom = T.selfDual.inv := by
    rw [← cancel_mono T.selfDual.hom,← hsym,Iso.hom_inv_id,hsym,Iso.inv_hom_id]
  change F.map (pivotalIsoApp (TLCat.of 1 : TLCat ℂ d)).hom ≫ (F.mapRightDualIso (TLCat.of 1)).hom = _
  rw [TLCat.pivotalIsoApp_hom,F.map_id,Category.id_comp,strandComparison T F e hEval,
    comp_rightAdjointMate,comp_rightAdjointMate]
  simp only [Category.assoc,← pivotalIsoApp_hom_naturality_assoc]
  have eq := hs
  simp only [transposed] at eq
  erw [← Category.assoc (pivotalIsoApp T.U).hom,eq]

theorem pairPivotal (hEval : letI := strandPairing T; SendsSelfDuality F T.U e)
    (hsym : (transposed T).inv = T.selfDual.hom) : PivotalAt F (TLCat.of 2) :=
  pivotalAt_tensor F (strandPivotal T F e hEval hsym) (strandPivotal T F e hEval hsym)

end SpectralBounds.Arithmetic.Rotation.MonoidalInterpretation
