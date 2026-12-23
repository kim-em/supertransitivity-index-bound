module
public import SpectralBounds.SubfactorTheorems
public import SpectralBounds.Positivity.SimpleBlocks
public import SpectralBounds.Positivity.RowClosure
public import SpectralBounds.Positivity.RowSpace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! Reading a planar diagram from left to right. Opening a strip
at a vertical cut leaves the word ā p b, where p is the ordered list
of exposed legs. All matrices use ordinary simple multiplicity spaces. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.Triangle
open Matrix Finset
open scoped InnerProductSpace Classical
variable {ι : Type}

open CategoryTheory MonoidalCategory TauCeti

namespace Words
variable (S : Words ι) [DaggerCategory S.C] [DaggerMonoidalCategory S.C]
  {p q : List ι} {a b c : ι}

def turn (u : S.Row p a b) : S.word p ⋙ tensorLeft (S.left a) ⟶ tensorLeft (S.left b) :=
  (tensorLeftTensor _ _).inv ≫ (curriedTensor S.C).map (bendRow u)

omit [DaggerMonoidalCategory S.C] in
theorem turn_app (u : S.Row p a b) (Y : S.C) :
    (S.turn u).app Y = (α_ (S.left a) (S.bundle p) Y).inv ≫ bendRow u ▷ Y := by
  rw [turn,NatTrans.comp_app,tensorLeftTensor_inv_app]
  rfl

theorem append_dagger (p q : List ι) :
    dagger (S.appendIso p q).hom = (S.appendIso p q).inv := by
  induction p with
  | nil => exact dagger_leftUnitor_hom _
  | cons x r ih =>
    cases r with
    | nil =>
      cases q with
      | nil => exact dagger_rightUnitor_hom _
      | cons => exact dagger_id _
    | cons y t =>
      change dagger ((α_ (S.obj x) (S.bundle (y :: t)) (S.bundle q)).hom ≫
        S.obj x ◁ (S.appendIso (y :: t) q).hom) =
        S.obj x ◁ (S.appendIso (y :: t) q).inv ≫ (α_ _ _ _).inv
      rw [dagger_comp,dagger_associator_hom,dagger_whiskerLeft,ih]

theorem turn_stack (u : S.Row p a b) (v : S.Row q b c) (Y : S.C) :
    S.left a ◁ (S.join p q).hom.app Y ≫ (S.turn (S.stack u v)).app Y =
      (S.turn u).app ((S.word q).obj Y) ≫ (S.turn v).app Y := by
  have H (X : S.C) : (S.join p q).hom.app X =
      (α_ (S.bundle p) (S.bundle q) X).inv ≫ (S.appendIso p q).hom ▷ X := by
    simp [join]
  simp only [turn_app,stack,H,word,tensorLeft,curriedTensor_obj_map,curriedTensor_obj_obj,bend_stack u v _ (S.append_dagger p q)]
  simp only [left,whiskerLeft_comp,comp_whiskerRight,Category.assoc]
  rw [associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,← whiskerLeft_comp,
    Iso.hom_inv_id,whiskerLeft_id,id_whiskerRight,Category.id_comp]
  monoidal

end Words

namespace Strips
variable (S : Strips ι)
variable {p q r : List ι} {a b c x y z : ι}

theorem cup (A : S.C) :
    dagger (@ExactPairing.evaluation S.C _ _ Aᘁ A (pivotalExactPairing A)) = η_ A Aᘁ := by
  let := pivotalExactPairing A
  have h : ε_ Aᘁ A = dagger (η_ A Aᘁ) := by
    apply (tensorRightHomEquiv A Aᘁ A (𝟙_ S.C)).injective
    have t := congrArg dagger (ExactPairing.evaluation_coevaluation A Aᘁ)
    simp only [dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,dagger_associator_hom,
      dagger_leftUnitor_hom,dagger_rightUnitor_inv,S.cap,Category.assoc] at t
    simp [tensorRightHomEquiv,t]
  rw [h,dagger_dagger]

theorem turn_one {a b p : ι} (f : S.obj a ⊗ S.left b ⟶ S.obj p) (Y : S.C) :
    (S.turn (a := a) (b := b) (p := [p]) (rightBend _ _ (S.obj b) f)).app Y =
      (α_ (S.left a) (S.obj p) Y).inv ≫ leftBend (S.obj a) _ _ (dagger f) ▷ Y := by
  rw [S.turn_app]
  exact congrArg (fun g => (α_ (S.left a) (S.obj p) Y).inv ≫ g ▷ Y) (bend_one (S.cap _) f)

def mat {X Y : S.C} : (X ⟶ Y) ≃ₗ[ℂ] Mat (S.mult X) (S.mult Y) :=
  S.blocks (S.orthonormal S.positive)

theorem adjoint {X Y : S.C} (f : X ⟶ Y) (t : ι) : S.mat (dagger f) t = (S.mat f t)ᴴ :=
  S.block_adjoint _ (S.orthonormal_dual S.positive) f t

theorem comp {X Y Z : S.C} (f : X ⟶ Y) (g : Y ⟶ Z) (t : ι) :
    S.mat (f ≫ g) t = S.mat f t * S.mat g t :=
  S.block_comp (S.orthonormal S.positive) f g t

theorem trace {X : S.C} (f : X ⟶ X) : tr S.d (S.mat f) = S.scalar (leftTrace f) :=
  S.block_trace (S.orthonormal S.positive) S.size f

abbrev N (S : Strips ι) (a b : ι) := S.mult (S.left a ⊗ S.obj b)

def crossing (u : S.Row p a b) (v : S.Row p x y) :
    S.left a ⊗ S.obj x ⟶ S.left b ⊗ S.obj y :=
  S.left a ◁ v ≫ (S.turn u).app (S.obj y)

def bend (u : S.Row p a b) (v : S.Row p x y) : Mat (S.N a x) (S.N b y) :=
  S.mat (S.crossing u v)

theorem stack_crossing (u : S.Row p a b) (v : S.Row p x y)
    (w : S.Row q b c) (f : S.Row q y z) :
    S.crossing (S.stack u w) (S.stack v f) = S.crossing u v ≫ S.crossing w f := by
  have e : S.left a ◁ (S.word p).map f ≫ (S.turn u).app ((S.word q).obj (S.obj z)) =
      (S.turn u).app (S.obj y) ≫ S.left b ◁ f := (S.turn u).naturality f
  simp only [crossing,show S.stack v f = v ≫ (S.word p).map f ≫ (S.join p q).hom.app (S.obj z) from rfl,whiskerLeft_comp,Category.assoc]
  rw [S.turn_stack,← Category.assoc (S.left a ◁ (S.word p).map f),e,Category.assoc]

theorem compose (u : S.Row p a b) (v : S.Row p x y)
    (w : S.Row q b c) (f : S.Row q y z) (t : ι) :
    S.bend (S.stack u w) (S.stack v f) t = S.bend u v t * S.bend w f t := by
  rw [bend,S.stack_crossing,S.comp]
  rfl

def state (u : S.Row p a a) : RowSpace ι :=
  S.pack (S.orthonormal S.positive) (p := p) (vector u)

theorem orth (h : p ≠ q) (u : S.Row p a a) (v : S.Row q b b) :
    ⟪S.state u,S.state v⟫_ℂ = 0 :=
  S.pack_orth _ h _ _

theorem close (u : S.Row p a a) (v : S.Row p x x) :
    ⟪S.state u,S.state v⟫_ℂ = tr S.d (S.bend u v) := by
  rw [bend,S.trace,crossing,← leftTrace_leftPartialTrace,
    leftPartialTrace_whiskerLeft_comp,S.turn_app,close_turn (S.cap _) (S.cup _),
    S.balance,vector_pair,← leftTrace_unit (vector v ≫ _),← S.trace,state,state,S.pack_inner]
  exact congrArg (tr S.d) (funext fun z => by rw [S.comp,S.adjoint]; rfl)

theorem triangle (u : S.Row p a b) (v : S.Row p x y)
    (w : S.Row q b c) (f : S.Row q y z) (m : S.Row r c a) (n : S.Row r z x) :
    ⟪S.state (S.stack (S.stack u w) m),S.state (S.stack (S.stack v f) n)⟫_ℂ =
      tr S.d (fun t => S.bend u v t * S.bend w f t * S.bend m n t) := by
  rw [S.close]
  exact congrArg (tr S.d) (funext fun t => by rw [S.compose,S.compose])

end Strips
end SpectralBounds.Spectral.Triangle
