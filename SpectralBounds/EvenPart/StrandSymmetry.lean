module
public import SpectralBounds.EvenPart.ShadeScalars
public import SpectralBounds.Diagrams.CupRelations
public import SpectralBounds.EvenPart.EvenRigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-! A symmetric pairing on the generating strand. Retain the given pairing
on one source shade and use its pivotal transpose on the other. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.EvenCorner
open CategoryTheory MonoidalCategory TauCeti ExactPairing
open SpectralBounds.Arithmetic.Rotation

variable {J : Type} {T : Triangle.Cups J} {u : ℝ} (W : ShadedTower T u)

theorem shade_sum (X : T.S.C) :
    lscalar (W.shade true) X + lscalar (W.shade false) X = 𝟙 X := by
  unfold lscalar
  rw [← Preadditive.comp_add,← Preadditive.add_comp,← MonoidalPreadditive.add_whiskerRight,
    W.partition,id_whiskerRight,Category.id_comp,Iso.inv_hom_id]

theorem shade_orthogonal (X : T.S.C) (b : Bool) :
    lscalar (W.shade b) X ≫ lscalar (W.shade (!b)) X = 0 := by
  have h : lscalar (W.shade b) X + lscalar (W.shade (!b)) X = 𝟙 X := by
    cases b
    · exact (add_comm _ _).trans (shade_sum W X)
    · exact shade_sum W X
  have e := congrArg (lscalar (W.shade b) X ≫ ·) h
  rwa [Preadditive.comp_add, lscalar_idempotent _ (W.idem b), Category.comp_id,
    add_eq_left] at e

theorem source_target (b : Bool) :
    lscalar (W.shade b) T.U ≫ rscalar (W.shade (!b)) T.U = lscalar (W.shade b) T.U := by
  have hs := right_strand W (W.seed b) (seed_whisker_shade W b)
  have e : rscalar (W.shade (!b)) (W.seed b ⊗ T.U) = 𝟙 _ := by
    rw [rscalar,hs,Category.id_comp,Iso.inv_hom_id]
  have a := rscalar_comm (W.shade (!b)) _ (W.inc b ▷ T.U ≫ (λ_ T.U).hom)
  rw [e,Category.id_comp,Category.assoc] at a
  rw [lscalar,RootPair.shade,comp_whiskerRight]
  simp only [Category.assoc,← a]

theorem left_right_strand :
    rscalar (W.shade true) T.U = lscalar (W.shade false) T.U := by
  have hs := source_target W true
  simp only [Bool.not_true] at hs
  have hh : rscalar (W.shade true) T.U + rscalar (W.shade false) T.U = 𝟙 _ := by
    unfold rscalar
    rw [← Preadditive.comp_add,← Preadditive.add_comp,← MonoidalPreadditive.whiskerLeft_add,
      W.partition,whiskerLeft_id,Category.id_comp,Iso.inv_hom_id]
  have hz := congrArg (lscalar (W.shade true) T.U ≫ ·) hh
  rw [Preadditive.comp_add,hs,Category.comp_id,add_eq_right] at hz
  conv_lhs => rw [← Category.id_comp (rscalar _ _),← shade_sum W T.U,Preadditive.add_comp]
  rw [hz,zero_add]
  exact source_target W false

theorem left_mate :
    (lscalar (W.shade true) T.U)ᘁ = rscalar (W.shade true) T.Uᘁ := by
  apply rightHom_ext (X := T.U)
  rw [rightAdjointMate_comp_evaluation,rscalar_middle]

def flip (f : T.U ⟶ T.Uᘁ) := (pivotalIsoApp T.U).hom ≫ fᘁ

theorem flip_flip (f : T.U ⟶ T.Uᘁ) : flip (T:=T) (flip (T:=T) f) = f := by
  unfold flip
  rw [comp_rightAdjointMate,← Category.assoc,← pivotalIsoApp_hom_naturality,
    ← pivotalIsoApp_rightDual_inv,Category.assoc,Iso.hom_inv_id,Category.comp_id]

def splice {X Y : T.S.C} (f g : X ⟶ Y) :=
  (lscalar (W.shade true) X ≫ f) + (lscalar (W.shade false) X ≫ g)

theorem splice_comp {X Y : T.S.C} (f g : X ≅ Y) :
    splice W f.hom g.hom ≫ splice W f.inv g.inv = 𝟙 X := by
  have hh := shade_orthogonal W X true
  have kk := shade_orthogonal W X false
  simp only [Bool.not_true,Bool.not_false] at hh kk
  unfold splice
  simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc]
  have swap {A B C : T.S.C} (b : Bool) (p : A ⟶ B) (q : B ⟶ C) :
      p ≫ lscalar (W.shade b) B ≫ q = lscalar (W.shade b) A ≫ p ≫ q := by
    rw [← Category.assoc,← lscalar_comm,Category.assoc]
  rw [swap true f.hom,swap false f.hom,swap true g.hom,swap false g.hom]
  simp only [← Category.assoc,hh,kk,lscalar_idempotent _ (W.idem _),
    Limits.zero_comp,add_zero,zero_add]
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id,shade_sum]

def symmetricDual : T.Uᘁ ≅ T.U where
  hom := splice W T.selfDual.hom (transposed T).inv
  inv := splice W T.selfDual.inv (transposed T).hom
  hom_inv_id := splice_comp W T.selfDual (transposed T).symm
  inv_hom_id := splice_comp W T.selfDual.symm (transposed T)

def symmetricCups : Triangle.Cups J := { T with selfDual := symmetricDual W }

theorem symmetric_inv :
    (symmetricDual W).inv = (lscalar (W.shade true) T.U ≫ T.selfDual.inv) +
      flip (T:=T) (lscalar (W.shade true) T.U ≫ T.selfDual.inv) := by
  unfold symmetricDual splice flip
  dsimp only
  rw [comp_rightAdjointMate, left_mate, ← Category.assoc]
  change _ = _ + ((transposed T).hom ≫ _)
  rw [← rscalar_comm, left_right_strand]

theorem strand_symmetry :
    (transposed (symmetricCups W)).inv = (symmetricCups W).selfDual.hom := by
  suffices e : transposed (symmetricCups W) = (symmetricCups W).selfDual.symm by rw [e]; rfl
  apply Iso.ext
  change flip (T:=T) (symmetricDual W).inv = (symmetricDual W).inv
  rw [symmetric_inv]
  have add (f g : T.U ⟶ T.Uᘁ) : flip (T:=T) (f+g) = flip (T:=T) f + flip (T:=T) g := by
    rw [flip,rightAdjointMate_add,Preadditive.comp_add]; rfl
  rw [add,flip_flip,add_comm]

/-- Only the self-duality changes. The underlying tower and the first
discrepancy are unaffected. -/
def symmetricTower : ShadedTower (symmetricCups W) u where
  seed := W.seed
  root := W.root
  roots := W.roots
  simpleSeed := W.simpleSeed
  strand_dim := W.strand_dim
  odd := W.odd

theorem symmetric_box (j : ℕ) : (symmetricTower W).box j = W.box j := by
  have h : FirstSplit.power (symmetricCups W) (W.seed true) j =
      FirstSplit.power T (W.seed true) j := by
    induction j with
    | zero => rfl
    | succ n ih => exact congrArg (fun X : T.S.C => X ⊗ T.U) ih
  change FirstSplit.rank T (FirstSplit.power (symmetricCups W) (W.seed true) j)
    (FirstSplit.power (symmetricCups W) (W.seed true) j) = _
  rw [h]
  rfl

theorem symmetric_first {s : ℕ} : (symmetricTower W).First s ↔ W.First s := by
  simp only [ShadedTower.First,symmetric_box]

def symmetricWords {s : ℕ} (V : ShadedWords T u s) :
    ShadedWords (symmetricCups V.toShadedTower) u s :=
  ⟨symmetricTower V.toShadedTower, (symmetric_first _).mpr V.first⟩

end SpectralBounds.Spectral.EvenCorner
