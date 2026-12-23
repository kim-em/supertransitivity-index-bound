module
public import SpectralBounds.Diagrams.DiagramTurn
public import SpectralBounds.EvenPart.EvenBend

/-! Local tests for the action of pivotal rotation. Cut off the first
pair of boundary points. All the resulting rectangles are obtained
from one split inclusion by postcomposition with the diagram algebra. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Rotation.Diagram
open CategoryTheory MonoidalCategory TauCeti TauCeti.TemperleyLieb
variable {δ : ℂ} {m : ℕ} {I : ℝ} {G : Generator I}
  {Y : G.V}

def left (L : Disk δ m →ₗ[ℂ] (𝟙_ G.V ⟶ pair G ⊗ Y)) :
    Leg δ m →ₗ[ℂ] (𝟙_ G.V ⟶ pair G ⊗ Y) where
  toFun f := L (front f)
  map_add' f g := by simp [front,Preadditive.add_comp,Preadditive.comp_add]
  map_smul' r f := by simp [front,Linear.smul_comp,Linear.comp_smul]

def right (R : Disk δ m →ₗ[ℂ] (𝟙_ G.V ⟶ Y ⊗ pair G)) :
    Leg δ m →ₗ[ℂ] (𝟙_ G.V ⟶ Y ⊗ pair G) where
  toFun f := R (back f)
  map_add' f g := by simp [back,Preadditive.comp_add]
  map_smul' r f := by simp [back,Linear.comp_smul]

variable (L : Leg δ m →ₗ[ℂ] (𝟙_ G.V ⟶ pair G ⊗ Y))
  (R : Leg δ m →ₗ[ℂ] (𝟙_ G.V ⟶ Y ⊗ pair G))

def acts (d : TLAlg ℂ δ m) : Prop :=
  ∃ t : Y ⟶ Y, ∀ f, L (f ≫ d.asHom) = L f ≫ pair G ◁ t ∧
    R (f ≫ d.asHom) = R f ≫ t ▷ pair G

theorem acts_all (h : ∀ i, acts L R (TLAlg.e ℂ δ i)) (d : TLAlg ℂ δ m) :
    acts L R d := by
  obtain ⟨x,rfl⟩ := toTLAlg_surjective ℂ δ m d
  induction x using TemperleyLieb.induction with
  | e i => rw [toTLAlg_e]; exact h i
  | algebraMap r =>
    refine ⟨r • 𝟙 _,fun f => ?_⟩
    simp [Algebra.algebraMap_eq_smul_one,Linear.comp_smul]
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,fun f => ?_⟩
    simp [Preadditive.comp_add,(ha f).1,(ha f).2,(hb f).1,(hb f).2]
  | mul x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨b ≫ a,fun f => ?_⟩
    rw [map_mul,CategoryTheory.End.mul_asHom,← Category.assoc,(ha _).1,(ha _).2,
      (hb _).1,(hb _).2,Category.assoc,Category.assoc,whiskerLeft_comp,comp_whiskerRight]
    exact ⟨rfl,rfl⟩

open TLCat

def extend (n : ℕ) : (of n : TLCat ℂ δ) ⟶ of (n+2) :=
  (ρ_ (of n)).inv ≫ of n ◁ cup

theorem extend_split (h : δ ≠ 0) (n : ℕ) :
    ∃ p, extend (δ := δ) n ≫ p = 𝟙 _ := by
  refine ⟨of n ◁ (δ⁻¹ • cap) ≫ (ρ_ (of n)).hom,?_⟩
  unfold extend
  erw [Category.assoc,← whiskerLeft_comp_assoc,Linear.comp_smul,cup_comp_cap,
    inv_smul_smul₀ h,whiskerLeft_id]
  rw [Category.id_comp,Iso.inv_hom_id]

/-- Leave two through strands and add adjacent cups on the right. -/
def pad (n : ℕ) : Leg δ (n+1+(n+1)) :=
  match n with
  | 0 => 𝟙 _
  | n+1 => pad n ≫ extend _ ≫ eqToHom (TLCat.ext (by simp; omega))

theorem pad_split (h : δ ≠ 0) (n : ℕ) : ∃ p, pad (δ := δ) n ≫ p = 𝟙 _ := by
  induction n with
  | zero => exact ⟨𝟙 _,Category.id_comp _⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := extend_split h (n+1+(n+1))
    refine ⟨eqToHom (TLCat.ext (by simp; omega)) ≫ q ≫ p,?_⟩
    rw [pad,Category.assoc,Category.assoc,eqToHom_trans_assoc,eqToHom_refl,
      Category.id_comp,← Category.assoc (extend _),hq,Category.id_comp,hp]

variable (base : Leg δ m)

structure Tests : Type where
  image : (pair G)ᘁ ⟶ Y
  first : L base = η_ (pair G) (pair G)ᘁ ≫ pair G ◁ image
  last : R base = @ExactPairing.coevaluation G.V _ _ (pair G)ᘁ (pair G)
    (pivotalExactPairing (pair G)) ≫ image ▷ pair G
  generators : ∀ i, acts L R (TLAlg.e ℂ δ i)

theorem transport (P : Tests L R base) (split : TLCat.of m ⟶ (TLCat.of 2 : TLCat ℂ δ))
    (retract : base ≫ split = 𝟙 _) (f : Leg δ m) : pivotalRotate (L f) = R f := by
  obtain ⟨t,ht⟩ := acts_all L R P.generators (CategoryTheory.End.of (split ≫ f))
  have e := ht base
  change L (base ≫ split ≫ f) = _ ∧ R (base ≫ split ≫ f) = _ at e
  rw [← Category.assoc,retract,Category.id_comp] at e
  rw [e.1,e.2,pivotalRotate_comp_whiskerLeft,P.first,P.last,
    pivotalRotate_comp_whiskerLeft,pivotalRotate_coevaluation]

open TLCat

def square (r : ℕ) : ((of (r+1) : TLCat ℂ δ) ⟶ of (r+1)) ≃ₗ[ℂ] Disk δ (r+r) :=
  (flat (r+1) (r+1)).trans
    (Linear.homCongr ℂ (Iso.refl _) (eqToIso (TLCat.ext (by simp; omega))))

theorem square_rotate (r : ℕ) (x : (of (r+1) : TLCat ℂ δ) ⟶ of (r+1)) :
    square r (rotateHom _ _ x) = rotateHom _ _ (Diagram.square r x) := by
  rw [square,LinearEquiv.trans_apply,LinearEquiv.trans_apply,flat_rotate]
  exact rot_cast (by omega) _

end SpectralBounds.Arithmetic.Rotation.Diagram

namespace SpectralBounds.Arithmetic.Rotation.Even
open CategoryTheory MonoidalCategory TauCeti Spectral FirstSplit Real Diagram
variable {ι : Type} {T : Triangle.Cups ι} {s : ℕ} {I u : ℝ}
  {W : ShadedTower T u} {G : Generator I} (P : Even W G)

def disk (r : ℕ) : Disk (↑(2*cosh u : ℝ) : ℂ) (r+r) →ₗ[ℂ]
    (𝟙_ G.V ⟶ pair G ⊗ tensorPow (pair G) r) :=
  (P.bend (r+1) (by omega)).toLinearMap.comp
    (((tower T (W.seed true) W.loop).act (r+1)).toLinearMap.comp
      (CategoryTheory.End.linearEquiv.symm.toLinearMap.comp (Diagram.square r).symm.toLinearMap))

def last (r : ℕ) : Disk (↑(2*cosh u : ℝ) : ℂ) (r+r) →ₗ[ℂ]
    (𝟙_ G.V ⟶ tensorPow (pair G) r ⊗ pair G) :=
  (Linear.rightComp ℂ _ (tensorPowSuccIso (pair G) r).inv).comp (P.disk r)

def LocalTests (s : ℕ) : Prop :=
  ∀ n, n+2 ≤ s → Nonempty (Tests (left (P.disk (n+1))) (right (P.last (n+1))) (pad n))

theorem turns (h : P.LocalTests s) : P.Turns s := by
  rintro (_|r) hj hs x
  · omega
  by_cases hr : 1 ≤ r
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    obtain ⟨c⟩ := h n hs
    obtain ⟨p,hp⟩ := pad_split (δ := ↑(2*cosh u : ℝ)) (by exact_mod_cast
      (show 2*cosh u ≠ 0 by positivity)) n
    let r := n+1
    have step (z : Disk (↑(2*cosh u : ℝ) : ℂ) (r+r)) :
        frobeniusSchurRotate (pair G) r (P.disk r z) =
          P.disk r (TLCat.rotateHom _ _ (TLCat.rotateHom _ _ z)) := by
      obtain ⟨f,rfl⟩ := front_onto z
      have e : pivotalRotate (P.disk r (front f)) =
          P.disk r (back f) ≫ (tensorPowSuccIso (pair G) r).inv := transport _ _ _ c p hp f
      rw [pair_turn,frobeniusSchurRotate_def,e,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    have e := step (Diagram.square r x)
    rw [← square_rotate,← square_rotate] at e
    simp only [disk,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply] at e
    exact e
  · obtain rfl : r = 0 := by omega
    have e : rotatePair x = x := TLCat.rotateHom_iterate_self 1 1 x
    rw [e]
    exact congrFun (iterate_frobeniusSchurRotate_eq_id (pair G) 0) _

end SpectralBounds.Arithmetic.Rotation.Even
