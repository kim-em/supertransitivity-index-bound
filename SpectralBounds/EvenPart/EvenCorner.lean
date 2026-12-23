module
public import SpectralBounds.Tower.ShadedWords
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import TauCeti.CategoryTheory.Linear.FullSubcategory

/-! The even corner consists of the objects supported on the even
tensor-unit summand on both sides. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.EvenCorner
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti

variable {ι : Type} {T : Triangle.Cups ι} {u : ℝ} (W : ShadedTower T u)

def support : ObjectProperty T.S.C := fun X =>
  W.shade true ▷ X = 𝟙 _ ∧ X ◁ W.shade true = 𝟙 _

abbrev Corner := (support W).FullSubcategory

abbrev inclusion : Corner W ⥤ T.S.C := (support W).ι

theorem shade_whisker_seed (b : Bool) :
    W.shade b ▷ W.seed b = 𝟙 _ := by
  have e : W.inc b ≫ W.shade b = W.inc b := by
    rw [RootPair.shade, ← Category.assoc, W.retract, Category.id_comp]
  have h := whisker_exchange (W.shade b) (W.inc b)
  have h' : (𝟙_ T.S.C) ◁ W.inc b ≫ W.shade b ▷ (𝟙_ T.S.C) =
      (𝟙_ T.S.C) ◁ W.inc b := by
    apply (cancel_mono (ρ_ (𝟙_ T.S.C)).hom).mp
    rw [Category.assoc, rightUnitor_naturality, ← unitors_equal, leftUnitor_naturality_assoc,
      e, ← leftUnitor_naturality]
  have h'' := congrArg (fun f => f ≫ (𝟙_ T.S.C) ◁ W.ret b) (h.symm.trans h')
  simpa only [Category.assoc, ← whiskerLeft_comp, W.retract, whiskerLeft_id, Category.comp_id] using h''

theorem seed_whisker_shade (b : Bool) :
    W.seed b ◁ W.shade b = 𝟙 _ := by
  have e : W.inc b ≫ W.shade b = W.inc b := by
    rw [RootPair.shade, ← Category.assoc, W.retract, Category.id_comp]
  have h := (whisker_exchange (W.inc b) (W.shade b)).symm
  have h' : W.inc b ▷ (𝟙_ T.S.C) ≫ (𝟙_ T.S.C) ◁ W.shade b =
      W.inc b ▷ (𝟙_ T.S.C) := by
    apply (cancel_mono (λ_ (𝟙_ T.S.C)).hom).mp
    rw [Category.assoc, leftUnitor_naturality, unitors_equal, rightUnitor_naturality_assoc,
      e, ← rightUnitor_naturality]
  have h'' := congrArg (fun f => f ≫ W.ret b ▷ (𝟙_ T.S.C)) (h.symm.trans h')
  simpa only [Category.assoc, ← comp_whiskerRight, W.retract, id_whiskerRight,
    Category.comp_id] using h''

def unit : Corner W :=
  ⟨W.seed true, ⟨shade_whisker_seed W true, seed_whisker_shade W true⟩⟩

theorem left_tensor {X : T.S.C} (Y : T.S.C) {b : Bool}
    (h : W.shade b ▷ X = 𝟙 _) : W.shade b ▷ (X ⊗ Y) = 𝟙 _ := by
  apply (cancel_epi (α_ (𝟙_ T.S.C) X Y).hom).mp
  rw [← associator_naturality_left,h,id_whiskerRight,Category.id_comp,Category.comp_id]

theorem right_tensor (X : T.S.C) {Y : T.S.C} {b : Bool}
    (h : Y ◁ W.shade b = 𝟙 _) : (X ⊗ Y) ◁ W.shade b = 𝟙 _ := by
  apply (cancel_mono (α_ X Y (𝟙_ T.S.C)).hom).mp
  rw [associator_naturality_right,h,whiskerLeft_id,Category.id_comp,Category.comp_id]

def tensor (X Y : Corner W) : Corner W :=
  ⟨X.obj ⊗ Y.obj, left_tensor W Y.obj X.property.1, right_tensor W X.obj Y.property.2⟩

theorem support_retract {X Y : T.S.C}
    (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X) (hY : support W Y) :
    support W X := by
  constructor
  · have eq := whisker_exchange (W.shade true) i
    rw [hY.1, Category.comp_id] at eq
    have e := congrArg (fun f => f ≫ (𝟙_ T.S.C) ◁ r) eq.symm
    simpa only [Category.assoc, ← whiskerLeft_comp, h, whiskerLeft_id, Category.comp_id] using e
  · have eq := whisker_exchange i (W.shade true)
    rw [hY.2, Category.comp_id] at eq
    have e := congrArg (fun f => f ≫ r ▷ (𝟙_ T.S.C)) eq
    simpa only [Category.assoc, ← comp_whiskerRight, h, id_whiskerRight, Category.comp_id] using e

theorem support_iso {X Y : T.S.C} (e : X ≅ Y) (h : support W X) : support W Y :=
  support_retract W e.inv e.hom e.inv_hom_id h

instance : (support W).IsClosedUnderIsomorphisms where
  of_iso := support_iso W

def rightShadeIso (b : Bool) (X : T.S.C) (h : X ◁ W.shade b = 𝟙 _) :
    X ⊗ W.seed b ≅ X where
  hom := X ◁ W.inc b ≫ (ρ_ X).hom
  inv := (ρ_ X).inv ≫ X ◁ W.ret b
  hom_inv_id := by simp [← whiskerLeft_comp, W.retract]
  inv_hom_id := by
    rw [Category.assoc, ← whiskerLeft_comp_assoc, ← RootPair.shade, h,
      Category.id_comp, Iso.inv_hom_id]

theorem right_strand {b : Bool} (X : T.S.C) (h : X ◁ W.shade b = 𝟙 _) :
    (X ⊗ T.U) ◁ W.shade (!b) = 𝟙 _ := by
  let e := rightShadeIso W b X h
  let a : X ⊗ ((W.seed b ⊗ T.U) ⊗ W.seed b) ≅ (X ⊗ T.U) ⊗ W.seed b :=
    (α_ X (W.seed b ⊗ T.U) (W.seed b)).symm ≪≫
    (tensorRight (W.seed b)).mapIso ((α_ X (W.seed b) T.U).symm ≪≫
      (tensorRight T.U).mapIso e)
  have hz : IsZero (X ⊗ ((W.seed b ⊗ T.U) ⊗ W.seed b)) := by
    rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id,
      (W.odd b).eq_of_src (𝟙 _) 0, MonoidalPreadditive.whiskerLeft_zero]
  have hz' : IsZero ((X ⊗ T.U) ⊗ W.seed b) := hz.of_iso a.symm
  have h0 : (X ⊗ T.U) ◁ W.shade b = 0 := by
    rw [RootPair.shade, whiskerLeft_comp, hz'.eq_of_src ((X ⊗ T.U) ◁ W.inc b) 0,
      Limits.comp_zero]
  have hpart : W.shade b + W.shade (!b) = 𝟙 _ := by
    cases b
    · exact (add_comm _ _).trans W.partition
    · exact W.partition
  have hp := congrArg (fun f => (X ⊗ T.U) ◁ f) hpart
  simpa only [MonoidalPreadditive.whiskerLeft_add, h0, zero_add, whiskerLeft_id] using hp

theorem left_power (b : Bool) (m : ℕ) :
    W.shade b ▷ FirstSplit.power T (W.seed b) m = 𝟙 _ := by
  induction m with
  | zero => exact shade_whisker_seed W b
  | succ m ih => exact left_tensor W T.U ih

theorem right_even_power (b : Bool) (m : ℕ) :
    FirstSplit.power T (W.seed b) (m+m) ◁ W.shade b = 𝟙 _ := by
  induction m with
  | zero => exact seed_whisker_shade W b
  | succ m ih =>
    rw [show m+1+(m+1) = (m+m)+1+1 by omega]
    have h := right_strand W _ (right_strand W _ ih)
    rw [Bool.not_not] at h
    exact h

theorem support_power (m : ℕ) :
    support W (FirstSplit.power T (W.seed true) (m+m)) :=
  ⟨left_power W true _, right_even_power W true _⟩

def power (m : ℕ) : Corner W :=
  ⟨FirstSplit.power T (W.seed true) (m+m), support_power W m⟩

end SpectralBounds.Spectral.EvenCorner
