module
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SpectralBounds.Rotation.Sites
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Basic
public import Mathlib.LinearAlgebra.Trace

/-! Trace of cyclic rotation on a retract. A projection on every letter
can be replaced by a single projection, by cyclicity and idempotence. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Rotation
open CategoryTheory MonoidalCategory TauCeti
variable {C : Type} [SmallCategory C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A B : C}

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem snoc (f : A ⟶ A) {n k : ℕ} (h : k < n) :
    site f n k ▷ A ≫ (tensorPowSuccIso A n).hom =
      (tensorPowSuccIso A n).hom ≫ site f (n+1) k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [tensorPowSuccIso_succ_hom]
    cases k with
    | zero =>
      rw [site,site,associator_naturality_left_assoc,← whisker_exchange,Category.assoc]
    | succ k =>
      rw [site,site,associator_naturality_middle_assoc,← whiskerLeft_comp,ih (by omega),
        whiskerLeft_comp,Category.assoc]

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem add_last (f : A ⟶ A) {n k : ℕ} (h : k < n) :
    initial f n (k+1) = initial f n k ≫ site f n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [initial,site,initial_zero]
    | succ k =>
      rw [initial,site,initial,ih (by omega),tensorHom_def,tensorHom_def,
        whiskerLeft_comp,Category.assoc]

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem absorb (f : A ⟶ A) (hf : f ≫ f = f) {n k : ℕ} (h : k < n) :
    site f n k ≫ initial f n (k+1) = initial f n (k+1) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [initial,site,initial_zero,← comp_whiskerRight,hf]
    | succ k =>
      rw [initial,site,tensorHom_def',← Category.assoc,← whiskerLeft_comp,ih (by omega)]

variable [RigidCategory C] [PivotalCategory C]

def push (f : A ⟶ B) : (𝟙_ C ⟶ A) →ₗ[ℂ] (𝟙_ C ⟶ B) := Linear.rightComp ℂ _ f

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C] in
theorem push_comp {Z : C} (f : A ⟶ B) (g : B ⟶ Z) : push (f ≫ g) = push g ∘ₗ push f := by
  ext x
  exact (Category.assoc x f g).symm

theorem slide (f : A ⟶ A) {n k : ℕ} (h : k < n) :
    frobeniusSchurEnd ℂ A n ∘ₗ push (site f (n+1) (k+1)) =
    push (site f (n+1) k) ∘ₗ frobeniusSchurEnd ℂ A n := by
  ext x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,congrFun (coe_frobeniusSchurEnd ℂ A n) _,
    congrFun (coe_frobeniusSchurEnd ℂ A n) x]
  change frobeniusSchurRotate A n (x ≫ site f (n+1) (k+1)) =
    frobeniusSchurRotate A n x ≫ site f (n+1) k
  rw [site,frobeniusSchurRotate_def,frobeniusSchurRotate_def,pivotalRotate_comp_whiskerLeft,
    Category.assoc,snoc f h,Category.assoc]

variable [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]

theorem reduce (f : A ⟶ A) (hf : f ≫ f = f) (n k : ℕ) (h : k ≤ n) :
    LinearMap.trace ℂ _ (frobeniusSchurEnd ℂ A n ∘ₗ push (initial f (n+1) (k+1))) =
      LinearMap.trace ℂ _ (frobeniusSchurEnd ℂ A n ∘ₗ push (f ▷ tensorPow A n)) := by
  induction k with
  | zero => simp [initial,initial_zero]
  | succ k ih =>
    rw [add_last f (show k+1 < n+1 by omega),push_comp,← LinearMap.comp_assoc,
      slide f h,LinearMap.comp_assoc,LinearMap.trace_comp_comm',LinearMap.comp_assoc,
      ← push_comp,absorb f hf (by omega),ih (by omega)]

theorem retract_trace (i : B ⟶ A) (r : A ⟶ B) (hi : i ≫ r = 𝟙 _) (n : ℕ) :
    LinearMap.trace ℂ _ (frobeniusSchurEnd ℂ A n ∘ₗ push ((r ≫ i) ▷ tensorPow A n)) =
    frobeniusSchurIndicator ℂ B n.succPNat := by
  have nat : frobeniusSchurEnd ℂ A n ∘ₗ push (tensorPowMap i (n+1)) =
      push (tensorPowMap i (n+1)) ∘ₗ frobeniusSchurEnd ℂ B n := by
    ext x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,congrFun (coe_frobeniusSchurEnd ℂ A n) _,
      congrFun (coe_frobeniusSchurEnd ℂ B n) x]
    exact frobeniusSchurRotate_comp_tensorPowMap _ i n x
  have id : (r ≫ i) ≫ (r ≫ i) = r ≫ i := by rw [Category.assoc,← Category.assoc i,hi,Category.id_comp]
  rw [← reduce (r ≫ i) id n n le_rfl,initial_full,tensorPowMap_comp,push_comp,
    ← LinearMap.comp_assoc,nat,LinearMap.trace_comp_comm',← LinearMap.comp_assoc,
    ← push_comp,← tensorPowMap_comp,hi,tensorPowMap_id,frobeniusSchurIndicator_succPNat]
  congr 1
  ext x
  exact Category.comp_id _

theorem additive {Z : C} (i : B ⟶ A) (r : A ⟶ B) (k : Z ⟶ A) (s : A ⟶ Z)
    (hi : i ≫ r = 𝟙 _) (hk : k ≫ s = 𝟙 _) (total : r ≫ i + s ≫ k = 𝟙 _) (n : ℕ) :
    frobeniusSchurIndicator ℂ A n.succPNat =
      frobeniusSchurIndicator ℂ B n.succPNat + frobeniusSchurIndicator ℂ Z n.succPNat := by
  have t : push ((r ≫ i) ▷ tensorPow A n) + push ((s ≫ k) ▷ tensorPow A n) = LinearMap.id := by
    ext x
    change x ≫ _ + x ≫ _ = x
    rw [← Preadditive.comp_add,← MonoidalPreadditive.add_whiskerRight,total,id_whiskerRight,
      Category.comp_id]
  rw [← retract_trace i r hi,← retract_trace k s hk,← map_add,← LinearMap.comp_add,t,
    LinearMap.comp_id,frobeniusSchurIndicator_succPNat]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [PivotalCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] in
theorem unit_snoc (n : ℕ) :
    (tensorPowSuccIso (𝟙_ C) n).hom =
      (ρ_ (tensorPow (𝟙_ C) n)).hom ≫ (λ_ (tensorPow (𝟙_ C) n)).inv := by
  induction n with
  | zero =>
    rw [tensorPowSuccIso_zero_hom]
    change _ = (ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
    monoidal
  | succ n ih =>
    rw [tensorPowSuccIso_succ_hom,ih]
    change _ = (ρ_ ((𝟙_ C) ⊗ tensorPow (𝟙_ C) n)).hom ≫ (λ_ ((𝟙_ C) ⊗ tensorPow (𝟙_ C) n)).inv
    monoidal

theorem unit_indicator (n : ℕ) :
    frobeniusSchurIndicator ℂ (𝟙_ C) n.succPNat = (Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) : ℂ) := by
  have e : frobeniusSchurEnd ℂ (𝟙_ C) n = LinearMap.id := by
    ext x
    rw [congrFun (coe_frobeniusSchurEnd ℂ (𝟙_ C) n) _,frobeniusSchurRotate_def,
      pivotalRotate_unit_left,unit_snoc]
    simp
  rw [frobeniusSchurIndicator_succPNat,e,LinearMap.trace_id,
    (Linear.homCongr ℂ (Iso.refl (𝟙_ C)) (tensorPowUnitIso (n+1))).finrank_eq]

end SpectralBounds.Arithmetic.Rotation
