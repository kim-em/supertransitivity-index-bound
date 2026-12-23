module
public import SpectralBounds.Diagrams.BoxRotation
public import SpectralBounds.Tower.ShadedWords

/-! The tower action preserves the Markov trace by partial closure. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Rotation
open CategoryTheory MonoidalCategory ExactPairing TauCeti TauCeti.TemperleyLieb Spectral
variable {ι : Type} (T : Triangle.Cups ι)

def insert (X : T.S.C) : X ⟶ (X ⊗ T.U) ⊗ T.U :=
  (ρ_ X).inv ≫ X ◁ η_ T.U T.Uᘁ ≫ (α_ X T.U T.Uᘁ).inv ≫
    (X ⊗ T.U) ◁ T.selfDual.hom

def remove (X : T.S.C) : (X ⊗ T.U) ⊗ T.U ⟶ X :=
  (X ⊗ T.U) ◁ T.selfDual.inv ≫ (α_ X T.U T.Uᘁ).hom ≫
    X ◁ @evaluation T.S.C _ _ T.Uᘁ T.U (pivotalExactPairing T.U) ≫ (ρ_ X).hom

theorem close_last (X : T.S.C) (f : X ⊗ T.U ⟶ X ⊗ T.U) :
    rightTrace ((remove T X ≫ insert T X) ≫ f ▷ T.U) = rightTrace f := by
  rw [Category.assoc,rightTrace_comm, rightTrace_tensorObj f]
  unfold insert remove
  simp only [Category.assoc,← whisker_exchange_assoc,← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id,whiskerLeft_id,Category.id_comp]

variable {T} {δ : ℂ}
structure Action (T : Triangle.Cups ι) (X : T.S.C) (δ : ℂ) where
  act : ∀ n, TLAlg ℂ δ n →ₐ[ℂ] CategoryTheory.End (FirstSplit.power T X n)
  extend : ∀ n x, (act (n+1) (TLAlg.incl ℂ δ n x)).asHom = (act n x).asHom ▷ T.U
  last : ∀ n, (act (n+2) (TLAlg.e ℂ δ (Fin.last n))).asHom =
    remove T (FirstSplit.power T X n) ≫ insert T (FirstSplit.power T X n)

namespace Action
variable {X : T.S.C} (A : Action T X δ)

def tr (n : ℕ) : TLAlg ℂ δ n →ₗ[ℂ] ℂ where
  toFun x := T.S.scalar (rightTrace (A.act n x).asHom)
  map_add' x y := by rw [map_add]; simp [rightTrace_add]
  map_smul' r x := by rw [map_smul]; simp [rightTrace_smul]

theorem preserve (root : T.S.scalar (leftTrace (𝟙 X)) = 1)
    (loop : rightDim T.U = δ • 𝟙 _) :
    A.tr = TLAlg.trace ℂ δ := by
  apply TLAlg.eq_trace
  · simp only [tr,LinearMap.coe_mk,AddHom.coe_mk,map_one]
    rw [T.S.balance] at root
    exact root
  · intro n x y
    simp only [tr,LinearMap.coe_mk,AddHom.coe_mk,map_mul]
    exact congrArg T.S.scalar (rightTrace_comm (A.act n y).asHom (A.act n x).asHom)
  · intro n x
    simp only [tr,LinearMap.coe_mk,AddHom.coe_mk,A.extend]
    change T.S.scalar (rightTrace ((A.act n x).asHom ▷ T.U)) = _
    rw [← tensorHom_id,rightTrace_tensorHom,rightTrace_id,loop,MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id,Linear.smul_comp,Category.id_comp,Linear.comp_smul,Iso.inv_hom_id,
      Linear.comp_smul,Category.comp_id,rightTrace_smul,map_smul,smul_eq_mul]
  · intro n x
    simp only [tr,LinearMap.coe_mk,AddHom.coe_mk,map_mul]
    change T.S.scalar (rightTrace ((A.act _ _).asHom ≫ (A.act _ _).asHom)) = _
    rw [A.last,A.extend]
    exact congrArg T.S.scalar (close_last T (FirstSplit.power T X n) (A.act (n+1) x).asHom)
end Action

end SpectralBounds.Arithmetic.Rotation
