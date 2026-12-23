module
public import SpectralBounds.Indicators.IndicatorIdentityEntries
public import SpectralBounds.Indicators.IndicatorIdentityPairing
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! The compressed inverse twist sums the diagonal of inverse rotation. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.IndicatorIdentity
open CategoryTheory CategoryTheory.Limits CategoryTheory.Center MonoidalCategory TauCeti Finset
open scoped Classical
variable {C : Type} [SmallCategory C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
variable (V : C)

theorem out_inp (n : ℕ)
    (f : 𝟙_ C ⟶ tensorPow Vᘁ n) (g : tensorPow Vᘁ n ⟶ 𝟙_ C) :
    out V n g ≫ inp V n f = f ≫ g := by
  let D : C := tensorPow Vᘁ n
  let D' : C := (RightRigidCategory.rightDual D).rightDual
  let J := wordDualIso V n
  have e : wordCap V n = D ◁ J.inv ≫ evalP D := by
    rw [← wordCap_pairing V n, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  unfold out inp
  rw [wordCup_pairing, e]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  change ((@ExactPairing.coevaluation C _ _ D D' (RightRigidCategory.rightDual D).exact) ≫ (D ◁ J.hom) ≫ g ▷ rightAppendPow V n ≫
    f ▷ rightAppendPow V n ≫ D ◁ J.inv ≫ evalP D) = _
  rw [whisker_exchange_assoc g, whisker_exchange_assoc f, ← MonoidalCategory.whiskerLeft_comp_assoc,
    J.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc]
  rw [evalP, ← rightTrace_def, rightTrace_comm, rightTrace_unit]

variable (k : Type) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

def outEquiv (n : ℕ) : (tensorPow Vᘁ n ⟶ 𝟙_ C) ≃ₗ[k] (𝟙_ C ⟶ rightAppendPow V n) :=
  (Linear.homCongr k (λ_ (tensorPow Vᘁ n)).symm (Iso.refl (𝟙_ C))).trans
    ((tensorRightHomLinearEquiv k (𝟙_ C) (tensorPow Vᘁ n) (tensorPow Vᘁ n)ᘁ (𝟙_ C)).trans
      (Linear.homCongr k (Iso.refl (𝟙_ C))
        ((λ_ (tensorPow Vᘁ n)ᘁ).trans (wordDualIso V n))))

theorem outEquiv_apply (n : ℕ) (g : tensorPow Vᘁ n ⟶ 𝟙_ C) :
    outEquiv V k n g = out V n g := by
  unfold outEquiv out
  rw [wordCup_pairing]
  simp only [LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv, Iso.refl_hom,
    Category.comp_id, Category.id_comp, Iso.symm_inv, tensorRightHomLinearEquiv_apply,
    tensorRightHomEquiv, Equiv.coe_fn_mk, Iso.trans_hom, comp_whiskerRight, Category.assoc,
    whisker_exchange_assoc]
  monoidal

theorem trace_permutation (n : ℕ)
    (g : 𝟙_ C ⟶ rightAppendPow V (n+1)) (f : rightAppendPow V (n+1) ⟶ 𝟙_ C) :
    rightTrace (𝟙 V ⊗≫ V ◁ g ⊗≫ (reorder V (n+1)).hom ⊗≫ f ▷ V ⊗≫ 𝟙 V) =
      (rotatePow k V n).symm (g ≫ (appendPowIso V (n+1)).hom) ≫
        (appendPowIso V (n+1)).inv ≫ f := by
  let e := appendPowIso V (n+1)
  let a := tensorPowSuccIso V n
  let d := tensorPowSuccIso V (n+1)
  have h : (reorder V (n+1)).hom = V ◁ e.hom ≫ d.inv ≫ e.inv ▷ V := by
    have he := reorder_compat V (n+1)
    change (reorder V (n+1)).hom ≫ e.hom ▷ V = V ◁ e.hom ≫ d.inv at he
    rw [← Category.assoc, ← he, Category.assoc, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  have hd : d.inv = V ◁ a.inv ≫ (α_ V (tensorPow V n) V).inv := by
    let i : (V ⊗ tensorPow V n) ⊗ V ≅ V ⊗ tensorPow V (n+1) :=
      (α_ V (tensorPow V n) V).trans (whiskerLeftIso V a)
    have e : d = i := Iso.ext (tensorPowSuccIso_succ_hom V n)
    exact congrArg Iso.inv e
  rw [h, hd]
  calc
    _ = rightTrace (𝟙 V ⊗≫ V ◁ (g ≫ e.hom ≫ a.inv) ⊗≫ (e.inv ≫ f) ▷ V ⊗≫ 𝟙 V) := by
      congr 1
      dsimp only [monoidalComp]
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
      monoidal
    _ = _ := by
      rw [trace_rotate k, rotatePow, LinearEquiv.symm_trans_apply, Linear.homCongr_symm_apply,
        Iso.refl_hom, Category.id_comp, Category.assoc]

section Fusion
variable [IsAlgClosed k] [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

theorem trace_compressed_inverseTwist (n : ℕ) :
    rightTrace (unitInclusion k V ≫
        (((CategoryTheory.End.of (inverseTwist k V)) ^ (n+1)).asHom).f ≫
        (forgetInductionAdjunction k C).counit.app V) =
      LinearMap.trace k _ (rotatePow k V n).symm.toLinearMap • 𝟙 (𝟙_ C) := by
  let D := tensorPow Vᘁ (n+1)
  let b := Module.finBasis k (𝟙_ C ⟶ D)
  let e := appendPowIso V (n+1)
  let c := b.homDual.map ((outEquiv V k (n+1)).trans (Linear.homCongr k (Iso.refl _) e))
  have h (i : _) : c i = out V (n+1) (b.homDual i) ≫ e.hom := by
    simp only [c, Module.Basis.map_apply, LinearEquiv.trans_apply, Linear.homCongr_apply,
      Iso.refl_inv, Category.id_comp]
    rw [outEquiv_apply]
  have hdual (i : _) : c.homDual i = e.inv ≫ inp V (n+1) (b i) := by
    symm
    apply (c.eq_homDual_iff _ i).mpr
    intro j
    rw [h, Category.assoc, Iso.hom_inv_id_assoc, out_inp, b.apply_comp_homDual]
    simp only [eq_comm]
  rw [compressed_inverseTwist V k (n+1) b, rightTrace_sum, LinearMap.trace_eq_matrix_trace k c,
    Matrix.trace, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_permutation V k n]
  change (rotatePow k V n).symm (out V (n+1) (b.homDual i) ≫ e.hom) ≫
    (e.inv ≫ inp V (n+1) (b i)) = _
  rw [← h i, ← hdual i, Module.Basis.comp_homDual]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap]

end Fusion
end SpectralBounds.Arithmetic.IndicatorIdentity
