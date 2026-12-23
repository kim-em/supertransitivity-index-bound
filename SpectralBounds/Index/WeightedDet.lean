module
public import SpectralBounds.Degree.LogDet

/-! Weighted logarithmic determinant on a fusion category. Tensoring
with an identity scales it by the Frobenius–Perron dimension. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Vafa
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type} [SmallCategory C] [Abelian C] [Linear ℂ C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] {X Y Z : C} (χ : Character)
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)]

abbrev d (X : C) := frobeniusPerronDim ℂ X

omit [MonoidalLinear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [RigidCategory C] [Simple (𝟙_ C)] [Linear ℂ C] in
theorem expand (φ : SplitK0 C →+ ℝ) (X : C) :
    φ (SplitK0.of X) = ∑ i : SimpleClasses C, (simpleMultiplicities X i : ℝ) * φ (SplitK0.of i.repr) := by
  rw [SplitK0.of_eq_sum, map_finsuppSum,Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_nsmul]
  simp only [nsmul_eq_mul]

theorem row (X : C) (j : SimpleClasses C) :
    ∑ i : SimpleClasses C, d i.repr * (simpleMultiplicities (i.repr ⊗ X) j : ℝ) =
      d X * d j.repr := by
  have h (i : SimpleClasses C) :
      simpleMultiplicities (i.repr ⊗ X) j = simpleMultiplicities (j.repr ⊗ Xᘁ) i := by
    have e := (tensorRightHomLinearEquiv ℂ i.repr X Xᘁ j.repr).finrank_eq
    rwa [finrank_homTo_simple_eq_simpleMultiplicities,finrank_hom_simple_eq_simpleMultiplicities,
      SimpleClasses.classOf_repr,SimpleClasses.classOf_repr] at e
  simp_rw [h]
  rw [mul_comm,← show d Xᘁ = d X from frobeniusPerronDim_rightDual ℂ X,
    ← show d (j.repr ⊗ Xᘁ) = _ from frobeniusPerronDim_tensorObj ℂ _ _]
  exact (sum_congr rfl fun i _ => mul_comm _ _).trans (frobeniusPerronDim_eq_sum ℂ _).symm

theorem regular (φ : SplitK0 C →+ ℝ) (X : C) :
    ∑ i : SimpleClasses C, d i.repr * φ (SplitK0.of (i.repr ⊗ X)) =
      d X * ∑ i : SimpleClasses C, d i.repr * φ (SplitK0.of i.repr) := by
  simp_rw [fun i : SimpleClasses C => expand φ (i.repr ⊗ X),mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,row]

def value (p : Y ≅ Y) :=
  ∑ i : SimpleClasses C, d i.repr * logDet χ i.repr p

omit [MonoidalLinear ℂ C] in
theorem add (p q : Y ≅ Y) : value χ (p ≪≫ q) = value χ p + value χ q := by
  simp only [value,logDet_add,mul_add,sum_add_distrib]

omit [MonoidalLinear ℂ C] in
theorem equivalent (p : X ≅ X) (q : Y ≅ Y) (e : X ≅ Y)
    (h : p.hom ≫ e.hom = e.hom ≫ q.hom) : value χ p = value χ q := by
  refine sum_congr rfl fun i _ => ?_
  have t := changeBasis (post i.repr p) (post i.repr q)
    (Linear.homCongr ℂ (Iso.refl _) e) (fun x => by
      simp [post_apply,Linear.homCongr_apply,h])
  rw [logDet,t]; rfl

theorem right (p : X ≅ X) (Y : C) :
    value χ (whiskerRightIso p Y) = d Y * value χ p := by
  have t (i : SimpleClasses C) :
      logDet χ i.repr (whiskerRightIso p Y) = logDet χ (i.repr ⊗ ᘁY) p := by
    have e := changeBasis (post (i.repr ⊗ ᘁY) p) (post i.repr (whiskerRightIso p Y))
      (tensorRightHomLinearEquiv ℂ i.repr (ᘁY) Y X) (fun x => by
        rw [post_apply,post_apply,tensorRightHomLinearEquiv_apply,tensorRightHomEquiv_naturality]
        simp [tensorRightHomLinearEquiv_apply])
    rw [logDet,← e]; rfl
  simp only [value,t]
  have h := regular (source χ p) (ᘁY)
  rw [show d (ᘁY) = d Y from frobeniusPerronDim_leftDual ℂ Y] at h
  simpa only [source,SplitK0.lift_of] using h

variable [BraidedCategory C]
open BraidedCategory

theorem left (p : X ≅ X) (Y : C) :
    value χ (whiskerLeftIso Y p) = d Y * value χ p := by
  rw [← right]
  exact equivalent χ _ _ (β_ Y X) (braiding_naturality_right Y p.hom)

def loop (X Y : C) := β_ X Y ≪≫ β_ Y X

omit [MonoidalLinear ℂ C] [BraidedCategory C] in
theorem conjugate (p : X ≅ X) (e : Y ≅ X) :
    value χ (e ≪≫ p ≪≫ e.symm) = value χ p :=
  equivalent χ _ _ e (by simp)

omit [MonoidalLinear ℂ C] in
theorem swap (X Y : C) : value χ (loop X Y) = value χ (loop Y X) :=
  equivalent χ _ _ (β_ X Y) (by simp [loop])

theorem distribute (X Y Z : C) :
    value χ (loop X (Y ⊗ Z)) =
      d Y * value χ (loop X Z) + d Z * value χ (loop X Y) := by
  let e := (α_ X Y Z).symm ≪≫ whiskerRightIso (β_ X Y) Z ≪≫ α_ Y X Z
  let u := (α_ Y X Z).symm
  have h : loop X (Y ⊗ Z) =
      e ≪≫ (whiskerLeftIso Y (loop X Z) ≪≫
        (u ≪≫ whiskerRightIso (loop Y X) Z ≪≫ u.symm)) ≪≫ e.symm := by
    ext
    simp [e,u,loop]
  rw [h,conjugate,add,conjugate,left,right,swap χ Y X]

end SpectralBounds.Vafa
