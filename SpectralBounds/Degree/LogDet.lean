module
public import SpectralBounds.Indicators.CenterWeights
public import TauCeti.CategoryTheory.Linear.Biproduct
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Determinant

/-! Test torsion with additive characters of the multiplicative group.
Applying one such character to a determinant gives an additive invariant
of the source of a Hom space. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Vafa
open CategoryTheory CategoryTheory.Limits TauCeti

abbrev Character := Additive ℂˣ →ₗ[ℤ] ℝ

theorem detect (z : ℂˣ) (h : ∀ χ : Character, χ (Additive.ofMul z) = 0) : IsOfFinOrder z := by
  by_contra hn
  let f := LinearMap.toSpanSingleton ℤ (Additive ℂˣ) (Additive.ofMul z)
  have inj : Function.Injective f := by
    intro a b e
    apply (injective_zpow_iff_not_isOfFinOrder.mpr hn)
    exact congrArg Additive.toMul e
  let g := LinearMap.toSpanSingleton ℤ ℝ 1
  obtain ⟨χ,e⟩ := (Module.Baer.of_isDivisibleBy ℝ).extension_property f inj g
  have t := LinearMap.congr_fun e 1
  simp [f,g,h χ] at t

variable {C : Type} [SmallCategory C] [Abelian C] [Linear ℂ C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] {X Y Z : C}
attribute [local instance] Abelian.hasFiniteBiproducts

def post (X : C) (p : Y ≅ Y) := Linear.homCongr ℂ (Iso.refl X) p

def logDet (χ : Character) (X : C) (p : Y ≅ Y) :=
  χ (Additive.ofMul (LinearEquiv.det (post X p)))

theorem changeBasis {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M ≃ₗ[ℂ] M) (g : N ≃ₗ[ℂ] N) (e : M ≃ₗ[ℂ] N)
    (h : ∀ x, e (f x) = g (e x)) : LinearEquiv.det f = LinearEquiv.det g := by
  rw [← LinearEquiv.det_conj f e]
  congr 1
  ext x
  exact (h _).trans (congrArg g (e.apply_symm_apply x))

omit [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] in
theorem post_apply (p : Y ≅ Y) (f : X ⟶ Y) : post X p f = f ≫ p.hom := by
  simp [post,Linear.homCongr_apply]

variable (χ : Character)

omit [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] in
theorem logDet_add (p q : Y ≅ Y) :
    logDet χ X (p ≪≫ q) = logDet χ X p + logDet χ X q := by
  have t : post X (p ≪≫ q) = (post X p).trans (post X q) := by
    ext x; simp [post_apply]
  rw [logDet,t,LinearEquiv.det_trans,mul_comm,ofMul_mul,map_add]; rfl

omit [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] in
theorem logDet_iso (e : X ≅ Z) (p : Y ≅ Y) : logDet χ X p = logDet χ Z p := by
  have t := changeBasis (post X p) (post Z p) (Linear.homCongr ℂ e (Iso.refl Y))
    (fun x => by simp [post_apply,Linear.homCongr_apply])
  rw [logDet,t]; rfl

theorem logDet_sum (p : Y ≅ Y) : logDet χ (X ⊞ Z) p = logDet χ X p + logDet χ Z p := by
  let e := homBiprodLinearEquiv ℂ Y X Z
  have t := changeBasis (post (X ⊞ Z) p) ((post X p).prodCongr (post Z p)) e
    (fun x => by simp [e,post_apply])
  have eq : LinearEquiv.det ((post X p).prodCongr (post Z p)) =
      LinearEquiv.det (post X p) * LinearEquiv.det (post Z p) := by
    apply Units.ext
    rw [Units.val_mul,LinearEquiv.coe_det,LinearEquiv.coe_det,LinearEquiv.coe_det,← LinearMap.det_prodMap]
    congr 1
  rw [logDet,t,eq,ofMul_mul,map_add]; rfl

def source (p : Y ≅ Y) : SplitK0 C →+ ℝ :=
  SplitK0.lift ⟨fun X => logDet χ X p,fun _ _ e => logDet_iso χ e p,fun _ _ => logDet_sum χ p⟩

end SpectralBounds.Vafa
