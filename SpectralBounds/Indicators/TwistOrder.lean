module
import TauCeti.CategoryTheory.Monoidal.Center.Simple
import Mathlib.Tactic.LinearCombination
public import SpectralBounds.Index.WeightedDet
public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Basic

/-! Finite order of twists. Average the double braiding against the
regular element to obtain the logarithmic determinant of the twist.
The hexagons make this a derivation, so a second average kills it. -/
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
  [Fintype (SimpleClasses C)] [BraidedCategory C] [BalancedCategory C]

def turn (X : C) : X ≅ X := BalancedCategory.twist.app X

def scalar (i : SimpleClasses C) : ℂˣ :=
  Units.mk0 (endAlgEquivOfSimple ℂ i.repr (CategoryTheory.End.of (turn i.repr).hom)) (by
    intro h
    have e := endAlgEquivOfSimple_smul_id (k := ℂ) (CategoryTheory.End.of (turn i.repr).hom)
    rw [h,zero_smul] at e
    have t : (turn i.repr).hom = 0 := e.symm
    exact id_ne_zero i.repr (by rw [← (turn i.repr).hom_inv_id,t,zero_comp]))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)] in
theorem scalar_action (i : SimpleClasses C) (X : C) :
    logDet χ i.repr (turn X) = (simpleMultiplicities X i : ℝ) * χ (Additive.ofMul (scalar i)) := by
  have scalar_eq : (scalar i : ℂ) • 𝟙 i.repr = (turn i.repr).hom :=
    endAlgEquivOfSimple_smul_id (k := ℂ) (CategoryTheory.End.of (turn i.repr).hom)
  have e : (post i.repr (turn X)).toLinearMap =
      (scalar i : ℂ) • (LinearMap.id : (i.repr ⟶ X) →ₗ[ℂ] _) := by
    ext f
    change post _ _ f = (scalar i : ℂ) • f
    rw [post_apply]
    have t : f ≫ (turn X).hom = (turn i.repr).hom ≫ f :=
      BalancedCategory.twist.hom.naturality f
    rw [t,← scalar_eq,Linear.smul_comp,Category.id_comp]
  have h : LinearEquiv.det (post i.repr (turn X)) = scalar i ^ simpleMultiplicities X i := by
    apply Units.ext
    rw [LinearEquiv.coe_det,e,LinearMap.det_smul,LinearMap.det_id,mul_one,
      finrank_hom_simple_eq_simpleMultiplicities,SimpleClasses.classOf_repr,Units.val_pow_eq_pow_val]
  rw [logDet,h,ofMul_pow,map_nsmul,nsmul_eq_mul]

def t (X : C) := value χ (turn X)

theorem balance (X Y : C) :
    t χ (X ⊗ Y) = d Y * t χ X + d X * t χ Y + value χ (loop X Y) := by
  have e : turn (X ⊗ Y) =
      (whiskerRightIso (turn X) Y ≪≫ whiskerLeftIso X (turn Y)) ≪≫ loop X Y := by
    ext
    exact (BalancedCategory.twist_tensor X Y).trans (by rw [tensorHom_def]; rfl)
  unfold t
  rw [e,add,add,right,left]

theorem regular_twist (X : C) :
    ∑ i : SimpleClasses C, d i.repr * t χ (i.repr ⊗ X) =
      d X * ∑ i : SimpleClasses C, d i.repr * t χ i.repr := by
  let φ : SplitK0.AdditiveInvariant C ℝ := {
    obj := t χ
    map_iso := fun _ _ e => equivalent χ _ _ e (BalancedCategory.twist.hom.naturality e.hom).symm
    map_biprod := fun A B => by
      simp only [t,value,scalar_action,simpleMultiplicities_biprod,add_apply,
        Nat.cast_add,add_mul,mul_add,sum_add_distrib] }
  simpa only [SplitK0.lift_of] using regular (SplitK0.lift φ) X

theorem average (X : C) :
    ∑ i : SimpleClasses C, d i.repr * value χ (loop i.repr X) =
      -(frobeniusPerronGlobalDim ℂ C * t χ X) := by
  have h := regular_twist χ X
  simp_rw [balance,mul_add,sum_add_distrib] at h
  have a : ∑ i : SimpleClasses C, d i.repr * (d X * t χ i.repr) =
      d X * ∑ i : SimpleClasses C, d i.repr * t χ i.repr := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have b : ∑ i : SimpleClasses C, d i.repr * (d i.repr * t χ X) =
      frobeniusPerronGlobalDim ℂ C * t χ X := by
    rw [frobeniusPerronGlobalDim_def,sum_mul]
    exact sum_congr rfl fun _ _ => by rw [sq,mul_assoc]
  rw [a,b] at h
  exact eq_neg_of_add_eq_zero_left (by linear_combination h)

theorem vanishing (X Y : C) : value χ (loop X Y) = 0 := by
  have h := average χ (X ⊗ Y)
  simp_rw [distribute,mul_add,sum_add_distrib] at h
  have a (A B : C) : ∑ i : SimpleClasses C, d i.repr * (d A * value χ (loop i.repr B)) =
      d A * -(frobeniusPerronGlobalDim ℂ C * t χ B) := by
    rw [← average,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [a,a,balance] at h
  have pos := lt_of_lt_of_le zero_lt_one (one_le_frobeniusPerronGlobalDim ℂ (C := C))
  apply mul_left_cancel₀ pos.ne'
  linear_combination h

theorem twist_zero (X : C) : t χ X = 0 := by
  have h := average χ X
  simp only [vanishing,mul_zero,sum_const_zero,eq_neg_iff_add_eq_zero,zero_add] at h
  have pos := lt_of_lt_of_le zero_lt_one (one_le_frobeniusPerronGlobalDim ℂ (C := C))
  exact (mul_eq_zero.mp h).resolve_left pos.ne'

theorem finite (i : SimpleClasses C) : IsOfFinOrder (scalar i) := by
  apply detect
  intro χ
  have h := twist_zero χ i.repr
  simp only [t,value,scalar_action,simpleMultiplicities_simple,SimpleClasses.classOf_repr,
    Finsupp.single_apply,apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_one,Nat.cast_zero,ite_mul,
    one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at h
  exact (mul_eq_zero.mp h).resolve_left (frobeniusPerronDim_pos_of_simple ℂ i.repr).ne'

end SpectralBounds.Vafa

namespace SpectralBounds.Arithmetic
open CategoryTheory CategoryTheory.Center TauCeti Finset
open scoped Classical

theorem Generator.period {I : ℝ} (G : Generator I) :
    ∃ m : ℕ, 0 < m ∧ CenterData G m := by
  let _ : BalancedCategory (Center G.V) := balancedOfBraidedPivotal _
  have order (i : SimpleClasses (Center G.V)) : ∃ n : ℕ, 0 < n ∧ G.twist i ^ n = 1 := by
    obtain ⟨n,hn,e⟩ := (Vafa.finite i).exists_pow_eq_one
    exact ⟨n,hn,congrArg Units.val e⟩
  choose n hn he using order
  refine ⟨∏ i, n i,prod_pos (fun i _ => hn i),fun i => ?_⟩
  obtain ⟨k,hk⟩ := dvd_prod_of_mem n (mem_univ i)
  rw [hk,pow_mul,he,one_pow]

end SpectralBounds.Arithmetic
