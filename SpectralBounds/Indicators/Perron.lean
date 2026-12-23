module
public import SpectralBounds.Fourier.Enlarge
public import TauCeti.CategoryTheory.Monoidal.Center.FrobeniusPerron
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-! Descent of the dimension vector to the field of the index by applying
a linear retraction and using the maximum principle. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Spectral Finset IntermediateField
open scoped Classical
open CategoryTheory MonoidalCategory TauCeti

/-- A connected simple generator of a small pivotal fusion category.
Its graph and dimensions are computed in the category. -/
structure Generator (I : ℝ) where
  V : Type
  [cat : SmallCategory V]
  [ab : Abelian V]
  [lin : Linear ℂ V]
  [mon : MonoidalCategory V]
  [add : MonoidalPreadditive V]
  [ml : MonoidalLinear ℂ V]
  [rig : RigidCategory V]
  [piv : PivotalCategory V]
  [ss : IsFiniteSemisimpleCategory V]
  [simple : Simple (𝟙_ V)]
  [fd : ∀ X Y : V, FiniteDimensional ℂ (X ⟶ Y)]
  [fin : Fintype (SimpleClasses V)]
  X : SimpleClasses V
  dim : frobeniusPerronDim ℂ X.repr = I-1
  generated : ∀ y, ∃ j, simpleMultiplicities (tensorPow X.repr j) y ≠ 0

namespace Generator
attribute [instance] cat ab lin mon add ml rig piv ss simple fd fin
variable {I : ℝ} (G : Generator I)

abbrev unit := SimpleClasses.classOf (𝟙_ G.V)
abbrev d (v : SimpleClasses G.V) := frobeniusPerronDim ℂ v.repr

section
open TauCeti.SplitK0 Matrix
theorem power_entry (Y : G.V) (M : Matrix (SimpleClasses G.V) (SimpleClasses G.V) ℕ)
    (ht : (Nat.castRingHom ℤ).mapMatrix M =
      (Algebra.leftMulMatrix (simpleBasis G.V) (of Y))ᵀ) (j : ℕ) (x y : SimpleClasses G.V) :
    (M ^ j) x y = simpleMultiplicities (tensorPow Y j ⊗ x.repr) y := by
  have pow : (of Y : SplitK0 G.V)^j = of (tensorPow Y j) := by
    induction j with
    | zero => rw [pow_zero,one_def,tensorPow_zero]
    | succ j ih => rw [pow_succ',ih,of_mul_of,tensorPow_succ]
  have e := congrArg (fun M => M x y)
    ((map_pow (Nat.castRingHom ℤ).mapMatrix M j).trans
      (congrArg (· ^ j) ht))
  rw [← Matrix.transpose_pow,← map_pow,pow] at e
  change ((M ^ j) x y : ℤ) =
    Algebra.leftMulMatrix (simpleBasis G.V) (of (tensorPow Y j)) y x at e
  rw [Algebra.leftMulMatrix_eq_repr_mul,simpleBasis_apply,of_mul_of,simpleBasis_repr_of,
    Finsupp.mapRange_apply] at e
  exact Int.natCast_inj.mp e

theorem return_entry (x : SimpleClasses G.V) (j : ℕ) :
    (fusionMatrix ℂ G.X ^ j) x G.unit =
      simpleMultiplicities (tensorPow G.X.repr j) x.dual := by
  have ht := fusionMatrix_eq_transpose_leftMulMatrix ℂ G.X
  rw [simpleBasis_apply] at ht
  rw [G.power_entry G.X.repr _ ht]
  have r := (tensorRightHomLinearEquiv ℂ (tensorPow G.X.repr j) x.repr x.reprᘁ (𝟙_ G.V)).finrank_eq
  rw [finrank_homTo_simple_eq_simpleMultiplicities,
    (Linear.homCongr ℂ (Iso.refl _) ((λ_ _).trans (SimpleClasses.dualReprIso x).symm)).finrank_eq,
    finrank_homTo_simple_eq_simpleMultiplicities,SimpleClasses.classOf_repr] at r
  exact r

theorem connected
    (S : Set (SimpleClasses G.V)) (ne : S.Nonempty) (miss : G.unit ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, 0 < fusionCoeff ℂ G.X x y := by
  by_contra! h
  have zero (j : ℕ) (x : SimpleClasses G.V) (hx : x ∈ S) : (fusionMatrix ℂ G.X ^ j) x G.unit = 0 := by
    induction j generalizing x with
    | zero =>
      rw [pow_zero,Matrix.one_apply,ite_eq_right (show x ≠ G.unit by rintro rfl; contradiction)]
    | succ j ih =>
      rw [pow_succ',Matrix.mul_apply]
      refine sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ S
      · rw [ih y hy,mul_zero]
      · rw [fusionMatrix_apply,Nat.eq_zero_of_le_zero (h x hx y hy),zero_mul]
  obtain ⟨x,hx⟩ := ne
  obtain ⟨j,hj⟩ := G.generated x.dual
  exact hj ((G.return_entry x j).symm.trans (zero j x hx))

end

theorem one : G.d G.unit = 1 := by
  exact (frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso (𝟙_ G.V))).trans
    (frobeniusPerronDim_tensorUnit ℂ)

theorem row (x : SimpleClasses G.V) :
    ∑ i, (fusionCoeff ℂ G.X x i : ℝ) * G.d i = (I-1) * G.d x := by
  simp only [d,fusionCoeff_eq_simpleMultiplicities,← frobeniusPerronDim_eq_sum ℂ,
    frobeniusPerronDim_tensorObj,G.dim]

theorem upper (v : SimpleClasses G.V → ℝ) (root : v G.unit = 1)
    (eq : ∀ x, ∑ i, (fusionCoeff ℂ G.X x i : ℝ) * v i = (I-1) * v x) (x : SimpleClasses G.V) :
    v x ≤ G.d x := by
  have hp (y : SimpleClasses G.V) : 0 < G.d y := frobeniusPerronDim_pos_of_simple ℂ _
  let r (y : SimpleClasses G.V) := v y / G.d y
  obtain ⟨a,_,hm⟩ := univ.exists_max_image r ⟨x,mem_univ _⟩
  have h (y) : r y ≤ r a := hm y (mem_univ y)
  by_contra! hx
  have ha : 1 < r a := lt_of_lt_of_le ((one_lt_div (hp x)).mpr hx) (h x)
  have hu : G.unit ∉ {y | r y = r a} := by
    intro t
    have he : r G.unit = r a := t
    rw [← he] at ha
    simp [r,G.one,root] at ha
  obtain ⟨y,hy,i,hi,he⟩ := G.connected _ ⟨a,rfl⟩ hu
  change r y = r a at hy
  have ht : r i < r a := lt_of_le_of_ne (h _) hi
  have t : (I-1)*v y < (I-1)*v y := calc
    _ = _ := (eq y).symm
    _ < ∑ j, r a * ((fusionCoeff ℂ G.X y j : ℝ) * G.d j) :=
      sum_lt_sum (fun j _ => by
        rw [mul_left_comm (r a)]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hp _)).mp (h _)) (by positivity))
        ⟨i,mem_univ _,by
          rw [mul_left_comm (r a)]
          exact mul_lt_mul_of_pos_left ((div_lt_iff₀ (hp _)).mp ht) (by positivity)⟩
    _ = _ := by rw [← mul_sum,G.row,← hy,mul_left_comm,show r y * G.d y = v y from
        div_mul_cancel₀ _ (hp y).ne']
  exact lt_irrefl _ t

theorem unique (v : SimpleClasses G.V → ℝ) (root : v G.unit = 1)
    (eq : ∀ x, ∑ i, (fusionCoeff ℂ G.X x i : ℝ) * v i = (I-1) * v x) (x : SimpleClasses G.V) :
    v x = G.d x := by
  have h := G.upper (fun y => 2*G.d y - v y) (by rw [G.one,root]; norm_num)
    (fun y => by
      simp only [mul_sub, mul_left_comm _ (2:ℝ),sum_sub_distrib,← mul_sum,G.row,eq]) x
  exact le_antisymm (G.upper v root eq x) (by linarith)

theorem descent (K : IntermediateField ℚ ℝ) (hi : I ∈ K) (x : SimpleClasses G.V) : G.d x ∈ K := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:ℝ) ≠ 0)
  let v (y : SimpleClasses G.V) : ℝ := f (G.d y)
  have root : v G.unit = 1 := by simp [v,G.one,hf]
  have eq (y : SimpleClasses G.V) : ∑ i, (fusionCoeff ℂ G.X y i : ℝ) * v i = (I-1) * v y := by
    let a : K := ⟨I-1,K.sub_mem hi K.one_mem⟩
    have e : f (a • G.d y) = a * f (G.d y) := map_smul f a _
    have t : ∑ i, (fusionCoeff ℂ G.X y i : K) * f (G.d i) = a * f (G.d y) := by
      simp only [← nsmul_eq_mul,← map_nsmul]
      rw [← map_sum]
      simp only [nsmul_eq_mul,G.row]
      exact e
    have e' := congrArg (algebraMap K ℝ) t
    simp only [map_sum,map_mul,map_natCast] at e'
    exact e'
  rw [← G.unique v root eq x]
  exact (f _).property

theorem complex_dim (x : SimpleClasses G.V) : (G.d x : ℂ) ∈ ℚ⟮(I:ℂ)⟯ := by
  let f : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have h : f (G.d x) ∈ (ℚ⟮I⟯).map f :=
    ⟨_,G.descent _ (mem_adjoin_simple_self _ _) x,rfl⟩
  rw [adjoin_map,Set.image_singleton] at h
  exact h
