module
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compressing the shift on a Hankel family. The finite section through
degree N suffices for the first N moments and includes singular Gram matrices. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Finset
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {δ : ℝ} {N : ℕ}

structure Hankel (δ : ℝ) (v : ℕ → H) : Prop where
  pos : 0 < δ
  symm : ∀ i j k l, i+j = k+l → ⟪v i,v j⟫_ℝ = ⟪v k,v l⟫_ℝ
  growth : ∀ j, ‖v j‖ ≤ δ^(j+1)

namespace Hankel

def sectionMap (v : ℕ → H) (N j : ℕ) : (Fin (N+1) → ℝ) →ₗ[ℝ] H where
  toFun a := ∑ i, a i • v (i.val+j)
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' r a := by simp [smul_sum,smul_smul]

variable {v : ℕ → H} (K : Hankel δ v)
include K

theorem move (a b : Fin (N+1) → ℝ) (j k : ℕ) :
    ⟪sectionMap v N j a, sectionMap v N k b⟫_ℝ =
      ⟪sectionMap v N 0 a, sectionMap v N (j+k) b⟫_ℝ := by
  simp only [sectionMap,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [K.symm (l.val+j) (i.val+k) (l.val+0) (i.val+(j+k)) (by omega)]

theorem scale_bound (a : Fin (N+1) → ℝ) (j : ℕ) :
    ‖sectionMap v N j a‖ / δ^j ≤ ∑ i, ‖a i‖ * δ^(i.val+1) := by
  have hp := K.pos
  rw [div_le_iff₀ (by positivity), sum_mul]
  change ‖∑ i, a i • v (i.val+j)‖ ≤ _
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => ?_)
  rw [norm_smul,mul_assoc,← pow_add,show i.val+1+j = i.val+j+1 by omega]
  exact mul_le_mul_of_nonneg_left (K.growth _) (norm_nonneg _)

/-- Tau Ceti's doubling lemma bounds the first shift, including on null vectors. -/
theorem shift_bound (a : Fin (N+1) → ℝ) :
    ‖sectionMap v N 1 a‖ ≤ δ * ‖sectionMap v N 0 a‖ := by
  let r := fun j => ‖sectionMap v N j a‖ / δ^j
  have hp := K.pos
  have hs (j : ℕ) : r j ^ 2 ≤ r 0 * r (j+j) := by
    dsimp only [r]
    rw [div_pow,pow_zero,div_one,pow_add,← sq,← mul_div_assoc,
      div_le_div_iff_of_pos_right (by positivity),← real_inner_self_eq_norm_sq,K.move]
    exact real_inner_le_norm _ _
  have h := TauCeti.apply_one_le_apply_zero_of_sq_le_mul
    (show 0 ≤ r 0 by unfold r; positivity) hs (K.scale_bound a)
  dsimp only [r] at h
  rw [pow_one,pow_zero,div_one,div_le_iff₀ hp,mul_comm] at h
  exact h

theorem same_shift {a b : Fin (N+1) → ℝ} (h : sectionMap v N 0 a = sectionMap v N 0 b) :
    sectionMap v N 1 a = sectionMap v N 1 b := by
  have t := K.shift_bound (a-b)
  rw [map_sub,map_sub,h,sub_self,norm_zero,mul_zero] at t
  exact sub_eq_zero.mp (norm_le_zero_iff.mp t)

omit K in
theorem single (i : Fin (N+1)) (j : ℕ) :
    sectionMap v N j (Pi.single i 1) = v (i.val+j) := by
  simp [sectionMap,Pi.single_apply,ite_smul]

/-- The compression of the shift to the first N+1 vectors is symmetric,
has norm at most δ, and realizes all the required powers at the first vector. -/
theorem compress (N : ℕ) :
    let U := (sectionMap v N 0).range
    ∃ (T : U →ₗ[ℝ] U) (p : U), T.IsSymmetric ∧ (∀ z, ‖T z‖ ≤ δ*‖z‖) ∧
      ∀ j ≤ N, ((T^j) p : H) = v j := by
  let A := sectionMap v N 0
  let B := sectionMap v N 1
  let U := A.range
  have mem (j) (hj : j ≤ N) : v j ∈ U :=
    ⟨Pi.single (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (N+1)) 1,single _ 0⟩
  obtain ⟨R,hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have rep (x : U) : A (R x) = (x:H) := congrArg Subtype.val (LinearMap.congr_fun hR x)
  let T := U.orthogonalProjectionOnto.toLinearMap.comp (B.comp R)
  let p : U := ⟨v 0,mem 0 (Nat.zero_le _)⟩
  refine ⟨T,p,?_,?_,?_⟩
  · intro x y
    change ⟪U.orthogonalProjectionOnto (B (R x)), y⟫_ℝ =
      ⟪x, U.orthogonalProjectionOnto (B (R y))⟫_ℝ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,← rep x,← rep y]
    exact K.move _ _ 1 0
  · intro z
    have hb : ‖B (R z)‖ ≤ δ * ‖A (R z)‖ := K.shift_bound _
    rw [rep] at hb
    exact (U.norm_orthogonalProjectionOnto_apply_le _).trans hb
  · intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := ih (by omega)
      let i : Fin (N+1) := ⟨j,by omega⟩
      have eq : A (R ((T^j) p)) = A (Pi.single i 1) :=
        (rep _).trans (h.trans (single i 0).symm)
      have hB : B (R ((T^j) p)) = v (j+1) := (K.same_shift eq).trans (single i 1)
      rw [pow_succ']
      change U.starProjection (B (R ((T^j) p))) = _
      rw [hB]
      exact U.starProjection_eq_self_iff.mpr (mem _ hj)
