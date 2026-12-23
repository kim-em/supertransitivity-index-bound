module
public import SpectralBounds.Positivity.SimpleBlocks
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Ring

/-! Coordinates of invariant vectors. The first index records the entire
ordered list of exposed legs, so distinct lists are orthogonal. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.Triangle
open Matrix Finset Real
open scoped InnerProductSpace Classical ComplexConjugate
variable {ι : Type}

abbrev RowSpace (ι : Type) := lp (fun _ : List ι × ι × ℕ × ℕ => ℂ) 2

def blockVector {a b : ℕ} (p : List ι) (z : ι) (d : ℝ) (m : Matrix (Fin a) (Fin b) ℂ) :
    RowSpace ι :=
  ∑ i, ∑ j, lp.single 2 (p,z,i.val,j.val) ((√d : ℂ) * m i j)

theorem block_orth {a b c e : ℕ} {p q : List ι} {z t : ι} (h : p ≠ q ∨ z ≠ t)
    (d r : ℝ) (m : Matrix (Fin a) (Fin b) ℂ) (n : Matrix (Fin c) (Fin e) ℂ) :
    ⟪blockVector p z d m,blockVector q t r n⟫_ℂ = 0 := by
  simp only [blockVector,sum_inner,inner_sum,lp.inner_single_left,lp.single_apply,Pi.single_apply]
  rcases h with h|h <;> simp [h]

theorem block_inner {a b : ℕ} (p : List ι) (z : ι) (d : ℝ) (hd : 0 < d)
    (m n : Matrix (Fin a) (Fin b) ℂ) :
    ⟪blockVector p z d m,blockVector p z d n⟫_ℂ = (d : ℂ) * (n * mᴴ).trace := by
  simp only [blockVector,sum_inner,inner_sum,lp.inner_single_left,lp.single_apply,
    Pi.single_apply,Prod.mk.injEq,true_and,Fin.val_inj,Matrix.trace,diag_apply,
    Matrix.mul_apply,conjTranspose_apply,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · have e : (√d : ℂ)^2 = (d : ℂ) := by rw [← Complex.ofReal_pow,sq_sqrt hd.le]
      simp [RCLike.inner_apply]
      rw [← e]
      ring
    · intro k _ hk; simp [hk]
    · simp
  · intro k _ hk; simp [hk]
  · simp

namespace Words
variable (S : Words ι) (b : S.Bases)
open CategoryTheory MonoidalCategory

def pack {p : List ι} (v : 𝟙_ S.C ⟶ S.bundle p) : RowSpace ι :=
  ∑ z ∈ S.support (𝟙_ S.C), blockVector p z (S.d z) (S.blocks b v z)

theorem pack_orth {p q : List ι} (h : p ≠ q) (v : 𝟙_ S.C ⟶ S.bundle p)
    (w : 𝟙_ S.C ⟶ S.bundle q) : ⟪S.pack b v,S.pack b w⟫_ℂ = 0 := by
  simp only [pack,sum_inner,inner_sum,block_orth (Or.inl h),sum_const_zero]

theorem pack_inner {p : List ι} (v w : 𝟙_ S.C ⟶ S.bundle p) :
    ⟪S.pack b v,S.pack b w⟫_ℂ =
      tr S.d (fun z => S.blocks b w z * (S.blocks b v z)ᴴ) := by
  simp only [pack,sum_inner,inner_sum,tr]
  rw [tsum_eq_sum (s := S.support (𝟙_ S.C))]
  · refine sum_congr rfl fun z hz => ?_
    rw [sum_eq_single z,block_inner _ _ _ (S.pos z)]
    · intro t _ ht
      apply block_orth
      right
      exact ht
    · exact fun h => (h hz).elim
  · intro z hz
    have : IsEmpty (Fin (S.mult (𝟙_ S.C) z)) := by
      rw [not_ne_iff.mp (mt (S.mem _ _).mpr hz)]
      infer_instance
    simp [Matrix.trace]
end Words
end SpectralBounds.Spectral.Triangle
