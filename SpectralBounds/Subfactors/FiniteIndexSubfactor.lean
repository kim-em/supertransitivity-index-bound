module
public import SpectralBounds.SubfactorTheorems

/-! Properties of the trace-preserving expectation and finite right frames. -/
@[expose] public section
noncomputable section
namespace SpectralBounds

open TauCeti Finset

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace FiniteIndexSubfactor
variable (S : FiniteIndexSubfactor H)

def inclusion : S.N.alg.toStarSubalgebra →⋆ₐ[ℂ] S.M.alg.toStarSubalgebra :=
  StarSubalgebra.inclusion S.le

theorem trace_inclusion (x : S.N.alg.toStarSubalgebra) :
    S.M.trace (S.inclusion x) = S.N.trace x := by
  exact (S.preserve (S.inclusion x)).symm.trans
    (congrArg S.N.trace (S.E.map_inclusion x))

/-- The expectation viewed as a projection on the ambient algebra. -/
def expectation : S.M.alg.toStarSubalgebra →ₗ[ℂ] S.M.alg.toStarSubalgebra :=
  S.inclusion.toLinearMap.comp S.E.toPositiveLinearMap.toLinearMap

theorem expectation_apply (x : S.M.alg.toStarSubalgebra) :
    S.expectation x = S.inclusion (S.E x) := rfl

theorem expectation_mem (x : S.M.alg.toStarSubalgebra) :
    (S.expectation x).val ∈ S.N.alg := (S.E x).property

theorem expectation_inclusion (x : S.N.alg.toStarSubalgebra) :
    S.expectation (S.inclusion x) = S.inclusion x :=
  congrArg S.inclusion (S.E.map_inclusion x)

theorem trace_expectation (x : S.M.alg.toStarSubalgebra) :
    S.M.trace (S.expectation x) = S.M.trace x :=
  (S.trace_inclusion (S.E x)).trans (S.preserve x)

theorem expectation_star (x : S.M.alg.toStarSubalgebra) :
    S.expectation (star x) = star (S.expectation x) := by
  rw [expectation_apply, expectation_apply, map_star S.E, map_star S.inclusion]

theorem expectation_mul_inclusion (x : S.M.alg.toStarSubalgebra) (y : S.N.alg.toStarSubalgebra) :
    S.expectation (x * S.inclusion y) = S.expectation x * S.inclusion y := by
  rw [expectation_apply, expectation_apply, inclusion, S.E.map_mul_right, map_mul]

theorem expectation_inclusion_mul (x : S.N.alg.toStarSubalgebra) (y : S.M.alg.toStarSubalgebra) :
    S.expectation (S.inclusion x * y) = S.inclusion x * S.expectation y := by
  rw [expectation_apply, expectation_apply, inclusion, S.E.map_mul_left, map_mul]

def IsRightFrame {ι : Type*} [Fintype ι] (v : ι → S.M.alg.toStarSubalgebra) : Prop :=
  ∀ x, (∑ i, v i * S.expectation (star (v i) * x)) = x

theorem frame_isRightFrame : S.IsRightFrame S.frame := S.reconstruct

theorem left_frame {ι : Type*} [Fintype ι] {v : ι → S.M.alg.toStarSubalgebra}
    (h : S.IsRightFrame v) (x : S.M.alg.toStarSubalgebra) :
    ∑ i, S.expectation (x * v i) * star (v i) = x := by
  have e := congrArg star (h (star x))
  simpa only [star_sum, star_mul, ← S.expectation_star, star_star] using e

/-- The sum of the frame elements times their adjoints is independent
of the choice of finite right frame. -/
theorem frame_sum_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : ι → S.M.alg.toStarSubalgebra} {w : κ → S.M.alg.toStarSubalgebra}
    (hv : S.IsRightFrame v) (hw : S.IsRightFrame w) :
    (∑ i, v i * star (v i)) = ∑ j, w j * star (w j) := by
  calc
    _ = ∑ i, v i * (∑ j, S.expectation (star (v i) * w j) * star (w j)) :=
      sum_congr rfl fun i _ => congrArg (v i * ·) (S.left_frame hw (star (v i))).symm
    _ = ∑ j, (∑ i, v i * S.expectation (star (v i) * w j)) * star (w j) := by
      simp only [mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    _ = _ := sum_congr rfl fun j _ => congrArg (· * star (w j)) (hv (w j))

private theorem trace_frame_sum {κ : Type*} [Fintype κ] (w : κ → S.M.alg.toStarSubalgebra) :
    ∑ i, S.M.trace (star (w i) * w i) = S.M.trace (∑ i, w i * star (w i)) := by
  rw [map_sum]
  exact sum_congr rfl fun i _ => S.M.state.mul_comm _ _

theorem index_eq_of_frame {ι : Type*} [Fintype ι] {v : ι → S.M.alg.toStarSubalgebra}
    (hv : S.IsRightFrame v) :
    S.index = (∑ i, S.M.trace (star (v i) * v i)).re := by
  rw [index, S.trace_frame_sum S.frame, S.trace_frame_sum v, S.frame_sum_eq S.frame_isRightFrame hv]

end FiniteIndexSubfactor

end SpectralBounds
