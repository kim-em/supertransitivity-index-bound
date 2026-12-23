module
public import SpectralBounds.Graphs.AttachedPath

/-! The first `r` rows of path counts from the root are the ballot
counts, independent of the graph beyond the attachment. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.SubfactorData

open Finset SimpleGraph TauCeti
open scoped Classical

variable (D : SubfactorData) (b : Bool)

def edgeMatrix : Matrix (D.Vertex b) (D.Vertex b) ℕ := Matrix.of (D.edges b)

namespace AttachedPath
variable {D b} {V : Type} {edge : V → V → ℕ} {a : V} {r : ℕ}
  (P : D.AttachedPath b edge a r)

section Finite
variable [Fintype (D.Vertex b)]

private theorem sum_line {A : Type*} [AddCommMonoid A] (f : D.Vertex b → A)
    (h : ∀ y ∉ Set.range P.line, f y = 0) :
    ∑ y, f y = ∑ i, f (P.line i) := by
  classical
  rw [← Finset.sum_image P.line.injective.injOn]
  exact (Finset.sum_subset (subset_univ _) fun y _ hy => h y (by simpa using hy)).symm

theorem pow_row (n : ℕ) (hn : n ≤ r) (x : D.Vertex b) :
    ((D.edgeMatrix b)^n) (D.root b) x =
      Function.extend P.line (((pathGraph (r+1)).adjMatrix ℕ ^ n) 0) 0 x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_zero, ← P.line_root]
    by_cases hx : x ∈ Set.range P.line
    · obtain ⟨i, rfl⟩ := hx
      rw [P.line.injective.extend_apply, Matrix.one_apply, Matrix.one_apply,
        P.line.injective.eq_iff]
      split_ifs <;> rfl
    · rw [Function.extend_apply' _ _ _ hx, Matrix.one_apply]
      exact ite_eq_right (fun h => hx ⟨_, h⟩)
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih (by omega)]
    rw [P.sum_line _ (fun y hy => by rw [Function.extend_apply' _ _ _ hy, Pi.zero_apply, zero_mul])]
    simp_rw [P.line.injective.extend_apply]
    have hz (i : Fin (r+1)) (hi : ¬(i:ℕ) < r) :
        (((pathGraph (r+1)).adjMatrix ℕ)^n) 0 i = 0 := by
      rw [pathGraph_adjMatrix_pow_apply_zero_eq_halfCount (by have := i.isLt; omega)]
      exact halfCount_eq_zero_of_lt (by omega)
    by_cases hx : x ∈ Set.range P.line
    · obtain ⟨j, rfl⟩ := hx
      rw [P.line.injective.extend_apply, pow_succ, Matrix.mul_apply]
      exact sum_congr rfl fun i _ => by
        by_cases hi : (i:ℕ) < r
        · rw [edgeMatrix, Matrix.of_apply, P.line_edges _ _ hi]
        · rw [hz i hi, zero_mul, zero_mul]
    · rw [Function.extend_apply' _ _ _ hx, Pi.zero_apply]
      apply sum_eq_zero
      intro i _
      by_cases hi : (i:ℕ) < r
      · rw [edgeMatrix, Matrix.of_apply, P.line_outside i hi hx, mul_zero]
      · rw [hz i hi, zero_mul]

include P in
theorem return_count (n : ℕ) (hn : n ≤ r) (h : (D.edgeMatrix b).IsSymm) :
    ((D.edgeMatrix b)^(n+n)) (D.root b) (D.root b) = catalan n := by
  rw [pow_add, Matrix.mul_apply]
  calc
    _ = ∑ x, ((D.edgeMatrix b)^n) (D.root b) x ^ 2 := by
      exact sum_congr rfl fun x _ => by rw [(h.pow n).apply (D.root b) x, pow_two]
    _ = ∑ i : Fin (r+1), (((pathGraph (r+1)).adjMatrix ℕ)^n) 0 i ^ 2 := by
      simp_rw [P.pow_row n hn]
      rw [P.sum_line _ (fun y hy => by
        rw [Function.extend_apply' _ _ _ hy, Pi.zero_apply, zero_pow (by decide)])]
      simp_rw [P.line.injective.extend_apply]
    _ = _ := by
      simpa only [adjMatrix_pow_apply_eq_card_walk, Nat.cast_id] using
        sum_sq_card_walk_length_pathGraph hn

end Finite
end AttachedPath
end SpectralBounds.SubfactorData
