module
public import SpectralBounds.Subfactors.SubfactorInputs
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-! Counts near the free end of a path attached to a finite multigraph.
A walk of length at most the length of the path can reach the
attachment vertex only on its last step. -/
@[expose] public section
noncomputable section

namespace SpectralBounds
open Finset SimpleGraph TauCeti
open scoped Classical

/-- Attach the new vertices `0, …, r-1` to the vertex `a` of a graph on `V`. -/
def attachedEdges {V : Type} (edge : V → V → ℕ) (a : V) (r : ℕ) : Fin r ⊕ V → Fin r ⊕ V → ℕ
  | .inl i, .inl j => if (i:ℕ)+1 = (j:ℕ) ∨ (j:ℕ)+1 = (i:ℕ) then 1 else 0
  | .inl i, .inr y => if (i:ℕ)+1 = r ∧ y = a then 1 else 0
  | .inr x, .inl j => if (j:ℕ)+1 = r ∧ x = a then 1 else 0
  | .inr x, .inr y => edge x y

/-- The path includes the attachment vertex, at position `r`. -/
def attachedLine {V : Type} (a : V) (r : ℕ) : Fin (r+1) ↪ Fin r ⊕ V where
  toFun i := if hi : (i:ℕ) < r then .inl ⟨i,hi⟩ else .inr a
  inj' := by
    intro i j h
    dsimp only at h
    split_ifs at h with hi hj hj
    · exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) (Sum.inl.inj h))
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)

namespace SubfactorData
variable (D : SubfactorData) {V : Type} {b : Bool} {r : ℕ}
  {edge : V → V → ℕ} {a : V}

/-- A presentation of one principal graph as a finite core with an attached path. -/
structure AttachedPath (b : Bool) {V : Type} (edge : V → V → ℕ) (a : V) (r : ℕ) where
  labels : Fin r ⊕ V ≃ D.Vertex b
  root : labels (attachedLine a r 0) = D.root b
  edges : ∀ x y, D.edges b (labels x) (labels y) = attachedEdges edge a r x y

namespace AttachedPath
variable {D} (P : D.AttachedPath b edge a r)

def line : Fin (r+1) ↪ D.Vertex b := (attachedLine a r).trans P.labels.toEmbedding

theorem line_root : P.line 0 = D.root b := P.root

theorem line_edges (i j : Fin (r+1)) (hi : (i:ℕ) < r) :
    D.edges b (P.line i) (P.line j) = ((pathGraph (r+1)).adjMatrix ℕ) i j := by
  change D.edges b (P.labels (attachedLine a r i)) (P.labels (attachedLine a r j)) = _
  rw [P.edges]
  simp only [adjMatrix_apply, pathGraph_adj, attachedLine, Function.Embedding.coeFn_mk, dite_eq_left hi]
  by_cases hj : (j:ℕ) < r
  · simp [hj, attachedEdges]
  · have h : (j:ℕ) = r := by have := j.isLt; omega
    have h₂ : ¬ r+1 = (i:ℕ) := by omega
    simp [attachedEdges, h, h₂]

theorem line_outside (i : Fin (r+1)) (hi : (i:ℕ) < r) {y : D.Vertex b}
    (hy : y ∉ Set.range P.line) : D.edges b (P.line i) y = 0 := by
  obtain ⟨z, rfl⟩ := P.labels.surjective y
  change D.edges b (P.labels (attachedLine a r i)) (P.labels z) = _
  rw [P.edges]
  simp only [attachedLine, Function.Embedding.coeFn_mk, dite_eq_left hi]
  cases z with
  | inl k =>
    apply (hy ?_).elim
    refine ⟨⟨k, Nat.lt_succ_of_lt k.isLt⟩, ?_⟩
    change P.labels (attachedLine a r ⟨k, _⟩) = _
    simp [attachedLine, k.isLt]
  | inr x =>
    have hx : x ≠ a := by
      intro hxa
      subst x
      apply hy
      refine ⟨Fin.last r, ?_⟩
      change P.labels (attachedLine a r (Fin.last r)) = _
      simp [attachedLine]
    simp [attachedEdges, hx]

include P in
theorem box_one (hr : 0 < r) (standard : D.HasStandardInvariant) : D.box 1 = 1 := by
  let x := P.line ⟨1, by omega⟩
  have hcount (y : D.Vertex b) : D.edges b (D.root b) y = if y = x then 1 else 0 := by
    rw [← P.line_root]
    by_cases hy : y ∈ Set.range P.line
    · obtain ⟨j, rfl⟩ := hy
      rw [P.line_edges _ _ (by simpa)]
      simp only [adjMatrix_apply, pathGraph_adj, Fin.val_zero, zero_add, x,
        P.line.injective.eq_iff, Fin.ext_iff, Nat.succ_ne_zero, or_false]
      by_cases h : (j:ℕ) = 1 <;> simp [h, eq_comm]
    · rw [P.line_outside _ (by simpa) hy, ite_eq_right]
      exact fun h => hy ⟨_, h.symm⟩
  rw [standard.box_one_edges b]
  simp_rw [hcount]
  rw [finsum_eq_sum_of_support_subset (s := {x})]
  · simp
  · intro y hy
    by_contra h
    exact hy (by simp [show y ≠ x by simpa using h])

section Degree
variable [Fintype V]

/-- This bound only depends on the finite graph to which the path is attached. -/
def degreeBound (edge : V → V → ℕ) : ℕ := max 2 ((Finset.univ.sup fun x => ∑ y, edge x y) + 1)

theorem attached_sum_le (z : Fin r ⊕ V) :
    ∑ w, attachedEdges edge a r z w ≤ degreeBound edge := by
  rw [Fintype.sum_sum_type]
  cases z with
  | inl i =>
    have hpath :
        ∑ j : Fin r, attachedEdges edge a r (.inl i) (.inl j) =
          (if 0 < (i:ℕ) then 1 else 0) + (if (i:ℕ)+1 < r then 1 else 0) := by
      have h := (pathGraph r).adjMatrix_mulVec_const_apply (α := ℕ) (a := 1) (v := i)
      rw [mul_one, degree_pathGraph] at h
      simpa [Matrix.mulVec, dotProduct, adjMatrix_apply, pathGraph_adj, attachedEdges] using h
    rw [hpath]
    by_cases he : (i:ℕ)+1 = r
    · simp only [attachedEdges, he, true_and, lt_self_iff_false, ite_false]
      rw [sum_ite_eq', ite_eq_left (mem_univ a)]
      exact le_trans (by split_ifs <;> omega) (le_max_left _ _)
    · have hn : (i:ℕ)+1 < r := by have := i.isLt; omega
      simp only [attachedEdges, he, false_and, ite_false, sum_const_zero, add_zero, ite_eq_left hn]
      exact le_trans (by split_ifs <;> omega) (le_max_left _ _)
  | inr x =>
    have h : (∑ i : Fin r, attachedEdges edge a r (.inr x) (.inl i)) ≤ 1 := by
      by_cases hr : 0 < r
      · let j : Fin r := ⟨r-1, by omega⟩
        rw [sum_eq_single j]
        · change (if (j:ℕ)+1 = r ∧ x = a then 1 else 0 : ℕ) ≤ 1
          split_ifs <;> omega
        · intro i _ hi
          have hn : (i:ℕ)+1 ≠ r := fun h => hi (Fin.ext (by dsimp [j]; omega))
          simp [attachedEdges, hn]
        · simp
      · have er : r = 0 := by omega
        subst r
        simp
    calc
      _ ≤ 1 + ∑ y, edge x y := add_le_add h le_rfl
      _ ≤ _ := by
        rw [add_comm]
        exact (Nat.add_le_add_right (Finset.le_sup (f := fun x => ∑ y, edge x y) (mem_univ x)) _).trans
          (le_max_right _ _)

end Degree

end AttachedPath
end SubfactorData
end SpectralBounds
