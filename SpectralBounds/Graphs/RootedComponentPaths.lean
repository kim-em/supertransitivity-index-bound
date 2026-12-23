module
public import SpectralBounds.Graphs.RootedComponentWords

/-! Walk counts from the root give the multiplicities of simple
objects in words. In particular the return counts give the box
dimensions used to measure supertransitivity. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Spectral.DimensionGraph

open scoped Classical
variable {V : Type*} {δ : ℝ} (G : DimensionGraph V δ)

/-- Number of walks ending at `r` of a given length, counted with all edge labels. -/
def walkCount (r : V) : ℕ → V → ℕ
  | 0, x => if x = r then 1 else 0
  | n+1, x => ∑ i, walkCount r n (G.target x i)

theorem rooted_walkCount (r : V) (j : ℕ) (x : G.Reachable r) :
    (G.rooted r).walkCount ⟨r, G.root_mem r⟩ j x = G.walkCount r j x.val := by
  induction j generalizing x with
  | zero =>
    rw [walkCount, walkCount]
    by_cases h : x.val = r
    · rw [ite_eq_left (Subtype.ext h), ite_eq_left h]
    · rw [ite_eq_right (fun e => h (congrArg Subtype.val e)), ite_eq_right h]
  | succ j ih =>
    rw [walkCount, walkCount]
    exact Finset.sum_congr rfl fun i _ => ih ((G.rooted r).target x i)

end SpectralBounds.Spectral.DimensionGraph

namespace SpectralBounds.Spectral.ShadedTower

open CategoryTheory MonoidalCategory TauCeti Finset
open scoped Classical
variable {J : Type} {T : Triangle.Cups J} {u : ℝ} (W : ShadedTower T u)

theorem symmetric_strand (x y : J) :
    W.graph.multiplicity x y = W.graph.multiplicity y x := by
  have h := (tensorRightHomLinearEquiv ℂ (T.S.obj x) T.U T.Uᘁ (T.S.obj y)).finrank_eq
  have e : simpleMultiplicities (T.S.obj y ⊗ T.Uᘁ) = simpleMultiplicities (T.S.obj y ⊗ T.U) :=
    simpleMultiplicities_eq_of_iso ((tensorLeft (T.S.obj y)).mapIso T.selfDual)
  rw [finrank_homTo_simple_eq_simpleMultiplicities, finrank_hom_simple_eq_simpleMultiplicities, e] at h
  simp only [Triangle.Words.obj, SimpleClasses.classOf_repr] at h
  exact (T.edge_count x y).trans (h.trans (T.edge_count y x).symm)

/-- In the opposite orientation the same multiplicity is the sum over the outgoing edges. -/
theorem sum_strand (X : T.S.C) (y : J) :
    ∑ i, T.S.mult X (W.graph.target y i) = T.S.mult (X ⊗ T.U) y := by
  change (∑ i, T.S.mult X (T.endpoint y i)) = _
  rw [T.sum_out, ← W.strand_multiplicity]
  let A := T.S.support (T.S.obj y ⊗ T.U)
  let B := T.S.support X
  have zero (z : J) (h : z ∉ A) : W.graph.multiplicity z y = 0 := by
    rw [W.symmetric_strand z y]
    exact (T.edge_count y z).trans (not_ne_iff.mp (mt (T.S.mem _ _).mpr h))
  calc
    _ = ∑ z ∈ A, T.S.mult X z * W.graph.multiplicity z y := by
      apply sum_congr rfl
      intro z _
      rw [W.symmetric_strand z y, show W.graph.multiplicity y z =
        T.S.mult (T.S.obj y ⊗ T.U) z from T.edge_count y z, nsmul_eq_mul, mul_comm, Nat.cast_id]
    _ = ∑ z ∈ A ∪ B, T.S.mult X z * W.graph.multiplicity z y :=
      sum_subset subset_union_left fun z _ h => by rw [zero z h, mul_zero]
    _ = ∑ z ∈ B, T.S.mult X z * W.graph.multiplicity z y :=
      (sum_subset subset_union_right fun z _ h => by
        rw [not_ne_iff.mp (mt (T.S.mem _ _).mpr h), zero_mul]).symm

theorem word_multiplicity (b : Bool) (j : ℕ) (x : J) :
    W.graph.walkCount (W.rootLabel b) j x =
      T.S.mult (FirstSplit.power T (W.seed b) j) x := by
  induction j generalizing x with
  | zero =>
    let := W.simpleSeed b
    rw [FirstSplit.power, DimensionGraph.walkCount, Triangle.Words.mult,
      simpleMultiplicities_simple, Finsupp.single_apply]
    simp only [rootLabel, T.S.label.eq_symm_apply]
  | succ j ih =>
    simp only [DimensionGraph.walkCount, FirstSplit.power, ih, W.sum_strand]

theorem principal_walk_multiplicity (b : Bool) (j : ℕ) (x : W.PrincipalVertex b) :
    (W.principalGraph b).walkCount (W.principalRoot b) j x =
      T.S.mult (FirstSplit.power T (W.seed b) j) x.val :=
  (W.graph.rooted_walkCount _ j x).trans (W.word_multiplicity b j x.val)

theorem principal_root_return (b : Bool) (j : ℕ) :
    (W.principalGraph b).walkCount (W.principalRoot b) (j+j) (W.principalRoot b) =
      FirstSplit.rank T (FirstSplit.power T (W.seed b) j) (FirstSplit.power T (W.seed b) j) := by
  let := W.simpleSeed b
  rw [W.principal_walk_multiplicity, FirstSplit.rank,
    (FirstSplit.bendEquiv T (W.seed b) j j).finrank_eq, finrank_hom_simple_eq_simpleMultiplicities]
  unfold Triangle.Words.mult principalRoot rootLabel
  rw [Equiv.apply_symm_apply]

theorem box_return (j : ℕ) :
    (W.principalGraph true).walkCount (W.principalRoot true) (j+j) (W.principalRoot true) =
      W.box j := W.principal_root_return true j

end SpectralBounds.Spectral.ShadedTower
