module
public import SpectralBounds.Graphs.Components
public import SpectralBounds.Tower.WordGraph
import Mathlib.Logic.Relation

/-! Restrict a locally finite dimension graph to the vertices reachable from a root.
The oriented edges and their multiplicities are inherited without making new choices. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.DimensionGraph

variable {V : Type*} {δ : ℝ} (G : DimensionGraph V δ)

/-- At least one edge joins the two vertices in the indicated direction. -/
def Adjacent (x y : V) : Prop := ∃ i, G.target x i = y

theorem adjacent_iff_multiplicity {V : Type} (G : DimensionGraph V δ) (x y : V) :
    G.Adjacent x y ↔ 0 < G.multiplicity x y := by
  classical
  rw [multiplicity, Finset.card_pos]
  change (∃ i, G.target x i = y) ↔
    (Finset.univ.filter fun i => G.target x i = y).Nonempty
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

theorem Reversal.adjacent_symm {G : DimensionGraph V δ} (J : G.Reversal) :
    Std.Symm G.Adjacent where
  symm x y h := by
    obtain ⟨i, rfl⟩ := h
    have target (p : G.Edge) : G.Adjacent (J.rev p).1 p.1 :=
      ⟨(J.rev p).2, J.tgt p⟩
    simpa only [J.src, DimensionGraph.dst] using target ⟨x, i⟩

/-- Vertex set of the component containing the chosen root. -/
def Reachable (r : V) : Set V := {x | Relation.ReflTransGen G.Adjacent r x}

theorem root_mem (r : V) : r ∈ G.Reachable r := .refl

theorem reachable_step {r x : V} (h : x ∈ G.Reachable r) (i : Fin (G.rank x)) :
    G.target x i ∈ G.Reachable r :=
  Relation.ReflTransGen.tail h ⟨i, rfl⟩

theorem reachable_least {r : V} {S : Set V} (hr : r ∈ S)
    (closed : ∀ x ∈ S, ∀ i, G.target x i ∈ S) :
    G.Reachable r ⊆ S := by
  intro x hx
  change Relation.ReflTransGen G.Adjacent r x at hx
  induction hx with
  | refl => exact hr
  | tail _ h ih =>
    obtain ⟨i, rfl⟩ := h
    exact closed _ ih i

theorem reachable_eq (J : G.Reversal) {r x : V} (h : x ∈ G.Reachable r) :
    G.Reachable x = G.Reachable r := by
  let := J.adjacent_symm
  apply le_antisymm
  · exact G.reachable_least h fun _ hy i => G.reachable_step hy i
  · exact G.reachable_least (symm_of (Relation.ReflTransGen G.Adjacent) h)
      fun _ hy i => G.reachable_step hy i

/-- A walk of specified length, with a choice of outgoing edge at each step. -/
inductive WalkLength (r : V) : ℕ → V → Prop
  | nil : WalkLength r 0 r
  | step {n x} : WalkLength r n x → (i : Fin (G.rank x)) →
      WalkLength r (n+1) (G.target x i)

theorem reachable_iff_walkLength (r x : V) :
    x ∈ G.Reachable r ↔ ∃ n, G.WalkLength r n x := by
  constructor
  · intro h
    change Relation.ReflTransGen G.Adjacent r x at h
    induction h with
    | refl => exact ⟨0, .nil⟩
    | tail _ he ih =>
      obtain ⟨i, rfl⟩ := he
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, .step hn i⟩
  · rintro ⟨n, h⟩
    induction h with
    | nil => exact G.root_mem r
    | step _ i ih => exact G.reachable_step ih i

/-- All the edges at a vertex in the component remain in the component. -/
def rooted (r : V) : DimensionGraph (G.Reachable r) δ where
  d x := G.d x.val
  lower x := G.lower x.val
  rank x := G.rank x.val
  target x i := ⟨G.target x.val i, G.reachable_step x.property i⟩
  dim x := G.dim x.val

def rootedEmbedding (r : V) : (G.rooted r).Component G where
  e := ⟨Subtype.val, Subtype.val_injective⟩
  edges _ := Equiv.refl _
  dst _ _ := rfl

def rootedEdges (r : V) : (G.rooted r).Edge ≃ {e : G.Edge // e.1 ∈ G.Reachable r} where
  toFun e := ⟨⟨e.1.val, e.2⟩, e.1.property⟩
  invFun e := ⟨⟨e.val.1, e.property⟩, e.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem rooted_multiplicity {V : Type} (G : DimensionGraph V δ) (r : V)
    (x y : G.Reachable r) :
    (G.rooted r).multiplicity x y = G.multiplicity x.val y.val := by
  rw [← DimensionGraph.card_between, ← DimensionGraph.card_between]
  apply Nat.card_congr
  exact {
    toFun a := ⟨(G.rootedEdges r a.val).val,
      congrArg Subtype.val a.property.1, congrArg Subtype.val a.property.2⟩
    invFun a := ⟨(G.rootedEdges r).symm ⟨a.val, a.property.1.symm ▸ x.property⟩,
      Subtype.ext a.property.1, Subtype.ext a.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }

/-- Edge reversal restricts to each component. -/
def rootedReversal (r : V) (J : G.Reversal) : (G.rooted r).Reversal := by
  have h (e : G.Edge) : e.1 ∈ G.Reachable r ↔ (J.rev e).1 ∈ G.Reachable r := by
    rw [J.src]
    constructor
    · exact fun he => G.reachable_step he e.2
    · intro he
      have ht := G.reachable_step (show (J.rev e).1 ∈ G.Reachable r from (J.src e).symm ▸ he)
        (J.rev e).2
      rwa [← DimensionGraph.dst, J.tgt] at ht
  refine ⟨(G.rootedEdges r).trans ((J.rev.subtypeEquiv h).trans (G.rootedEdges r).symm), ?_, ?_⟩
  · intro e
    exact Subtype.ext (J.src (G.rootedEdges r e).val)
  · intro e
    exact Subtype.ext (J.tgt (G.rootedEdges r e).val)

/-- From every nonempty finite vertex set in an infinite rooted component,
there is an edge leaving that set. -/
def infiniteRooted (r : V) (J : G.Reversal) (hinf : (G.Reachable r).Infinite) :
    InfiniteGraph (G.Reachable r) δ where
  toDimensionGraph := G.rooted r
  escape S hfin hne := by
    by_contra! closed
    obtain ⟨x, hx⟩ := hne
    have mem : x.val ∈ Subtype.val '' S := ⟨x, hx, rfl⟩
    have c : ∀ a ∈ Subtype.val '' S, ∀ i, G.target a i ∈ Subtype.val '' S := by
      rintro _ ⟨a, ha, rfl⟩ i
      exact ⟨(G.rooted r).target a i, closed a ha i, rfl⟩
    have sub := G.reachable_least mem c
    rw [G.reachable_eq J x.property] at sub
    exact hinf ((hfin.image Subtype.val).subset sub)

end SpectralBounds.Spectral.DimensionGraph
