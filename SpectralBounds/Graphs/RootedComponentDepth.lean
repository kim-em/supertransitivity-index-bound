module
public import SpectralBounds.Graphs.RootedComponent
public import SpectralBounds.Graphs.Colouring

/-! Distance from the root is the first length at which a vertex
occurs. Finite depth is equivalent to a finite vertex set. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.DimensionGraph

open scoped Classical
variable {V : Type*} {δ : ℝ} (G : DimensionGraph V δ) (r : V)

def level (x : G.Reachable r) : ℕ :=
  Nat.find ((G.reachable_iff_walkLength r x.val).mp x.property)

theorem level_walk (x : G.Reachable r) :
    G.WalkLength r (G.level r x) x.val := by
  unfold level
  exact Nat.find_spec ((G.reachable_iff_walkLength r x.val).mp x.property)

theorem level_le (x : G.Reachable r) {n : ℕ} (h : G.WalkLength r n x.val) :
    G.level r x ≤ n := Nat.find_min' _ h

@[simp]
theorem level_root : G.level r ⟨r, G.root_mem r⟩ = 0 :=
  Nat.eq_zero_of_le_zero (G.level_le r _ .nil)

theorem level_eq_zero (x : G.Reachable r) : G.level r x = 0 ↔ x.val = r := by
  constructor
  · obtain ⟨x, hx⟩ := x
    intro h
    have e := G.level_walk r ⟨x, hx⟩
    rw [h] at e
    change G.WalkLength r 0 x at e
    cases e
    rfl
  · rintro h
    have h' : x = ⟨r, G.root_mem r⟩ := Subtype.ext h
    rw [h', level_root]

theorem level_le_succ {x y : G.Reachable r} (h : G.Adjacent x.val y.val) :
    G.level r y ≤ G.level r x + 1 := by
  obtain ⟨i, hi⟩ := h
  exact G.level_le r y (hi ▸ DimensionGraph.WalkLength.step (G.level_walk r x) i)

theorem colour_walkLength (C : Colouring G) {n x} (h : G.WalkLength r n x) :
    C.side x = if Even n then C.side r else !(C.side r) := by
  induction h with
  | nil => simp
  | @step n x _ i ih =>
    rw [C.edge, ih]
    by_cases h : Even n <;> simp [Nat.even_add_one, h]

theorem level_adjacent (C : Colouring G) (J : G.Reversal) {x y : G.Reachable r}
    (h : G.Adjacent x.val y.val) :
    G.level r y = G.level r x + 1 ∨ G.level r x = G.level r y + 1 := by
  have hy := G.level_le_succ r h
  have hx := G.level_le_succ r (J.adjacent_symm.symm _ _ h)
  have hn : G.level r x ≠ G.level r y := by
    intro he
    have a := G.colour_walkLength r C (G.level_walk r x)
    have b := G.colour_walkLength r C (G.level_walk r y)
    rw [he, ← b] at a
    obtain ⟨i, hi⟩ := h
    rw [← hi, C.edge] at a
    cases e : C.side x.val <;> simp [e] at a
  omega

/-- Vertices which occur at a given exact word length. -/
def reachedAt : ℕ → Finset V
  | 0 => {r}
  | n+1 => (reachedAt n).biUnion fun x => Finset.univ.image (G.target x)

theorem mem_reachedAt (n : ℕ) (x : V) : x ∈ G.reachedAt r n ↔ G.WalkLength r n x := by
  induction n generalizing x with
  | zero =>
    rw [reachedAt, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact .nil
    · intro h
      cases h
      rfl
  | succ n ih =>
    simp only [reachedAt, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, ih]
    constructor
    · rintro ⟨x, hx, i, rfl⟩
      exact .step hx i
    · intro h
      cases h with
      | step hx i => exact ⟨_, hx, i, rfl⟩

theorem finite_iff_level_bounded :
    (G.Reachable r).Finite ↔ ∃ n, ∀ x : G.Reachable r, G.level r x ≤ n := by
  constructor
  · intro h
    let : Finite (G.Reachable r) := h
    let := Fintype.ofFinite (G.Reachable r)
    exact ⟨Finset.univ.sup (G.level r), fun x => Finset.le_sup (Finset.mem_univ x)⟩
  · rintro ⟨n, hn⟩
    let D := (Finset.range (n+1)).biUnion (G.reachedAt r)
    refine D.finite_toSet.subset fun x hx => ?_
    exact Finset.mem_biUnion.mpr ⟨G.level r ⟨x, hx⟩,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hn ⟨x, hx⟩)),
      (G.mem_reachedAt r _ x).mpr (G.level_walk r ⟨x, hx⟩)⟩

end SpectralBounds.Spectral.DimensionGraph
