module
public import SpectralBounds.InclusionBounds
public import SpectralBounds.Graphs.SubfactorPathApplication

/-! The adjacency and attached-path bounds for principal graphs of a concrete inclusion. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.TowerOf

open Spectral Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : FiniteIndexSubfactor H} (P : TowerOf S)
  (construction : StandardInvariantConstruction) (hi : 4 < S.index)

abbrev VertexSpace (b : Bool) := Space (P.tower.Vertex b) ℂ

theorem tower_index_gt (construction : StandardInvariantConstruction) (hi : 4 < S.index) : 4 < P.tower.data.index := by
  rwa [P.index_eq construction]

theorem box_one_of_first {s : ℕ} (first : P.tower.First s) (hs : 1 ≤ s) :
    P.tower.box 1 = 1 := by
  simpa using first.1 1 hs

/-- The bounded adjacency of either Jones principal graph of an irreducible inclusion. -/
def adjacency (construction : StandardInvariantConstruction) (hi : 4 < S.index) (hbox : P.tower.box 1 = 1) (b : Bool) :
    P.VertexSpace b →L[ℂ] P.VertexSpace b :=
  P.tower.data.adjacency (tower_index_gt P construction hi) hbox (P.standard construction) b

theorem adjacency_apply (hbox : P.tower.box 1 = 1) (b : Bool)
    (f : P.VertexSpace b) (x : P.tower.Vertex b) :
    P.adjacency construction hi hbox b f x = ∑' y, (P.tower.edges b x y : ℂ) * f y :=
  P.tower.data.adjacency_apply (tower_index_gt P construction hi) hbox (P.standard construction) b f x

theorem spectral_comparison (small : SmallIndexClassification)
    {s : ℕ} (first : P.tower.First s) (hs : 29 ≤ s) (b : Bool)
    {u v t : ℝ} (hu : 0 ≤ u) (eq : 2 * cosh u = √S.index)
    (ht : t ∈ spectrum ℝ (P.adjacency construction hi (P.box_one_of_first first (by omega)) b))
    (lo : 2 < |t|) (upper : |t| < √S.index) (he : |t| = 2 * cosh v) :
    2 * v ≤ (1 + 28 / (s : ℝ)) * u := by
  rw [← P.index_eq construction] at eq upper
  exact P.tower.data.spectral_comparison (tower_index_gt P construction hi)
    (P.classification construction small) (P.standard construction) first hs b hu eq ht lo upper he

theorem spectral_relative (small : SmallIndexClassification)
    {s : ℕ} (first : P.tower.First s) (hs : 29 ≤ s) (b : Bool) {t : ℝ}
    (ht : t ∈ spectrum ℝ (P.adjacency construction hi (P.box_one_of_first first (by omega)) b))
    (upper : t ^ 2 < S.index) :
    t ^ 2 ≤ relativeWidth S.index s * √S.index := by
  rw [← P.index_eq construction] at upper ⊢
  exact P.tower.data.spectral_relative (tower_index_gt P construction hi)
    (P.classification construction small) (P.standard construction) first hs b ht upper

theorem spectral_norm (small : SmallIndexClassification)
    {s : ℕ} (first : P.tower.First s) (hs : 29 ≤ s) (b : Bool)
    (infinite : ¬ P.FiniteDepth) {u : ℝ} (hu : 0 ≤ u) (eq : 2 * cosh u = √S.index) :
    ‖P.adjacency construction hi (P.box_one_of_first first (by omega)) b‖ ≤
        2 * cosh ((1 + 28 / (s : ℝ)) * u / 2) ∧
      2 * cosh ((1 + 28 / (s : ℝ)) * u / 2) < √S.index := by
  rw [← P.index_eq construction] at eq ⊢
  exact P.tower.data.spectral_norm (tower_index_gt P construction hi)
    (P.classification construction small) (P.standard construction) first hs b infinite hu eq

section AttachedPath
variable {b : Bool} {V : Type} [Fintype V] {edge : V → V → ℕ} {a : V} {r : ℕ}
  (path : P.tower.data.AttachedPath b edge a r)
include path construction hi

theorem attached_path_le_first {s : ℕ} (first : P.tower.First s) : r ≤ s :=
  path.length_le_first (tower_index_gt P construction hi) (P.standard construction) first

theorem attached_path_index_le (hr : 0 < r) : S.index ≤ (SubfactorData.AttachedPath.degreeBound edge : ℝ) ^ 2 := by
  rw [← P.index_eq construction]
  exact path.index_le (tower_index_gt P construction hi) hr (P.standard construction)

/-- A bound on the attached path length in terms of the finite core alone. -/
theorem attached_path_bound (small : SmallIndexClassification) :
    (r : ℝ) + 1 < exp (6 * (SubfactorData.AttachedPath.degreeBound edge : ℝ) ^ 2) :=
  path.length_bound (tower_index_gt P construction hi)
    (P.classification construction small) (P.standard construction)

end AttachedPath
end SpectralBounds.TowerOf
