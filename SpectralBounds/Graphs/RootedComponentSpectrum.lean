module
public import SpectralBounds.Graphs.RootedComponentWords
public import SpectralBounds.Assembly.Statements

/-! The spectral comparison and the infinite-depth norm estimate on
each rooted graph. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.ShadedWords

open Real
local instance {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] :
    InnerProductSpace ℝ Y := InnerProductSpace.complexToReal

variable {J : Type} {T : Triangle.Cups J} {u : ℝ} {s : ℕ}
  (W : ShadedWords T u s)

def principalReversal (b : Bool) : (W.toShadedTower.principalGraph b).Reversal :=
  W.graph.rootedReversal (W.toShadedTower.rootLabel b) W.words.reversal

abbrev principalAdjacency (b : Bool) : Space (W.toShadedTower.PrincipalVertex b) ℂ →L[ℂ]
    Space (W.toShadedTower.PrincipalVertex b) ℂ :=
  (W.principalReversal b).adjacency (mul_pos (by norm_num) (cosh_pos u))

theorem principal_spectrum_subset (b : Bool) :
    spectrum ℝ (W.principalAdjacency b) ⊆ spectrum ℝ W.words.model.A :=
  (W.toShadedTower.principalEmbedding b).spectrum_subset W.words.reversal W.words.model.adj
    ((W.principalReversal b).apply _) ((W.principalReversal b).selfAdjoint _)

theorem principal_comparison (b : Bool) (hs : 29 ≤ s) (hq : 17/10 ≤ exp u)
    {v t : ℝ} (ht : t ∈ spectrum ℝ (W.principalAdjacency b)) (lo : 2 < |t|)
    (hi : |t| < 2*cosh u) (he : |t| = 2*cosh v) :
    2*v ≤ (1+28/(s:ℝ))*u :=
  W.words.model.comparison hs hq (W.principal_spectrum_subset b ht) lo hi he

theorem principal_squared (b : Bool) (hs : 29 ≤ s) (hq : 17/10 ≤ exp u)
    {t : ℝ} (ht : t ∈ spectrum ℝ (W.principalAdjacency b)) (hne : |t| ≠ 2*cosh u) :
    t^2 ≤ 2+2*cosh ((1+28/(s:ℝ))*u) :=
  W.words.model.squared hs hq t (W.principal_spectrum_subset b ht) hne

theorem principal_relative (b : Bool) (hs : 29 ≤ s) {I : ℝ}
    (hi : 21/4 ≤ I) (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    {t : ℝ} (ht : t ∈ spectrum ℝ (W.principalAdjacency b)) (hlt : t^2 < I) :
    t^2 ≤ relativeWidth I s * √I :=
  W.words.model.relative hs hi hu eq (W.principal_spectrum_subset b ht) hlt

theorem principal_infinite_of_unbounded (b : Bool) (h : T.unbounded) :
    (W.graph.Reachable (W.toShadedTower.rootLabel b)).Infinite := by
  intro hf
  obtain ⟨x, hx, i, hi⟩ := W.words.escape h _ hf ⟨_, W.graph.root_mem _⟩
  exact hi (W.graph.reachable_step hx i)

theorem principal_infinite_iff_unbounded (b : Bool) :
    (W.graph.Reachable (W.toShadedTower.rootLabel b)).Infinite ↔ T.unbounded :=
  ⟨fun h => W.toShadedTower.unbounded_iff_infinite_component.mpr ⟨b, h⟩,
    W.principal_infinite_of_unbounded b⟩

theorem principal_norm (b : Bool) (hs : 29 ≤ s) (hq : 17/10 ≤ exp u)
    (h : (W.graph.Reachable (W.toShadedTower.rootLabel b)).Infinite) :
    ‖W.principalAdjacency b‖ ≤ 2*cosh ((1+28/(s:ℝ))*u/2) ∧
      2*cosh ((1+28/(s:ℝ))*u/2) < 2*cosh u := by
  apply InfiniteGraph.spectral_bound
    (W.graph.infiniteRooted (W.toShadedTower.rootLabel b) W.words.reversal h)
    ((W.principalReversal b).selfAdjoint _) ((W.principalReversal b).apply _) hs hq
  intro t ht hne lo
  exact W.words.model.state (by omega) (one_le_exp_iff.mp (by linarith)) t
    (W.principal_spectrum_subset b ht) hne lo

theorem principal_norm_of_unbounded (b : Bool) (hs : 29 ≤ s) (hq : 17/10 ≤ exp u)
    (h : T.unbounded) :
    ‖W.principalAdjacency b‖ ≤ 2*cosh ((1+28/(s:ℝ))*u/2) ∧
      2*cosh ((1+28/(s:ℝ))*u/2) < 2*cosh u :=
  W.principal_norm b hs hq (W.principal_infinite_of_unbounded b h)

end SpectralBounds.Spectral.ShadedWords
