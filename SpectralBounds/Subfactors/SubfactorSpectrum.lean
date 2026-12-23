module
public import SpectralBounds.Subfactors.SubfactorInputs
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Transport the spectral bounds to the vertex types of the
two principal graphs supplied by the standard invariant. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral

open Finset
open scoped Classical

variable {V V' : Type*}

def reindexVector (e : V ≃ V') (f : Space V ℂ) : Space V' ℂ :=
  ⟨fun y => f (e.symm y), by
    apply (memℓp_gen_iff (by simp)).mpr
    simpa [Function.comp_def] using
      e.symm.summable_iff.mpr (DimensionGraph.Reversal.norm_sq f).summable⟩

/-- Reindexing an `ℓ²` space along a bijection of vertices. -/
def reindexSpace (e : V ≃ V') : Space V ℂ ≃ₗᵢ[ℂ] Space V' ℂ where
  toFun := reindexVector e
  invFun := reindexVector e.symm
  left_inv f := lp.ext (funext fun x => congrArg f (e.symm_apply_apply x))
  right_inv f := lp.ext (funext fun x => congrArg f (e.apply_symm_apply x))
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)
  norm_map' f := by
    have h := e.symm.hasSum_iff.mpr (DimensionGraph.Reversal.norm_sq f)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((DimensionGraph.Reversal.norm_sq (reindexVector e f)).unique h)

theorem reindexSpace_apply (e : V ≃ V') (f : Space V ℂ) (x : V') :
    reindexSpace e f x = f (e.symm x) := rfl

theorem reindexSpace_symm_apply (e : V ≃ V') (f : Space V' ℂ) (x : V) :
    (reindexSpace e).symm f x = f (e x) := rfl

namespace DimensionGraph
variable {V : Type} {δ : ℝ} {G : DimensionGraph V δ}

theorem finite_row (G : DimensionGraph V δ) (x : V) :
    {y | G.multiplicity x y ≠ 0}.Finite := by
  refine (Finset.univ.image (G.target x)).finite_toSet.subset ?_
  intro y hy
  obtain ⟨i, hi⟩ := (G.adjacent_iff_multiplicity x y).mpr (Nat.pos_of_ne_zero hy)
  exact mem_image_of_mem _ (mem_univ i) |> (hi ▸ ·)

theorem Reversal.apply_tsum (J : G.Reversal) (hδ : 0 < δ) (f : Space V ℂ) (x : V) :
    J.adjacency hδ f x = ∑' y, (G.multiplicity x y : ℂ) * f y := by
  let S := Finset.univ.image (G.target x)
  have hS : (↑(Finset.univ : Finset (Fin (G.rank x))) : Set _).MapsTo (G.target x) S :=
    fun i hi => mem_image_of_mem _ hi
  rw [J.apply, tsum_eq_sum (s := S)]
  · rw [← sum_fiberwise_of_maps_to hS]
    exact sum_congr rfl fun y hy => by
      calc
        _ = ∑ _i ∈ Finset.univ.filter (fun i => G.target x i = y), f y :=
          sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2
        _ = _ := by simp [multiplicity]
  · intro y hy
    have hm : G.multiplicity x y = 0 := by
      by_contra hn
      obtain ⟨i, rfl⟩ := (G.adjacent_iff_multiplicity x y).mpr (Nat.pos_of_ne_zero hn)
      exact hy (mem_image_of_mem _ (mem_univ i))
    rw [hm, Nat.cast_zero, zero_mul]

end DimensionGraph
end SpectralBounds.Spectral

namespace SpectralBounds.SubfactorData
open Spectral Real
open scoped Classical
variable (D : SubfactorData)

abbrev VertexSpace (b : Bool) := Space (D.Vertex b) ℂ

/-- Coordinates of the adjacency operator, including parallel edges. -/
def IsAdjacency (b : Bool) (A : D.VertexSpace b →L[ℂ] D.VertexSpace b) : Prop :=
  ∀ f x, A f x = ∑' y, (D.edges b x y : ℂ) * f y

theorem IsAdjacency.unique {b : Bool} {A B : D.VertexSpace b →L[ℂ] D.VertexSpace b}
    (ha : D.IsAdjacency b A) (hb : D.IsAdjacency b B) : A = B := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  exact (ha f x).trans (hb f x).symm

section Transport

variable {J : Type} {T : Triangle.Cups J} {u : ℝ} {W : ShadedTower T u} {b : Bool}
  (e : D.Vertex b ≃ W.PrincipalVertex b)
  (h : ∀ x y, D.edges b x y = (W.principalGraph b).multiplicity (e x) (e y))

include h in
theorem finite_neighbors (x : D.Vertex b) : {y | D.edges b x y ≠ 0}.Finite := by
  have hs := (W.principalGraph b).finite_row (e x)
  have ht : {y | D.edges b x y ≠ 0} = e ⁻¹' {z | (W.principalGraph b).multiplicity (e x) z ≠ 0} := by
    ext y
    change D.edges b x y ≠ 0 ↔ (W.principalGraph b).multiplicity (e x) (e y) ≠ 0
    rw [h]
  rw [ht]
  exact hs.preimage e.injective.injOn

include h in
theorem transported_adjacency (R : (W.principalGraph b).Reversal)
    (hδ : 0 < 2*cosh u) :
    D.IsAdjacency b ((reindexSpace e).symm.conjStarAlgEquiv (R.adjacency hδ)) := by
  intro f x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, reindexSpace_symm_apply,
    LinearIsometryEquiv.symm_symm, R.apply_tsum, ← e.tsum_eq]
  apply tsum_congr
  intro y
  simp only [reindexSpace_apply, Equiv.symm_apply_apply, h]

end Transport

theorem exists_adjacency (hi : 4 < D.index) (hbox : D.box 1 = 1)
    (standard : D.HasStandardInvariant) (b : Bool) :
    ∃ A, D.IsAdjacency b A := by
  obtain ⟨u, J, T, W, _, _, _, _, graphs⟩ := standard.tower hi hbox
  obtain ⟨e, _, he⟩ := graphs b
  let R := W.graph.rootedReversal (W.rootLabel b)
    (W.graph.reverseOfSymm W.symmetric_strand)
  exact ⟨_, D.transported_adjacency e he R (mul_pos (by norm_num) (cosh_pos u))⟩

/-- The bounded adjacency operator of the recorded principal graph. -/
def adjacency (hi : 4 < D.index) (hbox : D.box 1 = 1)
    (standard : D.HasStandardInvariant) (b : Bool) :
    D.VertexSpace b →L[ℂ] D.VertexSpace b :=
  (D.exists_adjacency hi hbox standard b).choose

theorem adjacency_apply (hi : 4 < D.index) (hbox : D.box 1 = 1)
    (standard : D.HasStandardInvariant) (b : Bool) :
    D.IsAdjacency b (D.adjacency hi hbox standard b) :=
  (D.exists_adjacency hi hbox standard b).choose_spec

theorem First.box_one {s : ℕ} (first : D.First s) (hs : 1 ≤ s) : D.box 1 = 1 := by
  simpa using first.1 1 hs

theorem shadedWords_of_first (hi : 4 < D.index) (standard : D.HasStandardInvariant)
    {s : ℕ} (first : D.First s) (hs : 1 ≤ s) :
    ∃ (u : ℝ) (J : Type) (T : Triangle.Cups J) (W : ShadedWords T u s),
      0 ≤ u ∧ 2*cosh u = √D.index ∧ T.Generated ∧ D.GraphsAgree W.toShadedTower := by
  obtain ⟨u, J, T, W, hu, eq, gen, box, graphs⟩ := standard.tower hi (first.box_one D hs)
  refine ⟨u, J, T, ⟨W, ?_⟩, hu, eq, gen, graphs⟩
  simpa only [First, ShadedTower.First, box] using first

section Compare

variable {J : Type} {T : Triangle.Cups J} {u : ℝ} {s : ℕ} (W : ShadedWords T u s)
  (hi : 4 < D.index) (hbox : D.box 1 = 1) (standard : D.HasStandardInvariant) {b : Bool}
  (e : D.Vertex b ≃ W.toShadedTower.PrincipalVertex b)
  (h : ∀ x y, D.edges b x y = (W.toShadedTower.principalGraph b).multiplicity (e x) (e y))

include h in
theorem adjacency_eq_conj :
    D.adjacency hi hbox standard b =
      (reindexSpace e).symm.conjStarAlgEquiv (W.principalAdjacency b) :=
  IsAdjacency.unique D (D.adjacency_apply hi hbox standard b)
    (D.transported_adjacency e h (W.principalReversal b) (mul_pos (by norm_num) (cosh_pos u)))

include h in
theorem adjacency_spectrum_eq :
    spectrum ℝ (D.adjacency hi hbox standard b) = spectrum ℝ (W.principalAdjacency b) := by
  rw [D.adjacency_eq_conj W hi hbox standard e h]
  exact AlgEquiv.spectrum_eq
    ((reindexSpace e).symm.conjStarAlgEquiv.toAlgEquiv.restrictScalars ℝ) _

include h in
theorem adjacency_norm_eq :
    ‖D.adjacency hi hbox standard b‖ = ‖W.principalAdjacency b‖ := by
  rw [D.adjacency_eq_conj W hi hbox standard e h]
  exact StarAlgEquiv.norm_map _ _

end Compare

theorem spectral_comparison (hi : 4 < D.index) (small : D.SmallIndexClassification)
    (standard : D.HasStandardInvariant) {s : ℕ} (first : D.First s) (hs : 29 ≤ s)
    (b : Bool) {u v t : ℝ} (hu : 0 ≤ u) (eq : 2*cosh u = √D.index)
    (ht : t ∈ spectrum ℝ (D.adjacency hi (first.box_one D (by omega)) standard b))
    (lo : 2 < |t|) (upper : |t| < √D.index) (he : |t| = 2*cosh v) :
    2*v ≤ (1+28/(s:ℝ))*u := by
  obtain ⟨u', J, T, W, hu', eq', _, graphs⟩ := D.shadedWords_of_first hi standard first (by omega)
  have e_u : u = u' := cosh_strictMonoOn.injOn hu hu' (by linarith)
  subst u
  obtain ⟨e, _, h⟩ := graphs b
  have hq := lower_parameter (small.index_gt hi first (by omega)).le hu' eq'
  rw [D.adjacency_spectrum_eq W hi _ standard e h] at ht
  exact W.principal_comparison b hs hq ht lo (eq'.symm ▸ upper) he

theorem spectral_relative (hi : 4 < D.index) (small : D.SmallIndexClassification)
    (standard : D.HasStandardInvariant) {s : ℕ} (first : D.First s) (hs : 29 ≤ s)
    (b : Bool) {t : ℝ}
    (ht : t ∈ spectrum ℝ (D.adjacency hi (first.box_one D (by omega)) standard b))
    (upper : t^2 < D.index) :
    t^2 ≤ relativeWidth D.index s * √D.index := by
  obtain ⟨u, J, T, W, hu, eq, _, graphs⟩ := D.shadedWords_of_first hi standard first (by omega)
  obtain ⟨e, _, h⟩ := graphs b
  rw [D.adjacency_spectrum_eq W hi _ standard e h] at ht
  exact W.principal_relative b hs (small.index_gt hi first (by omega)).le hu eq ht upper

theorem spectral_norm (hi : 4 < D.index) (small : D.SmallIndexClassification)
    (standard : D.HasStandardInvariant) {s : ℕ} (first : D.First s) (hs : 29 ≤ s)
    (b : Bool) (infinite : ¬ D.FiniteDepth) {u : ℝ} (hu : 0 ≤ u) (eq : 2*cosh u = √D.index) :
    ‖D.adjacency hi (first.box_one D (by omega)) standard b‖ ≤
      2*cosh ((1+28/(s:ℝ))*u/2) ∧ 2*cosh ((1+28/(s:ℝ))*u/2) < √D.index := by
  obtain ⟨u', J, T, W, hu', eq', _, graphs⟩ := D.shadedWords_of_first hi standard first (by omega)
  have e_u : u = u' := cosh_strictMonoOn.injOn hu hu' (by linarith)
  subst u
  have unbounded : T.unbounded := by
    by_contra hn
    apply infinite
    intro c
    obtain ⟨e, _, _⟩ := graphs c
    have hc : (W.graph.Reachable (W.toShadedTower.rootLabel c)).Finite :=
      not_not.mp (mt (W.principal_infinite_iff_unbounded c).mp hn)
    let : Finite (W.toShadedTower.PrincipalVertex c) := hc
    exact Finite.of_equiv _ e.symm
  obtain ⟨e, _, h⟩ := graphs b
  rw [D.adjacency_norm_eq W hi _ standard e h, ← eq']
  exact W.principal_norm_of_unbounded b hs (lower_parameter (small.index_gt hi first (by omega)).le hu' eq') unbounded

end SpectralBounds.SubfactorData
