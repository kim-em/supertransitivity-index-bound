module
public import SpectralBounds.Graphs.AttachedPathCounts
public import SpectralBounds.Subfactors.SubfactorFiniteComponent
public import SpectralBounds.Subfactors.SubfactorBounds

/-! A uniform bound on the initial string bounds the length of a path
attached to any fixed finite graph. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.DimensionGraph

open Finset Real
open scoped Classical

variable {V V' : Type} {δ : ℝ} (G : DimensionGraph V' δ)

theorem sum_targets [Fintype V'] {A : Type*} [AddCommMonoid A] (x : V') (f : V' → A) :
    (∑ i, f (G.target x i)) = ∑ y, G.multiplicity x y • f y := by
  have hmap : (↑(univ : Finset (Fin (G.rank x))) : Set _).MapsTo (G.target x)
      (↑(univ : Finset V') : Set _) := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ _i ∈ univ.filter (fun i => G.target x i = y), f y :=
      sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2
    _ = _ := by simp [multiplicity]

theorem rank_eq_sum_multiplicity [Fintype V'] (x : V') :
    G.rank x = ∑ y, G.multiplicity x y := by
  simpa using G.sum_targets x (fun _ => 1 : V' → ℕ)

theorem matrix_pow_apply [Fintype V] [Fintype V'] (A : Matrix V V ℕ) (e : V ≃ V')
    (h : ∀ x y, A x y = G.multiplicity (e x) (e y)) (r x : V) (j : ℕ) :
    (A^j) x r = G.walkCount (e r) j (e x) := by
  induction j generalizing x with
  | zero => simp [Matrix.one_apply, walkCount]
  | succ j ih =>
    rw [pow_succ', Matrix.mul_apply, walkCount,
      G.sum_targets (e x) (fun y => G.walkCount (e r) j y)]
    simp_rw [ih, h, nsmul_eq_mul]
    exact e.sum_comp (fun y => G.multiplicity (e x) y * G.walkCount (e r) j y)

theorem dim_le_of_degree_le [Fintype V'] [Nonempty V'] {d : ℕ}
    (h : ∀ x, G.rank x ≤ d) : δ ≤ (d:ℝ) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset V') G.d univ_nonempty
  have bound : δ * G.d x ≤ (d:ℝ) * G.d x := calc
    _ = ∑ i, G.d (G.target x i) := (G.dim x).symm
    _ ≤ ∑ _i : Fin (G.rank x), G.d x := sum_le_sum fun _ _ => hx _ (mem_univ _)
    _ = (G.rank x : ℝ) * G.d x := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h x) (Reversal.pos G x).le
  exact (mul_le_mul_iff_of_pos_right (Reversal.pos G x)).mp bound

end SpectralBounds.Spectral.DimensionGraph

namespace SpectralBounds.SubfactorData

open Finset Real Spectral
open scoped Classical
variable (D : SubfactorData)

theorem sqrt_index_le_max_degree (hi : 4 < D.index) (hbox : D.box 1 = 1)
    (standard : D.HasStandardInvariant) (b : Bool) [Fintype (D.Vertex b)] :
    √D.index ≤ (((Finset.univ.sup fun x => ∑ y, D.edges b x y) : ℕ) : ℝ) := by
  obtain ⟨u, J, T, W, _, eq, _, _, graphs⟩ := standard.tower hi hbox
  obtain ⟨e, _, he⟩ := graphs b
  let : Fintype (W.PrincipalVertex b) := Fintype.ofEquiv _ e
  let : Nonempty (W.PrincipalVertex b) := ⟨W.principalRoot b⟩
  rw [← eq]
  apply (W.principalGraph b).dim_le_of_degree_le
  intro z
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [(W.principalGraph b).rank_eq_sum_multiplicity, ← e.sum_comp]
  simp only [← he]
  exact Finset.le_sup (f := fun x => ∑ y, D.edges b x y) (Finset.mem_univ x)

end SpectralBounds.SubfactorData

namespace SpectralBounds.SubfactorData.AttachedPath

open Finset Real Spectral
open scoped Classical
variable {D : SubfactorData} {b : Bool} {V : Type} [Fintype V]
  {edge : V → V → ℕ} {a : V} {r : ℕ} (P : D.AttachedPath b edge a r)
include P

theorem finite_vertices : Finite (D.Vertex b) :=
  Finite.of_equiv _ P.labels

theorem finite_depth (hi : 4 < D.index) (hr : 0 < r) (standard : D.HasStandardInvariant) :
    D.FiniteDepth :=
  D.finiteDepth_of_finite_component hi (P.box_one hr standard) standard b P.finite_vertices

theorem degree_le [Fintype (D.Vertex b)] (x : D.Vertex b) :
    ∑ y, D.edges b x y ≤ degreeBound edge := by
  obtain ⟨z, rfl⟩ := P.labels.surjective x
  rw [← P.labels.sum_comp]
  simp only [P.edges]
  exact attached_sum_le z

theorem box_eq_catalan (hi : 4 < D.index) (hr : 0 < r) (standard : D.HasStandardInvariant)
    {n : ℕ} (hn : n ≤ r) : D.box n = catalan n := by
  obtain ⟨u, J, T, W, _, _, _, box, graphs⟩ := standard.tower hi (P.box_one hr standard)
  obtain ⟨e, root, he⟩ := graphs b
  let := P.finite_vertices
  let := Fintype.ofFinite (D.Vertex b)
  let : Fintype (W.PrincipalVertex b) := Fintype.ofEquiv _ e
  have symm : (D.edgeMatrix b).IsSymm := Matrix.IsSymm.ext fun x y => by
    simp only [edgeMatrix, Matrix.of_apply, he]
    unfold ShadedTower.principalGraph
    rw [DimensionGraph.rooted_multiplicity, DimensionGraph.rooted_multiplicity, W.symmetric_strand]
  have count := (W.principalGraph b).matrix_pow_apply (D.edgeMatrix b) e he
    (D.root b) (D.root b) (n+n)
  rw [root, W.principal_root_return, ← W.box_eq_shaded b n, ← box] at count
  exact count.symm.trans (P.return_count n hn symm)

theorem length_le_first (hi : 4 < D.index) (standard : D.HasStandardInvariant)
    {s : ℕ} (first : D.First s) : r ≤ s := by
  by_contra! h
  exact first.2 (P.box_eq_catalan hi (by omega) standard (by omega))

theorem sqrt_index_le (hi : 4 < D.index) (hr : 0 < r) (standard : D.HasStandardInvariant) :
    √D.index ≤ (degreeBound edge : ℝ) := by
  let := P.finite_vertices
  let := Fintype.ofFinite (D.Vertex b)
  have h := D.sqrt_index_le_max_degree hi (P.box_one hr standard) standard b
  have h' : (Finset.univ.sup fun x => ∑ y, D.edges b x y) ≤ degreeBound edge :=
    Finset.sup_le fun x _ => P.degree_le x
  exact h.trans (by exact_mod_cast h')

theorem index_le (hi : 4 < D.index) (hr : 0 < r) (standard : D.HasStandardInvariant) :
    D.index ≤ (degreeBound edge : ℝ)^2 := by
  have h := pow_le_pow_left₀ (sqrt_nonneg D.index) (P.sqrt_index_le hi hr standard) 2
  rwa [sq_sqrt (by linarith)] at h

/-- The allowed path lengths are bounded in terms of the fixed core graph. -/
theorem length_bound (hi : 4 < D.index) (small : D.SmallIndexClassification)
    (standard : D.HasStandardInvariant) :
    (r:ℝ)+1 < exp (6*(degreeBound edge : ℝ)^2) := by
  by_cases hr : 0 < r
  · obtain ⟨s, first, bound⟩ := D.uniform hi (P.finite_depth hi hr standard) small standard
    have h := P.length_le_first hi standard first
    exact ((add_le_add_left (by exact_mod_cast h : (r:ℝ) ≤ s) 1).trans_lt bound).trans_le
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (P.index_le hi hr standard) (by norm_num)))
  · have hz : r = 0 := by omega
    rw [hz, Nat.cast_zero, zero_add, one_lt_exp_iff]
    have h : (2:ℝ) ≤ degreeBound edge := by exact_mod_cast (le_max_left 2 _)
    positivity

end SpectralBounds.SubfactorData.AttachedPath
