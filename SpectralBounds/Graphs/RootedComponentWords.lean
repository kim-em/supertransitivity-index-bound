module
public import SpectralBounds.Graphs.RootedComponent
public import SpectralBounds.Graphs.WordEscape

/-! The two rooted tensor graphs of a shaded tower. Walks of length
(j) reach exactly the simple summands of the corresponding word. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.ShadedTower

open CategoryTheory MonoidalCategory TauCeti TauCeti.SplitK0 Finset Real
open scoped Classical
variable {J : Type} {T : Triangle.Cups J} {u : ℝ} (W : ShadedTower T u)

/-- The simple label of the root of shading `b`. -/
def rootLabel (b : Bool) : J :=
  letI := W.simpleSeed b
  T.S.label.symm (SimpleClasses.classOf (W.seed b))

abbrev PrincipalVertex (b : Bool) := W.graph.Reachable (W.rootLabel b)

def principalGraph (b : Bool) : DimensionGraph (W.PrincipalVertex b) (2*cosh u) :=
  W.graph.rooted (W.rootLabel b)

def principalRoot (b : Bool) : W.PrincipalVertex b :=
  ⟨W.rootLabel b, W.graph.root_mem _⟩

def principalEmbedding (b : Bool) : (W.principalGraph b).Component W.graph :=
  W.graph.rootedEmbedding _

@[simp]
theorem principal_multiplicity (b : Bool) (x y : W.PrincipalVertex b) :
    (W.principalGraph b).multiplicity x y = T.S.mult (T.S.obj x.val ⊗ T.U) y.val := by
  rw [principalGraph, DimensionGraph.rooted_multiplicity]
  exact T.edge_count _ _

theorem root_support_iff (b : Bool) (x : J) :
    x ∈ T.S.support (W.seed b) ↔ x = W.rootLabel b := by
  let := W.simpleSeed b
  rw [T.S.mem]
  unfold Triangle.Words.mult rootLabel
  rw [simpleMultiplicities_simple, Finsupp.single_apply]
  rw [T.S.label.eq_symm_apply]
  by_cases h : T.S.label x = SimpleClasses.classOf (W.seed b)
  · simp [h]
  · simp [h]

@[simp]
theorem principal_root_dimension (b : Bool) :
    (W.principalGraph b).d (W.principalRoot b) = 1 := by
  let := W.simpleSeed b
  have h : T.S.label (W.rootLabel b) = SimpleClasses.classOf (W.seed b) :=
    T.S.label.apply_symm_apply _
  let e : T.S.obj (W.rootLabel b) ≅ W.seed b := by
    unfold Triangle.Words.obj
    rw [h]
    exact SimpleClasses.classOfReprIso _
  apply Complex.ofReal_injective
  change (T.S.d (W.rootLabel b) : ℂ) = ((1 : ℝ) : ℂ)
  rw [← T.S.size, leftTrace_id, leftDim_congr e, ← leftTrace_id, W.root,
    Complex.ofReal_one]

/-- Multiplicities after tensoring by the strand are counted along outgoing edges. -/
theorem strand_multiplicity (X : T.S.C) (y : J) :
    ∑ x ∈ T.S.support X, T.S.mult X x * W.graph.multiplicity x y =
      T.S.mult (X ⊗ T.U) y := by
  have e : (of X : SplitK0 T.S.C) * of T.U = of (X ⊗ T.U) := of_mul_of _ _
  rw [of_eq_sum X, Finsupp.sum, Finset.sum_mul] at e
  have h := congrArg (fun x => (simpleBasis T.S.C).repr x (T.S.label y)) e
  simp only [smul_mul_assoc, of_mul_of, map_sum, map_nsmul, simpleBasis_repr_of,
    sum_apply, smul_apply, Finsupp.mapRange_apply] at h
  simp only [nsmul_eq_mul] at h
  rw [Triangle.Words.support, sum_map]
  simp only [Equiv.toEmbedding_apply, Triangle.Words.mult, Equiv.apply_symm_apply]
  have edge (x : J) : W.graph.multiplicity x y = T.S.mult (T.S.obj x ⊗ T.U) y :=
    T.edge_count x y
  simp only [edge, Triangle.Words.mult, Triangle.Words.obj, Equiv.apply_symm_apply]
  exact_mod_cast h

theorem strand_support (X : T.S.C) (y : J) :
    y ∈ T.S.support (X ⊗ T.U) ↔
      ∃ x ∈ T.S.support X, W.graph.Adjacent x y := by
  rw [T.S.mem, ← W.strand_multiplicity]
  constructor
  · intro h
    by_contra! he
    apply h
    exact sum_eq_zero fun x hx => by
      rw [Nat.eq_zero_of_not_pos (mt (W.graph.adjacent_iff_multiplicity x y).mpr (he x hx)),
        mul_zero]
  · rintro ⟨x, hx, he⟩
    exact (sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, hx, Nat.mul_pos
      (Nat.pos_of_ne_zero ((T.S.mem X x).mp hx)) ((W.graph.adjacent_iff_multiplicity x y).mp he)⟩).ne'

theorem power_support_iff (b : Bool) (j : ℕ) (x : J) :
    x ∈ T.S.support (FirstSplit.power T (W.seed b) j) ↔
      W.graph.WalkLength (W.rootLabel b) j x := by
  induction j generalizing x with
  | zero =>
    rw [FirstSplit.power, W.root_support_iff]
    constructor
    · rintro rfl
      exact .nil
    · intro h
      cases h
      rfl
  | succ j ih =>
    rw [FirstSplit.power, W.strand_support]
    constructor
    · rintro ⟨y, hy, i, rfl⟩
      exact .step ((ih y).mp hy) i
    · intro h
      cases h with
      | step hy i => exact ⟨_, (ih _).mpr hy, i, rfl⟩

theorem reachable_iff_support (b : Bool) (x : J) :
    x ∈ W.graph.Reachable (W.rootLabel b) ↔
      ∃ j, x ∈ T.S.support (FirstSplit.power T (W.seed b) j) := by
  rw [W.graph.reachable_iff_walkLength]
  simp only [W.power_support_iff]

theorem reachable_eq_iUnion (b : Bool) :
    W.graph.Reachable (W.rootLabel b) =
      ⋃ j, (T.S.support (FirstSplit.power T (W.seed b) j) : Set J) := by
  ext x
  rw [Set.mem_iUnion, W.reachable_iff_support]
  rfl

theorem tensor_word_split (j : ℕ) :
    of (tensorPow T.U j) = of (FirstSplit.power T (W.seed true) j) +
      of (FirstSplit.power T (W.seed false) j) := by
  induction j with
  | zero =>
    rw [tensorPow_zero, of_congr W.roots, of_biprod]
    rfl
  | succ j ih =>
    rw [← T.power, pow_succ, T.power, ih, add_mul, of_mul_of, of_mul_of]
    rfl

theorem tensor_support_iff_components (x : J) :
    (∃ j, T.S.mult (tensorPow T.U j) x ≠ 0) ↔
      x ∈ W.graph.Reachable (W.rootLabel true) ∪ W.graph.Reachable (W.rootLabel false) := by
  have split (j : ℕ) := WordGraph.add_mult (W.tensor_word_split j) x
  rw [Set.mem_union, W.reachable_iff_support, W.reachable_iff_support]
  simp only [split, T.S.mem, ← exists_or]
  apply exists_congr
  intro j
  omega

theorem unbounded_iff_infinite_component :
    T.unbounded ↔ ∃ b, (W.graph.Reachable (W.rootLabel b)).Infinite := by
  rw [Triangle.Cups.unbounded]
  have eq : {x | ∃ j, T.S.mult (tensorPow T.U j) x ≠ 0} =
      W.graph.Reachable (W.rootLabel true) ∪ W.graph.Reachable (W.rootLabel false) :=
    Set.ext W.tensor_support_iff_components
  rw [eq]
  constructor
  · intro h
    by_contra! hn
    exact h ((hn true).union (hn false))
  · rintro ⟨b, hb⟩
    cases b
    · exact hb.mono Set.subset_union_right
    · exact hb.mono Set.subset_union_left

end SpectralBounds.Spectral.ShadedTower
