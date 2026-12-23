module
public import SpectralBounds.Graphs.RootedComponentDepth
public import SpectralBounds.Graphs.RootedComponentPaths
public import SpectralBounds.Graphs.RootedComponentSpectrum

/-! The two components have distinct source shadings. Their levels
are the least word lengths at which the simple labels occur. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.ShadedTower

open CategoryTheory MonoidalCategory TauCeti
variable {J : Type} {T : Triangle.Cups J} {u : ℝ} (W : ShadedTower T u)

theorem source_of_mem_support (b : Bool) (j : ℕ) (x : J)
    (h : x ∈ T.S.support (FirstSplit.power T (W.seed b) j)) : W.source x = b := by
  have h' : simpleMultiplicities (FirstSplit.power T (W.seed b) j)
      (SimpleClasses.classOf (T.S.obj x)) ≠ 0 := by
    simpa only [Triangle.Words.obj, SimpleClasses.classOf_repr] using (T.S.mem _ _).mp h
  obtain ⟨f, hf⟩ := (simpleMultiplicities_apply_classOf_ne_zero_iff _ _).mp h'
  by_contra hs
  have e := whisker_exchange (W.shade b) f
  rw [EvenCorner.left_power W b j, Category.comp_id, W.colour b x, ite_eq_right (Ne.symm hs),
    Limits.zero_comp] at e
  apply hf
  rw [← cancel_epi (λ_ (T.S.obj x)).hom, ← leftUnitor_naturality, e,
    Limits.zero_comp, Limits.comp_zero]

theorem principal_source (b : Bool) (x : W.PrincipalVertex b) : W.source x.val = b := by
  obtain ⟨j, hj⟩ := (W.reachable_iff_support b x.val).mp x.property
  exact W.source_of_mem_support b j x.val hj

theorem principal_disjoint : Disjoint (W.graph.Reachable (W.rootLabel true))
    (W.graph.Reachable (W.rootLabel false)) := by
  apply Set.disjoint_left.mpr
  exact fun x hx hy =>
    Bool.noConfusion ((W.principal_source true ⟨x, hx⟩).symm.trans
      (W.principal_source false ⟨x, hy⟩))

def principalLevel (b : Bool) (x : W.PrincipalVertex b) : ℕ :=
  W.graph.level (W.rootLabel b) x

theorem principalLevel_mem_support (b : Bool) (x : W.PrincipalVertex b) :
    x.val ∈ T.S.support (FirstSplit.power T (W.seed b) (W.principalLevel b x)) :=
  (W.power_support_iff b _ x.val).mpr (W.graph.level_walk _ x)

theorem principalLevel_le_of_mem_support (b : Bool) (x : W.PrincipalVertex b) (j : ℕ)
    (h : x.val ∈ T.S.support (FirstSplit.power T (W.seed b) j)) :
    W.principalLevel b x ≤ j :=
  W.graph.level_le _ x ((W.power_support_iff b j x.val).mp h)

theorem finite_labels_of_finite_components (gen : T.Generated)
    (hf : ∀ b, (W.graph.Reachable (W.rootLabel b)).Finite) : Finite J := by
  let A := W.graph.Reachable (W.rootLabel true) ∪ W.graph.Reachable (W.rootLabel false)
  have hA : A.Finite := (hf true).union (hf false)
  let : Finite A := hA
  apply Finite.of_surjective (fun a : A => a.val)
  intro x
  exact ⟨⟨x, (W.tensor_support_iff_components x).mp (gen (T.S.label x))⟩, rfl⟩

theorem first_of_finite_components (gen : T.Generated)
    (hf : ∀ b, (W.graph.Reachable (W.rootLabel b)).Finite)
    (hi : 4 < (2 * Real.cosh u)^2) : ∃ s, W.First s := by
  let := W.finite_labels_of_finite_components gen hf
  let := Fintype.ofFinite J
  exact W.first hi

end SpectralBounds.Spectral.ShadedTower
