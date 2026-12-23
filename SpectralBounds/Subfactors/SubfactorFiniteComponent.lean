module
public import SpectralBounds.Subfactors.SubfactorSpectrum
public import SpectralBounds.Tower.FiniteTower

/-! Finiteness of one principal graph suffices for finite depth.
First find a discrepancy using only the finite set of labels
in that component, then apply the escape theorem. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Spectral.ShadedTower
open CategoryTheory MonoidalCategory TauCeti Finset Real
open scoped Classical

variable {J : Type} {T : Triangle.Cups J} {u : ℝ} (W : ShadedTower T u)

theorem power_mass_shaded (b : Bool) (j : ℕ) :
    T.S.scalar (leftTrace (𝟙 (FirstSplit.power T (W.seed b) j))) =
      ((2*cosh u : ℝ) : ℂ)^j := by
  induction j with
  | zero => rw [pow_zero]; exact W.root b
  | succ j ih =>
    rw [FirstSplit.power, T.S.balance, rightTrace_id, rightDim_tensor_eq_comp _ T.U,
      W.loop, Linear.comp_smul, Category.comp_id, map_smul, smul_eq_mul, ← rightTrace_id,
      ← T.S.balance, ih, pow_succ']
    simp only [W.loop, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Iso.inv_hom_id]

theorem box_eq_shaded (b : Bool) (j : ℕ) :
    W.box j =
      FirstSplit.rank T (FirstSplit.power T (W.seed b) j) (FirstSplit.power T (W.seed b) j) := by
  cases b with
  | true => rfl
  | false =>
    cases j with
    | zero =>
      let := W.simpleSeed false
      rw [W.zero]
      change _ = Module.finrank ℂ (W.seed false ⟶ W.seed false)
      simp
    | succ j =>
      exact (FirstSplit.change_source T _ _ (W.cross_of_odd W.odd false)
        (W.cross_of_odd W.odd true) j).symm

theorem first_of_finite_component (b : Bool) (fin : (W.graph.Reachable (W.rootLabel b)).Finite)
    (hi : 4 < (2*cosh u)^2) : ∃ s, W.First s := by
  let N := ∑ x ∈ fin.toFinset, T.S.d x ^ 2
  have Nnn : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have growth (j : ℕ) : ((2*cosh u)^2)^j ≤ (W.box j : ℝ) * N := by
    let X := FirstSplit.power T (W.seed b) j
    have h := sum_mul_sq_le_sq_mul_sq (T.S.support X) (fun i => (T.S.mult X i : ℝ)) T.S.d
    have mass : ∑ i ∈ T.S.support X, T.S.mult X i * T.S.d i = (2*cosh u)^j := by
      apply Complex.ofReal_injective
      rw [WordGraph.dimension_sum T, Complex.ofReal_pow]
      exact W.power_mass_shaded b j
    have box : (W.box j : ℝ) = ∑ i ∈ T.S.support X, (T.S.mult X i : ℝ)^2 := by
      rw [W.box_eq_shaded b j]
      change (FirstSplit.rank T X X : ℝ) = _
      rw [WordGraph.rank_eq]
      push_cast
      rfl
    rw [mass, ← box, ← pow_mul, Nat.mul_comm, pow_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => fin.mem_toFinset.mpr ((W.reachable_iff_support b i).mpr ⟨j, hi⟩))
      (fun _ _ _ => sq_nonneg _)
  have depart : ∃ j, W.box j ≠ catalan j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt N (show 1 < (2*cosh u)^2/4 by linarith)
    refine ⟨j, fun he => ?_⟩
    have bound : (W.box j : ℝ) ≤ 4^j := by
      rw [he, catalan_eq_centralBinom_div]
      exact_mod_cast (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow j)
    rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at hj
    exact hj.not_ge ((growth j).trans (mul_le_mul_of_nonneg_right bound Nnn))
  let n := Nat.find depart
  have h : W.box n ≠ catalan n := Nat.find_spec depart
  have hp : n ≠ 0 := fun e => h (e.symm ▸ W.zero)
  exact ⟨n-1, fun j hj => not_not.mp (Nat.find_min depart (show j < n by omega)),
    by rwa [Nat.sub_add_cancel (by omega)]⟩

theorem finite_labels_of_finite_component (gen : T.Generated) (b : Bool)
    (fin : (W.graph.Reachable (W.rootLabel b)).Finite) (hi : 4 < (2*cosh u)^2) : Finite J := by
  obtain ⟨s, first⟩ := W.first_of_finite_component b fin hi
  let P : ShadedWords T u s := ⟨W, first⟩
  have h : ¬T.unbounded := fun hu => P.principal_infinite_of_unbounded b hu fin
  exact W.finite_labels_of_finite_components gen fun c =>
    not_not.mp (mt (P.principal_infinite_iff_unbounded c).mp h)

end SpectralBounds.Spectral.ShadedTower

namespace SpectralBounds.SubfactorData
open Spectral Real
variable (D : SubfactorData)

theorem finiteDepth_of_finite_component (hi : 4 < D.index) (hbox : D.box 1 = 1)
    (standard : D.HasStandardInvariant) (b : Bool) (fin : Finite (D.Vertex b)) :
    D.FiniteDepth := by
  obtain ⟨u, J, T, W, _, eq, gen, _, graphs⟩ := standard.tower hi hbox
  obtain ⟨e, _, _⟩ := graphs b
  let := fin
  have hf : (W.graph.Reachable (W.rootLabel b)).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ e)
  let := W.finite_labels_of_finite_component gen b hf
    (by rwa [eq, sq_sqrt (by linarith)])
  intro c
  obtain ⟨e', _, _⟩ := graphs c
  exact Finite.of_equiv (W.PrincipalVertex c) e'.symm

end SpectralBounds.SubfactorData
