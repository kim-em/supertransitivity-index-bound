module
public import SpectralBounds.Subfactors.SubfactorSpectrum
import Mathlib.Tactic.Linarith

/-! Index bounds for the data of a finite-depth inclusion. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.SubfactorData
open Spectral Real Filter IntermediateField

variable (D : SubfactorData)

theorem finite_labels {J : Type} {T : Triangle.Cups J} {u : ℝ} {W : ShadedTower T u}
    (fin : D.FiniteDepth) (gen : T.Generated) (graphs : D.GraphsAgree W) : Finite J := by
  apply W.finite_labels_of_finite_components gen
  intro b
  obtain ⟨e,_,_⟩ := graphs b
  let := fin b
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)

theorem exists_first (hi : 4 < D.index) (fin : D.FiniteDepth)
    (standard : D.HasStandardInvariant) : ∃ s, D.First s := by
  by_cases h : D.box 1 = 1
  · obtain ⟨u,J,T,W,hu,eq,gen,box,graphs⟩ := standard.tower hi h
    let := D.finite_labels fin gen graphs
    let := Fintype.ofFinite J
    obtain ⟨s,hs⟩ := W.first (by rw [eq,sq_sqrt (by linarith : 0 ≤ D.index)]; exact hi)
    exact ⟨s,by simpa only [First,ShadedTower.First,box] using hs⟩
  · refine ⟨0, ?_, ?_⟩
    · intro j hj
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      simpa using D.box_zero
    · simpa using h

theorem First.unique {s t : ℕ} (hs : D.First s) (ht : D.First t) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact (hs.2 (ht.1 _ h)).elim
  · exact h
  · exact (ht.2 (hs.1 _ h)).elim

theorem degree (hi : 4 < D.index) (fin : D.FiniteDepth)
    (standard : D.HasStandardInvariant)
    {s : ℕ} (first : D.First s) (two : 2 ≤ s) :
    let E := (Module.finrank ℚ ℚ⟮(D.index : ℂ)⟯ : ℝ)
    (s:ℝ) ≤ 576 * E * (D.index-1)^2 * log (32 * E * (D.index-1))^2 := by
  obtain ⟨u,J,T,W,hu,eq,gen,graphs⟩ := D.shadedWords_of_first hi standard first (by omega)
  let := D.finite_labels fin gen graphs
  let := Fintype.ofFinite J
  exact W.degree hi.le two eq gen

theorem finite_at (hi : 4 < D.index) (fin : D.FiniteDepth)
    (standard : D.HasStandardInvariant)
    {s : ℕ} (first : D.First s) (small : 29 ≤ s → 21/4 ≤ D.index) :
    Arithmetic.FiniteDepth D.index s := by
  apply Presented.of_long
  intro hs
  obtain ⟨u,J,T,W,hu,eq,gen,graphs⟩ := D.shadedWords_of_first hi standard first (by omega)
  let := D.finite_labels fin gen graphs
  let := Fintype.ofFinite J
  let : Nonempty J := ⟨W.toShadedTower.rootLabel true⟩
  exact Presented.mk T W hu eq small (by omega) (by linarith) gen

theorem uniform (hi : 4 < D.index) (fin : D.FiniteDepth)
    (small : D.SmallIndexClassification) (standard : D.HasStandardInvariant) :
    ∃ s, D.First s ∧ (s:ℝ)+1 < exp (6*D.index) := by
  obtain ⟨s,h⟩ := D.exists_first hi fin standard
  exact ⟨s,h,(D.finite_at hi fin standard h (fun hs => (small.index_gt hi h (by omega)).le)).uniform hi⟩

/-- One threshold works for all inclusions. No classification is used. -/
theorem asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ I₀ : ℝ, ∀ D : SubfactorData, I₀ ≤ D.index → D.FiniteDepth →
      D.HasStandardInvariant →
      ∃ s, D.First s ∧ log ((s:ℝ)+1) ≤ (1+ε)*D.index := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Arithmetic.FiniteDepth.asymptotic hε)
  refine ⟨max M (21/4), ?_⟩
  intro D h fin standard
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have hi : 4 < D.index := by linarith
  obtain ⟨s,hs⟩ := D.exists_first hi fin standard
  exact ⟨s,hs,hM _ h₁ s (D.finite_at hi fin standard hs (fun _ => h₂))⟩

end SpectralBounds.SubfactorData
