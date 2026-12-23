module
public import SpectralBounds.SubfactorTheorems
public import SpectralBounds.Subfactors.JonesGraph
public import SpectralBounds.Subfactors.SubfactorBounds

/-! Index and degree bounds for concrete II₁ subfactors. Both conclusions
hold for every realization of the Jones tower. -/
@[expose] public section
noncomputable section
namespace SpectralBounds
open Real IntermediateField

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : FiniteIndexSubfactor H}

namespace TowerOf
variable (P : TowerOf S)

theorem index_eq (construction : StandardInvariantConstruction) :
    P.tower.data.index = S.index := (construction.identify S P).1

theorem standard (construction : StandardInvariantConstruction) :
    P.tower.data.HasStandardInvariant := by
  obtain ⟨_,_,edges,tower⟩ := construction.identify S P
  refine ⟨edges, ?_⟩
  rw [P.index_eq construction]
  intro hi one
  obtain ⟨u,J,T,W,hu,eq,gen,boxes,vertices⟩ := tower hi one
  refine ⟨u,J,T,W,hu,eq,gen,boxes,?_⟩
  intro b
  obtain ⟨e,root,mult⟩ := vertices b
  let f : {x : J // ∃ n, T.S.mult (Spectral.FirstSplit.power T (W.seed b) n) x ≠ 0} ≃
      W.PrincipalVertex b := Equiv.subtypeEquivRight fun x => by
    rw [W.reachable_iff_support]
    simp only [T.S.mem]
  refine ⟨e.trans f, ?_, ?_⟩
  · apply Subtype.ext
    exact (W.root_support_iff b _).mp ((T.S.mem _ _).mpr root)
  · intro x y
    rw [W.principal_multiplicity]
    exact mult x y

theorem classification (construction : StandardInvariantConstruction)
    (small : SmallIndexClassification) : P.tower.data.SmallIndexClassification := by
  unfold SubfactorData.SmallIndexClassification
  rw [P.index_eq construction]
  exact small S P

theorem first_unique {s t : ℕ} (hs : P.tower.First s) (ht : P.tower.First t) : s = t :=
  SubfactorData.First.unique P.tower.data hs ht

theorem exists_first (construction : StandardInvariantConstruction)
    (hi : 4 < S.index) (fin : P.FiniteDepth) : ∃! s, P.tower.First s := by
  rw [← P.index_eq construction] at hi
  obtain ⟨s,hs⟩ := P.tower.data.exists_first hi fin (P.standard construction)
  exact ⟨s,hs,fun _ ht => P.first_unique ht hs⟩

theorem uniform (construction : StandardInvariantConstruction)
    (small : SmallIndexClassification) (hi : 4 < S.index) (fin : P.FiniteDepth) :
    ∃ s, P.tower.First s ∧ (s:ℝ)+1 < exp (6*S.index) := by
  rw [← P.index_eq construction] at hi ⊢
  exact P.tower.data.uniform hi fin (P.classification construction small) (P.standard construction)

theorem degree (construction : StandardInvariantConstruction)
    (hi : 4 < S.index) (fin : P.FiniteDepth) {s : ℕ} (first : P.tower.First s) (two : 2 ≤ s) :
    let E := (Module.finrank ℚ ℚ⟮(S.index : ℂ)⟯ : ℝ)
    (s:ℝ) ≤ 576 * E * (S.index-1)^2 * log (32 * E * (S.index-1))^2 := by
  rw [← P.index_eq construction] at hi ⊢
  exact P.tower.data.degree hi fin (P.standard construction) first two

end TowerOf

namespace FiniteIndexSubfactor

def FiniteDepth (S : FiniteIndexSubfactor H) : Prop := ∀ P : TowerOf S, P.FiniteDepth

theorem uniform (construction : StandardInvariantConstruction)
    (small : SmallIndexClassification) (S : FiniteIndexSubfactor H)
    (hi : 4 < S.index) (fin : S.FiniteDepth) :
    ∃ (P : TowerOf S) (s : ℕ), P.tower.First s ∧ (s:ℝ)+1 < exp (6*S.index) := by
  obtain ⟨P⟩ := construction.exists_tower S
  exact ⟨P,P.uniform construction small hi (fin P)⟩

/-- One threshold works for every finite-depth inclusion. -/
theorem asymptotic (construction : StandardInvariantConstruction)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ I₀ : ℝ, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (S : FiniteIndexSubfactor H), I₀ ≤ S.index →
      ∀ P : TowerOf S, P.FiniteDepth →
      ∃ s, P.tower.First s ∧ log ((s:ℝ)+1) ≤ (1+ε)*S.index := by
  obtain ⟨I₀,h⟩ := SubfactorData.asymptotic hε
  refine ⟨I₀,?_⟩
  intro H _ _ _ S hi P fin
  rw [← P.index_eq construction] at hi ⊢
  exact h P.tower.data hi fin (P.standard construction)

end FiniteIndexSubfactor
end SpectralBounds
