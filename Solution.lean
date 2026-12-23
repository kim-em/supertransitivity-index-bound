module
public import SpectralBounds.InclusionBounds
import Mathlib.Tactic.NormNum

public section

namespace SpectralBounds.Palomar

/-- A finite-depth subfactor of index I > 4 with first discrepancy at
level s+1 satisfies s+1 < exp(6I). -/
theorem index_bound
    (construction : StandardInvariantConstruction)
    (classification : SmallIndexClassification)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : FiniteIndexSubfactor H) (hi : 4 < S.index)
    (P : TowerOf S) (fin : P.FiniteDepth)
    (s : ℕ) (first : P.tower.First s) :
    (s : ℝ) + 1 < Real.exp (6 * S.index) := by
  obtain ⟨t,ht,bound⟩ := P.uniform construction classification hi fin
  rw [P.first_unique first ht]
  exact bound

/-- Above one index threshold depending on ε, every finite-depth inclusion
satisfies log(s+1) ≤ (1+ε)I at its first discrepancy. -/
theorem asymptotic_index_bound
    (construction : StandardInvariantConstruction) (ε : ℝ) (hε : 0 < ε) :
    ∃ I₀ : ℝ, 4 < I₀ ∧
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (S : FiniteIndexSubfactor H), I₀ ≤ S.index →
        ∀ (P : TowerOf S), P.FiniteDepth →
          ∀ s : ℕ, P.tower.First s → Real.log ((s : ℝ) + 1) ≤ (1 + ε) * S.index := by
  obtain ⟨I₀, bound⟩ := FiniteIndexSubfactor.asymptotic construction hε
  refine ⟨max 5 I₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro H _ _ _ S hI P fin s first
  obtain ⟨t, ht, estimate⟩ := bound S ((le_max_right _ _).trans hI) P fin
  rw [P.first_unique first ht]
  exact estimate

end SpectralBounds.Palomar
