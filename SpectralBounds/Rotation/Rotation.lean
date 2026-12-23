module
public import SpectralBounds.Rotation.RotationTrace
public import SpectralBounds.Rotation.Matching
public import SpectralBounds.Indicators.IndicatorField

/-! Indicators of the nontrivial summand by additivity. The rotation
on the ambient invariant space fixes one or two alternating matchings. -/
@[expose] public section
noncomputable section
open TauCeti TauCeti.PlanarMatching Matrix Finset
namespace SpectralBounds.Arithmetic
open scoped Classical
variable {j : ℕ}
namespace Rotation

theorem turn_surj (i : Fin (2*j)) : ∃ v, turn v = i := by
  let v : Fin (2*j) := ⟨if i.val < 2 then i.val + 2*j-2 else i.val-2,by split <;> omega⟩
  refine ⟨v,Fin.ext ?_⟩
  simp only [turn,v]
  split_ifs <;> omega

theorem fixed_iff (P : PlanarMatching (2*j)) : P.pairRotate = P ↔ P.fixed := by
  constructor
  · intro h i
    rw [← P.moves,h]
  · intro h
    apply PlanarMatching.ext
    intro i
    obtain ⟨v,rfl⟩ := turn_surj i
    rw [P.moves,h]

/-- The corner-drag calculation in DiagramTurn identifies this
positive two-step permutation with pivotal rotation. -/
def shift (j : ℕ) : Equiv.Perm (PlanarMatching (2*j)) :=
  (PlanarMatching.rotate _).trans (PlanarMatching.rotate _)

theorem shift_fixed (P : PlanarMatching (2*j)) : shift j P = P ↔ P.fixed :=
  fixed_iff P

def turnMatrix (j : ℕ) : Matrix (PlanarMatching (2*j)) (PlanarMatching (2*j)) ℂ :=
  Matrix.of fun Q P => (1 : Matrix _ _ ℂ) Q (shift j P)

theorem trace (hj : 1 ≤ j) : (turnMatrix j).trace = 1 + if j = 1 then 0 else 1 := by
  have diag (P : PlanarMatching (2*j)) :
      turnMatrix j P P = (if P = pairs j then 1 else 0) +
        (if P.clearCaps ∧ P.fixed then 1 else 0) := by
    simp only [turnMatrix,Matrix.of_apply,Matrix.one_apply,eq_comm (a := P) (b := shift j P),
      shift_fixed]
    by_cases h : P = pairs j
    · subst P
      simp [pairs_fixed,pairs_cap hj]
    rw [ite_eq_right h,zero_add]
    by_cases hf : P.fixed
    · have hc : P.clearCaps := Classical.byContradiction fun hn => h (P.pairs_unique hn hf)
      simp [hc,hf]
    simp [hf]
  rw [Matrix.trace]
  simp only [diag_apply,diag,sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true]
  congr 1
  split
  · subst j
    simp [PlanarMatching.no_one]
  · rename_i h
    rw [sum_eq_single (necklace j)]
    · simp [necklace_clear (by omega : 2 ≤ j),necklace_fixed]
    · intro P _ ne
      exact ite_eq_right (fun t => ne (P.unique hj t.1 t.2))
    · simp

open CategoryTheory CategoryTheory.Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
variable {I : ℝ}

abbrev pair (G : Generator I) := 𝟙_ G.V ⊞ G.X.repr

structure MatchingBasis (G : Generator I) (j : ℕ) where
  matching : Module.Basis (PlanarMatching (2*j)) ℂ (𝟙_ G.V ⟶ tensorPow (pair G) (j-1+1))
  rotate : LinearMap.toMatrix matching matching (frobeniusSchurEnd ℂ (pair G) (j-1)) =
    turnMatrix j

theorem MatchingBasis.indicator {G : Generator I} (C : MatchingBasis G j) (hj : 1 ≤ j) :
    frobeniusSchurIndicator ℂ G.X.repr ⟨j,hj⟩ = if j = 1 then 0 else 1 := by
  cases j with
  | zero => omega
  | succ n =>
    have h := additive (biprod.inl : 𝟙_ G.V ⟶ pair G) biprod.fst biprod.inr biprod.snd
      biprod.inl_fst biprod.inr_snd biprod.total n
    have t : frobeniusSchurIndicator ℂ (pair G) n.succPNat = (turnMatrix (n+1)).trace := by
      rw [frobeniusSchurIndicator_succPNat,← C.rotate]
      exact LinearMap.trace_eq_matrix_trace ℂ C.matching _
    rw [t,trace hj,unit_indicator,finrank_endomorphism_simple_eq_one,Nat.cast_one] at h
    exact add_left_cancel h.symm

end Rotation

open Spectral IntermediateField Real

local instance {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] :
    InnerProductSpace ℝ Y := InnerProductSpace.complexToReal

/-- Apply the twist formula to the pivotal rotation in the matching basis. -/
theorem FiniteDepth.of_diagrams {I u : ℝ} {k m : ℕ} [NeZero m]
    {J : Type} [Fintype J] [Nonempty J]
    {T : Triangle.Cups J} {Γ : DimensionGraph J (2*cosh u)}
    (W : WordGraph T Γ k)
    (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    (classification : 29 ≤ k → 21/4 ≤ I)
    {G : Generator I} (C : CenterData G m)
    (twist : ∀ j (hj : 1 ≤ j), CenterData.moment G j = TauCeti.frobeniusSchurIndicator ℂ G.X.repr ⟨j,hj⟩)
    (boxes : ∀ j, 1 ≤ j → j ≤ k → Nonempty (Rotation.MatchingBasis G j)) :
    FiniteDepth I k := by
  apply FiniteDepth.of_center (c := m) W.model hu eq classification (periodField m)
    (C.cyclotomic (twist m (NeZero.pos m))) C
  intro j hj ht
  obtain ⟨R⟩ := boxes j hj ht
  rw [twist j hj,R.indicator hj]
