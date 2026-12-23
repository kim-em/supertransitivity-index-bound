module
public import SpectralBounds.SubfactorTheorems
public import SpectralBounds.Positivity.Bending
public import TauCeti.Combinatorics.PlanarMatching.Counting
public import TauCeti.CategoryTheory.Linear.Biproduct

/-! Detect the first split from box dimensions. Moving a self-dual
strand across a Hom space gives the ballot recurrence. At the first
discrepancy the excess propagates unchanged along the last diagonal. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.FirstSplit
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti
attribute [local instance] Abelian.hasFiniteBiproducts
variable {ι : Type} (T : Triangle.Cups ι)

theorem move (X Y : T.S.C) : rank T (X ⊗ T.U) Y = rank T X (Y ⊗ T.U) :=
  (tensorRightHomLinearEquiv ℂ X T.U T.Uᘁ Y).finrank_eq.trans
    (Linear.homCongr ℂ (Iso.refl X) ((tensorLeft Y).mapIso T.selfDual)).finrank_eq

def bendEquiv (X : T.S.C) (a b : ℕ) :
    (power T X a ⟶ power T X b) ≃ₗ[ℂ] (X ⟶ power T X (a+b)) := by
  induction a generalizing b with
  | zero => rw [Nat.zero_add,power]
  | succ a ih =>
    rw [show a+1+b = a+(b+1) by omega]
    exact (tensorRightHomLinearEquiv ℂ (power T X a) T.U T.Uᘁ (power T X b)).trans
      ((Linear.homCongr ℂ (Iso.refl _) ((tensorLeft _).mapIso T.selfDual)).trans (ih (b+1)))

theorem fold (X : T.S.C) (a b : ℕ) :
    rank T (power T X a) (power T X b) = rank T X (power T X (a+b)) :=
  (bendEquiv T X a b).finrank_eq

variable (X : ℕ → T.S.C) (start : X 0 ⊗ T.U ≅ X 1)
  (fork : ∀ j, 1 ≤ j → (X j ⊗ T.U ≅ X (j+1) ⊞ X (j-1)))

def H (a b : ℕ) := rank T (X a) (power T (X 0) b)

include start in
theorem first (Y : T.S.C) : rank T (X 1) Y = rank T (X 0) (Y ⊗ T.U) :=
  (Linear.homCongr ℂ start.symm (Iso.refl Y)).finrank_eq.trans (move T _ _)

include fork in
theorem step (a : ℕ) (Y : T.S.C) :
    rank T (X (a+2)) Y + rank T (X a) Y = rank T (X (a+1)) (Y ⊗ T.U) := by
  rw [← move,rank,rank,rank,← finrank_hom_biprod]
  exact (Linear.homCongr ℂ (fork (a+1) (by omega)).symm (Iso.refl Y)).finrank_eq

theorem ballot (r : ℕ) : halfCount (r+r) 0 = catalan r := by
  simpa [halfCount_zero_zero, Nat.mul_two, ← two_mul] using
    (sum_halfCount_mul_eq_catalan (n := r+r) (m := 0) (by simp))

variable {s : ℕ}
  (agree : ∀ j ≤ s, rank T (power T (X 0) j) (power T (X 0) j) = catalan j)
include start fork agree in
theorem propagate (a b r : ℕ) (e : a+b = r+r) (le : r ≤ s+1) :
    H T X a b + catalan r = halfCount b a + H T X 0 (r+r) := by
  induction a using Nat.twoStepInduction generalizing b r with
  | zero =>
    rw [Nat.zero_add] at e
    rw [e,ballot,add_comm]
  | one =>
    have t : H T X 1 b = H T X 0 (b+1) := first T X start _
    rw [t,← halfCount_succ_zero,show b+1 = r+r by omega,ballot,add_comm]
  | more a ih ih' =>
    obtain ⟨r,rfl⟩ : ∃ l, r = l+1 := ⟨r-1,by omega⟩
    have t : H T X (a+2) b + H T X a b = H T X (a+1) (b+1) := step T X fork _ _
    have u := ih b r (by omega) (by omega)
    have v := ih' (b+1) (r+1) (by omega) le
    have w : H T X 0 (r+r) = catalan r := (fold T (X 0) r r).symm.trans (agree r (by omega))
    rw [halfCount_succ_succ] at v
    omega

include start fork in
theorem diagonal (a b : ℕ) :
    rank T (X (a+1)) (X (b+1)) = rank T (X a) (X b) + rank T (X (a+b+2)) (X 0) := by
  induction b generalizing a with
  | zero =>
    have h := step T X fork a (X 0)
    have t : rank T (X (a+1)) (X 0 ⊗ T.U) = rank T (X (a+1)) (X 1) :=
      (Linear.homCongr ℂ (Iso.refl _) start).finrank_eq
    exact t.symm.trans (h.symm.trans (Nat.add_comm _ _))
  | succ b ih =>
    have h := step T X fork a (X (b+1))
    have t : rank T (X (a+1)) (X (b+1) ⊗ T.U) =
        rank T (X (a+1)) (X (b+2)) + rank T (X (a+1)) (X b) := by
      rw [rank,rank,rank,← finrank_homTo_biprod]
      exact (Linear.homCongr ℂ (Iso.refl _) (fork (b+1) (by omega))).finrank_eq
    have u := ih (a+1)
    rw [show a+1+b+2 = a+(b+1)+2 by omega] at u
    change rank T (X (a+2)) (X (b+1)) = _ at u
    change rank T (X (a+1)) (X (b+2)) = _
    omega

include start fork agree in
theorem excess (j : ℕ) (hj : j ≤ s+1) :
    rank T (X j) (X j) + catalan j =
      1 + rank T (power T (X 0) j) (power T (X 0) j) := by
  induction j with
  | zero => simp [power,add_comm]
  | succ j ih =>
    have h := ih (by omega)
    rw [agree j (by omega)] at h
    have t := propagate T X start fork agree (j+j+2) 0 (j+1) (by omega) hj
    rw [halfCount_zero_succ,H,H,← fold T (X 0) (j+1) (j+1),show power T (X 0) 0 = X 0 from rfl] at t
    rw [diagonal T X start fork]
    omega

include start fork agree in
theorem split (proper : rank T (power T (X 0) (s+1)) (power T (X 0) (s+1)) ≠ catalan (s+1)) :
    2 ≤ rank T (X (s+1)) (X (s+1)) := by
  have a := excess T X start fork agree s (by omega)
  rw [agree s le_rfl] at a
  have b := excess T X start fork agree (s+1) le_rfl
  have c := diagonal T X start fork s s
  omega

end SpectralBounds.Spectral.FirstSplit
