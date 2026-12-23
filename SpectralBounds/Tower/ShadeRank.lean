module
public import SpectralBounds.Tower.FirstSplit

/-! Passing a single letter through the marked cut exchanges the two
source components. Their positive box dimensions therefore coincide. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.FirstSplit
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti TauCeti.SplitK0
attribute [local instance] Abelian.hasFiniteBiproducts
variable {ι : Type} (T : Triangle.Cups ι)

theorem source_congr {X Y : T.S.C} (h : of X = of Y) (Z : T.S.C) :
    rank T X Z = rank T Y Z := by
  obtain ⟨S,⟨e⟩⟩ := of_eq_of_iff.mp h
  have t := (Linear.homCongr ℂ e (Iso.refl Z)).finrank_eq
  rw [finrank_hom_biprod,finrank_hom_biprod] at t
  exact Nat.add_right_cancel t

theorem target_congr {X Y : T.S.C} (h : of X = of Y) (Z : T.S.C) :
    rank T Z X = rank T Z Y := by
  obtain ⟨S,⟨e⟩⟩ := of_eq_of_iff.mp h
  have t := (Linear.homCongr ℂ (Iso.refl Z) e).finrank_eq
  rw [finrank_homTo_biprod,finrank_homTo_biprod] at t
  exact Nat.add_right_cancel t

theorem prepend {X Y : T.S.C} (h : of X * of T.U = of T.U * of Y) (k : ℕ) :
    of (power T X (k+1)) = of (T.U ⊗ power T Y k) := by
  induction k with
  | zero => rw [power,power,power,← of_mul_of,h,of_mul_of]
  | succ k ih =>
    change of (power T X (k+1) ⊗ T.U) = of (T.U ⊗ (power T Y k ⊗ T.U))
    rw [← of_mul_of,ih,← of_mul_of,mul_assoc,of_mul_of,of_mul_of]

theorem change_source (X Y : T.S.C) (h : of X * of T.U = of T.U * of Y)
    (g : of Y * of T.U = of T.U * of X) (j : ℕ) :
    rank T (power T X (j+1)) (power T X (j+1)) =
    rank T (power T Y (j+1)) (power T Y (j+1)) := by
  let k := j+1+j
  have t : of (T.Uᘁ ⊗ X) = of (Y ⊗ T.U) := by
    rw [← of_mul_of,of_congr T.selfDual,← g,of_mul_of]
  rw [fold,fold,show j+1+(j+1) = k+1 by omega,target_congr T (prepend T h k)]
  exact (Triangle.leftBend T.U (power T Y k) X).finrank_eq.trans
    ((source_congr T t _).trans (move T Y _))

end SpectralBounds.Spectral.FirstSplit
