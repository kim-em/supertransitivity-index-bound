module
public import SpectralBounds.Tower.FiniteTower
public import SpectralBounds.Rotation.MatchingThrough
public import SpectralBounds.Indicators.IndicatorIdentityFormula
public import SpectralBounds.Indicators.TwistOrder
public import SpectralBounds.Diagrams.PairTransport
public import SpectralBounds.Positivity.Bending
import Mathlib.Tactic.Linarith

/-! From shaded categorical inputs to the subfactor index bounds. -/
@[expose] public section
noncomputable section
namespace SpectralBounds
open Spectral Arithmetic IntermediateField Real

open CategoryTheory TauCeti

section

/-- Data of the regular representation and the center. No graph operator,
field bound, state or numerical rotation trace is part of the input. -/
inductive Presented (I : ℝ) (k : ℕ) : Prop where
  | mk {u : ℝ}
      {J : Type} [Fintype J] [Nonempty J]
      (T : Triangle.Cups J)
      (W : ShadedWords T u k)
      (hu : 0 ≤ u) (eq : 2*cosh u = √I)
      (classification : 29 ≤ k → 21/4 ≤ I)
      (two : 2 ≤ k) (hi : 0 ≤ I) (gen : T.Generated)

theorem Presented.finite {I : ℝ} {k : ℕ} (p : Presented I k) : FiniteDepth I k := by
  cases p with
  | @mk u J _ _ T W hu eq cl two hi gen =>
    let G := W.evenGenerator two hi eq gen
    have norm : G.Normalized := W.normalized two hi eq gen
    have tw := G.formula norm (G.indicatorTrace norm)
    obtain ⟨m,hm,C⟩ := G.period
    let _ : NeZero m := ⟨hm.ne'⟩
    exact FiniteDepth.of_diagrams W.words hu eq cl C tw
      (W.matching two hi eq gen)

end
theorem Presented.of_long {I : ℝ} {k : ℕ} (p : 29 ≤ k → Presented I k) : FiniteDepth I k := by
  by_cases h : 29 ≤ k
  · exact (p h).finite
  · exact ⟨fun hk => (h hk).elim, fun hk => (h hk).elim⟩

namespace Spectral.ShadedTower
open CategoryTheory TauCeti Filter
variable {J : Type} {T : Triangle.Cups J} {u I : ℝ} (W : ShadedTower T u)

variable [Fintype J]

theorem finite_at {k : ℕ} (h : W.First k) (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    (hi : 0 ≤ I) (classification : 29 ≤ k → 21/4 ≤ I) (gen : T.Generated) : FiniteDepth I k := by
  apply Presented.of_long
  intro hk
  let := W.simpleSeed true
  let : Nonempty J := ⟨T.S.label.symm (SimpleClasses.classOf (W.seed true))⟩
  exact Presented.mk T ⟨W,h⟩ hu eq classification (by omega) hi gen

theorem uniform (hi : 4 < I) (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    (classification : ∀ k, W.First k → 29 ≤ k → 21/4 ≤ I)
    (P : T.Generated) :
    ∃ k, W.First k ∧ (k:ℝ)+1 < exp (6*I) := by
  obtain ⟨k,h⟩ := W.first (by rw [eq,sq_sqrt (by linarith : 0 ≤ I)]; exact hi)
  exact ⟨k,h,(W.finite_at h hu eq (by linarith) (classification k h) P).uniform hi⟩

theorem asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I : ℝ in atTop, ∀ {J : Type} [Fintype J] {T : Triangle.Cups J} {u : ℝ}
      (W : ShadedTower T u), 0 ≤ u → 0 ≤ I → 2*cosh u = √I →
        T.Generated →
        ∃ k, W.First k ∧ log ((k:ℝ)+1) ≤ (1+ε)*I := by
  filter_upwards [FiniteDepth.asymptotic hε, eventually_gt_atTop (21/4:ℝ)] with I he hi
  intro J _ T u W hu hI eq P
  obtain ⟨k,h⟩ := W.first (by rw [eq,sq_sqrt (by linarith : 0 ≤ I)]; linarith)
  exact ⟨k,h,he k (W.finite_at h hu eq hI (fun _ => hi.le) P)⟩

end Spectral.ShadedTower

theorem Presented.uniform {I : ℝ} {k : ℕ} (p : Presented I k) (hi : 4 < I) :
    (k:ℝ)+1 < exp (6*I) := p.finite.uniform hi

open Filter in
theorem Presented.asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I : ℝ in atTop, ∀ k : ℕ, Presented I k → log ((k:ℝ)+1) ≤ (1+ε)*I := by
  filter_upwards [FiniteDepth.asymptotic hε] with I h k p
  exact h k p.finite
