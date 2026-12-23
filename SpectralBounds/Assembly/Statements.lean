module
public import SpectralBounds.Assembly.Realization
public import SpectralBounds.Graphs.Components

/-! The degree estimate and the individual principal graph formulation. -/
@[expose] public section
noncomputable section
namespace SpectralBounds
open Arithmetic Spectral IntermediateField Real

/-- The degree bound with the actual field of the index inside ℂ. -/
theorem Arithmetic.TwistData.index_degree {I : ℝ} {k m : ℕ} [NeZero m]
    {Z : Type} [Fintype Z] (D : TwistData Z m k (I-1))
    (hi : (I : ℂ) ∈ periodField m)
    (field : ∀ i, (D.w i : ℂ) ∈ ℚ⟮(I : ℂ)⟯) (hd : 4 ≤ I) (hk : 1 ≤ k) :
    let E := (Module.finrank ℚ ℚ⟮(I : ℂ)⟯ : ℝ)
    (k:ℝ) ≤ 576 * E * (I-1)^2 * log (32 * E * (I-1))^2 := by
  let L := periodField m
  let x : L := ⟨I,hi⟩
  have he : Module.finrank ℚ ℚ⟮x⟯ = Module.finrank ℚ ℚ⟮(I : ℂ)⟯ := by
    have ht := (liftAlgEquiv ℚ⟮x⟯).toLinearEquiv.finrank_eq
    rw [lift_adjoin_simple] at ht
    exact ht
  dsimp only
  rw [← he]
  apply D.degree L ℚ⟮x⟯ _ (by linarith) hk
  intro i
  have t : (D.w i : ℂ) ∈ lift ℚ⟮x⟯ := by
    rw [lift_adjoin_simple]
    exact field i
  exact t

/-- The indicator estimate uses the actual even part and no small-index classification. -/
theorem Spectral.ShadedWords.degree {I u : ℝ} {k : ℕ} {J : Type} [Fintype J]
    {T : Triangle.Cups J} (W : ShadedWords T u k) (hd : 4 ≤ I) (two : 2 ≤ k)
    (eq : 2*cosh u = √I) (gen : T.Generated) :
    let E := (Module.finrank ℚ ℚ⟮(I : ℂ)⟯ : ℝ)
    (k:ℝ) ≤ 576 * E * (I-1)^2 * log (32 * E * (I-1))^2 := by
  have hi : 0 ≤ I := by linarith
  have hk : 1 ≤ k := by omega
  let G := W.evenGenerator two hi eq gen
  have norm : G.Normalized := W.normalized two hi eq gen
  let := G.centerFinite
  have tw := G.formula norm (G.indicatorTrace norm)
  obtain ⟨m,hm,C⟩ := G.period
  let _ : NeZero m := ⟨hm.ne'⟩
  have moments : ∀ j, 1 ≤ j → j ≤ k → CenterData.moment G j = if j = 1 then 0 else 1 := by
    intro j hj ht
    obtain ⟨B⟩ := W.matching two hi eq gen j hj ht
    rw [tw j hj,B.indicator hj]
  exact (C.twists moments hk).index_degree (C.cyclotomic (tw m (NeZero.pos m)))
    (CenterData.field G) hd hk

theorem Presented.degree {I : ℝ} {k : ℕ} (P : Presented I k) (hd : 4 ≤ I) :
    let E := (Module.finrank ℚ ℚ⟮(I : ℂ)⟯ : ℝ)
    (k:ℝ) ≤ 576 * E * (I-1)^2 * log (32 * E * (I-1))^2 := by
  cases P with
  | @mk u J _ _ T W hu eq cl two hi gen =>
    exact W.degree hd two eq gen

namespace Spectral.Model
variable {ι V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : Triple ι H} {s : ℕ} {u : ℝ}
  {B : Strands T s u} {G : DimensionGraph ι (2*cosh u)} (M : Model B G)

theorem comparison (hs : 29 ≤ s) (hq : 17/10 ≤ exp u) {v t : ℝ}
    (ht : t ∈ spectrum ℝ M.A) (lo : 2 < |t|) (hi : |t| < 2*cosh u) (he : |t| = 2*cosh v) :
    2*v ≤ (1+28/(s:ℝ))*u := by
  obtain ⟨w,hw,hw',e,⟨a⟩⟩ := M.state (by omega) (one_le_exp_iff.mp (by linarith)) t ht hi.ne lo
  have h : v ≤ w := by
    by_contra! h
    linarith [cosh_strictMonoOn hw (hw.trans h.le) h]
  linarith [a.comparison hs hq hw']

include M in
theorem component_comparison (hs : 29 ≤ s) (hq : 17/10 ≤ exp u)
    {F : DimensionGraph V (2*cosh u)} (C : F.Component G) (J : G.Reversal)
    (R : F.Reversal) {v t : ℝ}
    (ht : t ∈ spectrum ℝ (R.adjacency (K := ℂ) (mul_pos (by norm_num) (cosh_pos u))))
    (lo : 2 < |t|) (hi : |t| < 2*cosh u) (he : |t| = 2*cosh v) :
    2*v ≤ (1+28/(s:ℝ))*u := by
  have hp : 0 < 2*cosh u := mul_pos (by norm_num) (cosh_pos u)
  exact M.comparison hs hq (C.spectrum_subset J M.adj (R.apply hp) (R.selfAdjoint hp) ht) lo hi he

end Spectral.Model
end SpectralBounds
