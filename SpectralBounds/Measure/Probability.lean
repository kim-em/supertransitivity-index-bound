module
public import SpectralBounds.Measure.PositiveMoments

/-! Probability normalization of the representing measure on the strand algebra. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.ProductState
open Real MeasureTheory Set Filter

variable {ι : Type*} {s : ℕ} {u v : ℝ} (a : ProductState ι u v s)

theorem mass_one : a.F 1 = 1 := by
  have h (b) : (a.words b 0).second = 1 := by
    obtain ⟨r,hr⟩ := a.initial b 0 (Nat.zero_le _)
    rw [(a.words b 0).simple hr]
    simp [D,p,chain]
  rw [show (1 : ℝ → ℝ) = p 0 by ext; simp [p,chain],a.moments,h,h]
  norm_num

theorem probability :
    ∃ μ : Measure (Icc (-(2*cosh u)) (2*cosh u)), IsProbabilityMeasure μ ∧
      (∀ f : ℝ → ℝ, Continuous f → ∫ x, f x.val ∂μ = a.F f) ∧
      ∀ j, ∫ x, p j x.val ∂μ = ((a.words true j).second + (a.words false j).second)/2 := by
  let M : Atomic (2*cosh u) :=
    { L := a.F
      pos f hf hf' := by
        simpa using a.supp 0 f continuous_const hf hf' }
  obtain ⟨μ,hμ,h⟩ := limit_measure (by positivity : 0 < 2*cosh u) (fun _ => M) 1
    (fun _ => a.mass_one)
  have hi (f : ℝ → ℝ) (hf : Continuous f) : ∫ x, f x.val ∂μ = a.F f :=
    h f hf _ (Eventually.of_forall fun _ => rfl)
  refine ⟨μ,⟨?_⟩,hi,fun j => (hi _ (continuous_p j)).trans (a.moments j)⟩
  rw [← ENNReal.toReal_eq_one_iff]
  simpa [Measure.real] using (hi 1 continuous_const).trans a.mass_one
