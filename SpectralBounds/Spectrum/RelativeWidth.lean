module
public import SpectralBounds.Spectrum.GraphComparison
public import SpectralBounds.Spectrum.Interval
public import SpectralBounds.Spectrum.FreeComparison
import Mathlib.Tactic.FieldSimp

/-! The comparison at arbitrary index and the relative interval in the abstract. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Real Filter Topology

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : Triple ι H} {s : ℕ} {u I : ℝ}
  {B : Strands T s u} {G : DimensionGraph ι (2*cosh u)} (M : Model B G)

theorem Model.free (hs : 29 ≤ s) (hu : 0 < u)
    (growth : 2*(↑(s+1:ℕ):ℝ)+1 ≤ exp u ^ (s+1)) {v t : ℝ}
    (hv : u/2 ≤ v) (hlt : v < u) (ht : t ∈ spectrum ℝ M.A) (he : |t| = 2*cosh v) :
    exp ((2*v-u)*s) ≤ 1024 * (2*cosh u)^5 * exp u^4 / (exp u-1)^4 := by
  have hv' : 0 < v := by linarith
  obtain ⟨w,hw,_,e,⟨a⟩⟩ := M.state (by omega) hu.le t ht
    (by linarith [cosh_strictMonoOn hv'.le hu.le hlt])
    (by linarith [cosh_strictMonoOn (le_refl (0:ℝ)) hv'.le hv', cosh_zero])
  have : w = v := cosh_strictMonoOn.injOn hw hv'.le (by linarith)
  subst w
  exact free_comparison hs hu hv hlt growth a.input

def relativeWidth (I : ℝ) (s : ℕ) := 2/√I + exp (28 * (log I / (s:ℝ)))

theorem relative_bound (hi : 21/4 ≤ I) (hu : 0 ≤ u) (eq : 2*cosh u = √I) :
    2 + 2*cosh ((1+28/(s:ℝ))*u) ≤ relativeWidth I s * √I := by
  have hi' : 0 < I := by linarith
  have h : u ≤ log I := by
    rw [le_log_iff_exp_le hi']
    rw [cosh_eq] at eq
    nlinarith [exp_pos (-u),sq_sqrt hi'.le,sq_nonneg (√I-1)]
  have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ 28/(s:ℝ) by positivity)
  have h₂ := mul_nonneg (show 0 ≤ 28/(s:ℝ) by positivity) hu
  let a := 28*(log I/(s:ℝ))
  have h₃ : (1+28/(s:ℝ))*u ≤ a+u := by unfold a; rw [← mul_div_assoc, mul_comm 28, mul_div_assoc]; linarith
  have h₄ : -((1+28/(s:ℝ))*u) ≤ a+ -u := by unfold a; rw [← mul_div_assoc, mul_comm 28, mul_div_assoc]; linarith
  have hx := exp_le_exp.mpr h₃
  have hy := exp_le_exp.mpr h₄
  rw [exp_add] at hx hy
  unfold relativeWidth
  rw [add_mul _ _ (√I),div_mul_cancel₀ _ (sqrt_pos.mpr hi').ne',← eq,cosh_eq,cosh_eq]
  change _ ≤ 2 + exp a * _
  linarith only [hx,hy]

theorem Model.relative (hs : 29 ≤ s) (hi : 21/4 ≤ I) (hu : 0 ≤ u)
    (eq : 2*cosh u = √I) {t : ℝ} (ht : t ∈ spectrum ℝ M.A) (hlt : t^2 < I) :
    t^2 ≤ relativeWidth I s * √I := by
  have hne : |t| ≠ 2*cosh u := by
    rw [eq]
    intro h
    have he := congrArg (· ^ 2) h
    rw [sq_abs,sq_sqrt (by linarith)] at he
    exact hlt.ne he
  exact (M.squared hs (lower_parameter hi hu eq) t ht hne).trans (relative_bound hi hu eq)

theorem relativeWidth_tendsto {α : Type*} {l : Filter α} {I : α → ℝ} {s : α → ℕ}
    (hi : Tendsto I l atTop) (hs : Tendsto (fun i => log (I i) / (s i:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => relativeWidth (I i) (s i)) l (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_sqrt_atTop.comp hi)
  simpa [relativeWidth, Function.comp_def] using h.add (Real.continuous_exp.continuousAt.tendsto.comp (hs.const_mul 28))

end SpectralBounds.Spectral
