module
public import SpectralBounds.Positivity.Triple
public import SpectralBounds.Spectrum.Approximate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equal limiting masses on the two parities of an approximate eigenvector. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Filter Real
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {t : ℝ} {A : H →L[ℝ] H} {x y : ℕ → H}

private theorem vanishing_inner {e : ℕ → H} (he : Tendsto e atTop (𝓝 0))
    (hx : ∀ n, ‖x n‖ ≤ 1) : Tendsto (fun n => ⟪e n,x n⟫_ℝ) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp he)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hx n))

theorem half_mass (ht : t ≠ 0) (ha : ∀ a b, ⟪A a,b⟫_ℝ = ⟪a,A b⟫_ℝ)
    (h : ∀ n, ‖x n‖^2 + ‖y n‖^2 = 1)
    (hx : Tendsto (fun n => A (x n) - t • y n) atTop (𝓝 0))
    (hy : Tendsto (fun n => A (y n) - t • x n) atTop (𝓝 0)) :
    Tendsto (fun n => ‖x n‖^2) atTop (𝓝 (1/2)) := by
  have h₁ := vanishing_inner (x := y) hx fun n => by nlinarith [h n,sq_nonneg ‖x n‖]
  have h₂ := vanishing_inner (x := x) hy fun n => by nlinarith [h n,sq_nonneg ‖y n‖]
  have hh := (((h₁.sub h₂).div_const t).add_const 1).div_const 2
  simp only [sub_zero,zero_div,zero_add] at hh
  apply hh.congr
  intro n
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [ha,real_inner_comm (A (y n))]
  field_simp
  nlinarith [congrArg (fun z => t*z) (h n)]

theorem parity_limit (ht : t ≠ 0) (ha : ∀ a b, ⟪A a,b⟫_ℝ = ⟪a,A b⟫_ℝ)
    (P Q : H →L[ℝ] H) (split : ∀ z, P z + Q z = z) (orth : ∀ z, ⟪P z,Q z⟫_ℝ = 0)
    (flip : ∀ z, A (P z) = Q (A z)) (flip' : ∀ z, A (Q z) = P (A z))
    (v : ℕ → H) (hv : ∀ n, ‖v n‖ = 1)
    (he : Tendsto (fun n => A (v n) - t • v n) atTop (𝓝 0)) :
    Tendsto (fun n => ‖P (√2 • v n)‖^2) atTop (𝓝 1) ∧
    Tendsto (fun n => ‖Q (√2 • v n)‖^2) atTop (𝓝 1) ∧
    Tendsto (fun n => A (√2 • v n) - t • (√2 • v n)) atTop (𝓝 0) := by
  have h (n) : ‖P (v n)‖^2 + ‖Q (v n)‖^2 = 1 := by
    have h0 := norm_add_sq_real (P (v n)) (Q (v n))
    rw [split,hv,orth] at h0
    linarith
  have hx : Tendsto (fun n => A (P (v n)) - t • Q (v n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_sub,map_smul,map_zero,flip] using
      (Q.continuous.tendsto 0).comp he
  have hy : Tendsto (fun n => A (Q (v n)) - t • P (v n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_sub,map_smul,map_zero,flip'] using
      (P.continuous.tendsto 0).comp he
  have hP := half_mass (x := fun n => P (v n)) (y := fun n => Q (v n)) ht ha h hx hy
  have hQ := half_mass (x := fun n => Q (v n)) (y := fun n => P (v n)) ht ha
    (fun n => (add_comm _ _).trans (h n)) hy hx
  refine ⟨?_,?_,?_⟩
  · simpa [norm_smul,mul_pow] using hP.const_mul 2
  · simpa [norm_smul,mul_pow] using hQ.const_mul 2
  · simp_rw [map_smul,smul_comm t,← smul_sub]
    simpa using he.const_smul (√2)

/-- Fix one ultrafilter extending the tails, independently of the
simple labels. Ordinary limits such as the parity masses persist. -/
abbrev tails : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

theorem tails_le : tails ≤ atTop := Ultrafilter.of_le _

theorem coefficient_limits {ι : Type*} (c : ℕ → ι → ℝ)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 1)) (hb : ∀ n i, |c n i| ≤ u n * d i) :
    ∃ l : ι → ℝ,
      (∀ i, Tendsto (fun n => c n i) tails (𝓝 (l i))) ∧ ∀ i, |l i / d i| ≤ 1 := by
  have hc : IsCompact {x : ι → ℝ | ∀ i, x i ∈ Set.Icc (-(2*d i)) (2*d i)} :=
    isCompact_pi_infinite fun i => isCompact_Icc
  have he : ∀ᶠ n in atTop, ∀ i, c n i ∈ Set.Icc (-(2*d i)) (2*d i) := by
    filter_upwards [hu.eventually_le_const (by norm_num : (1:ℝ) < 2)] with n hn i
    exact abs_le.mp ((hb n i).trans (mul_le_mul_of_nonneg_right hn (hd i).le))
  obtain ⟨l,_,hl⟩ := hc.ultrafilter_le_nhds' ((Ultrafilter.of atTop).map c)
    (show ∀ᶠ n in tails, ∀ i, c n i ∈ Set.Icc (-(2*d i)) (2*d i) from he.filter_mono tails_le)
  have hlim := tendsto_pi_nhds.mp (show Tendsto c tails (𝓝 l) from hl)
  refine ⟨l,hlim,fun i => ?_⟩
  rw [abs_div,abs_of_pos (hd i),div_le_iff₀ (hd i)]
  exact le_of_tendsto_of_tendsto' (hlim i).abs
    ((hu.mono_left tails_le).mul_const (d i)) fun n => hb n i

theorem Triple.coefficient_state {ι : Type*} (T : Triple ι H)
    (hd : ∀ i, 0 < T.d i) (ξ : ℕ → ι →₀ ℝ) (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 1))
    (hb : ∀ n i, |pair (ξ n) (ξ n) (T.N i)| ≤ u n * T.d i) :
    ∃ l : ι → ℝ,
      (∀ i, Tendsto (fun n => pair (ξ n) (ξ n) (T.N i)) tails (𝓝 (l i))) ∧
      (∀ i, |l i / T.d i| ≤ 1) ∧ PositiveMoments (T.moment l) := by
  obtain ⟨l,hl,hd'⟩ := coefficient_limits _ T.d hd u hu hb
  exact ⟨l,hl,hd',T.positive ξ l hl⟩
