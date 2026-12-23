module
public import SpectralBounds.Measure.Quadrature
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-! A single representing measure for the two averaged moment sequences. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open MeasureTheory Set Filter
open scoped CompactlySupported Topology

variable {δ : ℝ}

theorem Atomic.mono (M : Atomic δ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, |x| ≤ δ → f x ≤ g x) :
    M.L f ≤ M.L g := by
  have := M.pos (g-f) (hg.sub hf) fun x hx => sub_nonneg.mpr (h x hx)
  rwa [map_sub,sub_nonneg] at this

set_option backward.isDefEq.respectTransparency.types false in
theorem limit_measure (hd : 0 < δ) (M : ℕ → Atomic δ)
    (c : ℝ) (hc : ∀ n, (M n).L 1 = c) :
    ∃ μ : Measure (Icc (-δ) δ), IsFiniteMeasure μ ∧
      ∀ f : ℝ → ℝ, Continuous f → ∀ y, (∀ᶠ n in atTop, (M n).L f = y) →
        ∫ x, f x.val ∂μ = y := by
  let K := Icc (-δ) δ
  have hd' : -δ ≤ δ := by linarith
  let p := projIcc (-δ) δ hd'
  have hp : Continuous p := continuous_projIcc
  let F (n : ℕ) (g : C_c(K,ℝ)) := (M n).L (fun x => g (p x))
  have hconst (n : ℕ) (r : ℝ) : (M n).L (fun _ => r) = r*c := by
    rw [show (fun _ : ℝ => r) = r • (1 : ℝ → ℝ) by ext; simp,map_smul,hc,smul_eq_mul]
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have lim (g : C_c(K,ℝ)) :
      ∃ y ∈ Icc (-‖g.toBoundedContinuousFunction‖ * c) (‖g.toBoundedContinuousFunction‖ * c),
        Tendsto (fun n => F n g) u (𝓝 y) := by
    simp only [Tendsto, ← Ultrafilter.coe_map]
    apply IsCompact.ultrafilter_le_nhds' isCompact_Icc
    simp only [Ultrafilter.mem_map]
    filter_upwards with n
    have b (x : ℝ) : |g (p x)| ≤ ‖g.toBoundedContinuousFunction‖ :=
      g.toBoundedContinuousFunction.norm_coe_le_norm (p x)
    change F n g ∈ Icc _ _
    rw [← hconst n,← hconst n]
    exact ⟨(M n).mono continuous_const (g.continuous.comp hp) (fun x _ => (abs_le.mp (b x)).1),
      (M n).mono (g.continuous.comp hp) continuous_const (fun x _ => (abs_le.mp (b x)).2)⟩
  choose L _ hL using lim
  let A : C_c(K,ℝ) →ₚ[ℝ] ℝ :=
    { toFun := L
      map_add' f g := by
        apply tendsto_nhds_unique (hL (f+g))
        exact ((hL f).add (hL g)).congr fun n =>
          ((M n).L.map_add (fun x => f (p x)) (fun x => g (p x))).symm
      map_smul' r g := by
        apply tendsto_nhds_unique (hL (r • g))
        exact ((hL g).const_smul r).congr fun n =>
          ((M n).L.map_smul r (fun x => g (p x))).symm
      monotone' f g h := le_of_tendsto_of_tendsto' (hL f) (hL g) fun n =>
        (M n).mono (f.continuous.comp hp) (g.continuous.comp hp) fun x _ => h (p x) }
  refine ⟨RealRMK.rieszMeasure A, inferInstance, fun f hf y hy => ?_⟩
  let g : C_c(K,ℝ) :=
    { toFun := fun x => f x.val
      continuous_toFun := hf.comp continuous_subtypeVal
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  change ∫ x, g x ∂RealRMK.rieszMeasure A = y
  rw [RealRMK.integral_rieszMeasure]
  apply tendsto_nhds_unique (hL g)
  apply tendsto_const_nhds.congr'
  have he (x : ℝ) (hx : |x| ≤ δ) : g (p x) = f x := by
    simp [p,projIcc_of_mem _ (abs_le.mp hx),g]
  filter_upwards [hy.filter_mono (Ultrafilter.of_le atTop)] with n hn
  rw [← hn]
  exact le_antisymm ((M n).mono hf (g.continuous.comp hp) fun x hx => (he x hx).ge)
    ((M n).mono (g.continuous.comp hp) hf fun x hx => (he x hx).le)

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem Hankel.measure {a : ℕ → ℝ} {z : ℕ → H} (h : Hankel δ z)
    (hw : ∀ j, ⟪z 0,z j⟫_ℝ = word a j) :
    ∃ μ : Measure (Icc (-δ) δ), IsFiniteMeasure μ ∧
      (∀ j : ℕ, ∫ x, x.val ^ j ∂μ = word a j) ∧
      ∀ j, ∫ x, p j x.val ∂μ = a j := by
  choose M hM using h.quadrature
  have hm (n j : ℕ) (hj : j ≤ n) : (M n).L (fun x => x^j) = word a j := by
    rw [hM n j hj,hw]
  obtain ⟨μ,hμ,hlim⟩ := limit_measure h.pos M (word a 0) fun n => by
    simpa using! hm n 0 (Nat.zero_le n)
  refine ⟨μ,hμ,fun j => hlim _ (continuous_id.pow j) _ ?_,
    fun j => hlim _ (continuous_p j) _ ?_⟩
  · filter_upwards [eventually_ge_atTop j] with n hn using hm n j hn
  · filter_upwards [eventually_ge_atTop j] with n hn
    simpa [invert_word] using transform_moments (M n) (hm n) j 0 (by omega)

theorem Hankel.functional {a : ℕ → ℝ} {z : ℕ → H} (h : Hankel δ z)
    (hw : ∀ j, ⟪z 0,z j⟫_ℝ = word a j) :
    ∃ F : Functional, Supported F δ ∧ ∀ j, F (p j) = a j := by
  obtain ⟨μ,hμ,_,hm⟩ := h.measure hw
  have hi (f : tests) : Integrable (fun x => f.val x.val) μ :=
    ((show Continuous f.val from f.property).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : tests →ₗ[ℝ] ℝ :=
    { toFun f := ∫ x, f.val x.val ∂μ
      map_add' f g := integral_add (hi f) (hi g)
      map_smul' c f := integral_smul c _ }
  obtain ⟨F,hF,hp⟩ := extend_state (δ := δ) L fun f g e =>
    integral_mono (hi f) (hi g) fun x => e _ (abs_le.mpr x.property)
  exact ⟨F,hF,fun j => (hp j).trans (hm j)⟩
