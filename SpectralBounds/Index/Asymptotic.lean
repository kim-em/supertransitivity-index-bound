module
public import SpectralBounds.Index.SharpIndex
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform asymptotics from the prime number theorem. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Real Filter
open scoped Topology

theorem sharpCut_limit :
    Tendsto (fun I : ℝ => (sharpCut I:ℝ) / I) atTop (𝓝 1) := by
  let f := fun I : ℝ => I + 7*√I
  have hf : Tendsto f atTop atTop :=
    tendsto_atTop_mono (f := id) (fun I => le_add_of_nonneg_right (by positivity)) tendsto_id
  have h : Tendsto (fun I : ℝ => f I / I) atTop (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds (x := (7:ℝ)) |>.div_atTop tendsto_sqrt_atTop)
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with I hi
    dsimp [f]
    field_simp
    nlinarith [sq_sqrt hi.le]
  have h1 := (tendsto_nat_ceil_div_atTop.comp hf).mul h
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with I hi
  change (sharpCut I:ℝ)/f I * (f I/I) = _
  exact div_mul_div_cancel₀ (by unfold f; positivity)

theorem sharp_log_limit :
    Tendsto (fun I : ℝ => log (I^8 * primorial (sharpCut I)) / I) atTop (𝓝 1) := by
  have ht : Tendsto sharpCut atTop atTop := by
    apply tendsto_nat_ceil_atTop.comp
    exact tendsto_atTop_mono (f := id) (fun I => le_add_of_nonneg_right (by positivity)) tendsto_id
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 8).add
    ((Nat.tendsto_log_primorial_div_atTop.comp ht).mul sharpCut_limit)
  rw [mul_one, mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually (eventually_gt_atTop 0)] with I hi hp
  have hn : (primorial (sharpCut I):ℝ) ≠ 0 := by exact_mod_cast primorial_ne_zero _
  have hp' : (sharpCut I:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.comp_apply, id_eq, log_mul (by positivity : I^8 ≠ 0) hn, log_pow,
    div_mul_div_cancel₀ hp', add_div, mul_div_assoc]
  norm_num

theorem sharp_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I : ℝ in atTop, ∀ n : ℝ, 0 < n →
      (exp I ≤ n → n ≤ I^8 * primorial (sharpCut I)) → log n ≤ (1+ε)*I := by
  filter_upwards [eventually_gt_atTop (0:ℝ), sharp_log_limit.eventually
    (gt_mem_nhds (show 1 < 1+ε by linarith))] with I hi h
  intro n hn hbound
  rcases le_total (exp I) n with he|he
  · exact (log_le_log hn (hbound he)).trans ((div_lt_iff₀ hi).mp h).le
  · exact ((log_le_iff_le_exp hn).mpr he).trans (by nlinarith)
