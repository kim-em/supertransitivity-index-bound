module
public import SpectralBounds.Graphs.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finitely supported approximate eigenvectors at real spectral values. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {t ε : ℝ}

theorem approximate {A : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    (ht : t ∈ spectrum ℝ A) (he : 0 < ε) :
    ∃ v : H, ‖A v - t • v‖ < ε * ‖v‖ := by
  let r := ε/2
  have hr : 0 < r := by unfold r; positivity
  let f (x : ℝ) := max (r-|x-t|) 0
  have hf : ContinuousOn f (spectrum ℝ A) := by unfold f; fun_prop
  let P := cfc f A
  have hp : r ≤ ‖P‖ := by
    simpa [f,Real.norm_eq_abs,hr.le,abs_of_pos hr] using norm_apply_le_norm_cfc f A ht hf ha
  have hq : ‖A * P - t • P‖ ≤ r*r := by
    have h : A * P - t • P = cfc (fun x => (x-t)*f x) A := by
      simp only [sub_mul]
      rw [cfc_sub (fun x => x*f x) (fun x => t*f x) A (continuousOn_id.mul hf)
        (continuousOn_const.mul hf),cfc_mul (fun x : ℝ => x) f A continuousOn_id hf,
        cfc_id' ℝ A ha,cfc_const_mul t f A hf]
    rw [h]
    apply norm_cfc_le (by positivity)
    intro x _
    rw [Real.norm_eq_abs,abs_mul]
    by_cases h' : |x-t| ≤ r
    · unfold f
      rw [max_eq_left (sub_nonneg.mpr h'),abs_of_nonneg (sub_nonneg.mpr h')]
      exact mul_le_mul h' (sub_le_self _ (abs_nonneg _)) (sub_nonneg.mpr h') hr.le
    · simp [f,max_eq_right (sub_nonpos.mpr (le_of_not_ge h')),mul_self_nonneg]
  by_contra! h
  have hu : ‖P‖ ≤ r/2 := by
    apply P.opNorm_le_bound (by positivity)
    intro x
    have hl := (h (P x)).trans (((A * P - t • P).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg x)))
    have hε : ε = 2*r := by unfold r; ring
    rw [hε] at hl
    apply le_of_mul_le_mul_left _ hr
    linarith
  linarith

theorem finite_approximate {V : Type*}
    {A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2}
    (ha : IsSelfAdjoint A) (ht : t ∈ spectrum ℝ A) (he : 0 < ε) :
    ∃ v : lp (fun _ : V => ℂ) 2, (Function.support v).Finite ∧
      ‖A v - t • v‖ < ε * ‖v‖ := by
  classical
  obtain ⟨v,hv⟩ := approximate ha ht he
  have lim := (lp.hasSum_single (by simp) v)
  rw [HasSum] at lim
  have ev := (((A.continuous.tendsto v).comp lim).sub (lim.const_smul t)).norm.eventually_lt
    (lim.norm.const_mul ε) hv
  obtain ⟨s,hs⟩ := ev.exists
  refine ⟨_,?_,hs⟩
  apply s.finite_toSet.subset
  intro i hi
  by_contra hn
  exact hi (by
    rw [FunLike.coe_sum,Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj => by
      have hne : i ≠ j := by rintro rfl; exact hn hj
      simp [hne])

variable {V : Type*}

abbrev Space (V : Type*) (K : Type) [NormedAddCommGroup K] := lp (fun _ : V => K) 2

def component (v : Space V ℂ) (L : ℂ →ₗ[ℝ] ℝ) (h : ∀ z, ‖L z‖ ≤ ‖z‖) : Space V ℝ :=
  ⟨fun x => L (v x), (lp.memℓp v).mono' (fun _ => h _)⟩

theorem real_approximate {δ : ℝ} (G : DimensionGraph V δ)
    {A : Space V ℂ →L[ℂ] Space V ℂ} {R : Space V ℝ →L[ℝ] Space V ℝ}
    (ha : IsSelfAdjoint A) (ht : t ∈ spectrum ℝ A)
    (adj : ∀ v x, A v x = ∑ i, v (G.target x i))
    (realAdj : ∀ v x, R v x = ∑ i, v (G.target x i)) (he : 0 < ε) :
    ∃ w : Space V ℝ, (Function.support w).Finite ∧ ‖R w - t • w‖ < ε * ‖w‖ := by
  obtain ⟨v,hf,hv⟩ := finite_approximate ha ht (half_pos he)
  have hr (z : ℂ) : ‖Complex.reLm z‖ ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hi (z : ℂ) : ‖Complex.imLm z‖ ≤ ‖z‖ := Complex.abs_im_le_norm z
  let a := component v Complex.reLm hr
  let b := component v Complex.imLm hi
  have hnorm : ‖v‖ ≤ ‖a‖ + ‖b‖ := by
    let av : Space V ℂ := ⟨fun x => (a x : ℂ), (lp.memℓp a).mono' fun x => by simp⟩
    let bv : Space V ℂ := ⟨fun x => (b x : ℂ)*Complex.I, (lp.memℓp b).mono' fun x => by simp⟩
    have ea : ‖av‖ ≤ ‖a‖ := lp.norm_mono (by simp) fun x => by
      change ‖(a x : ℂ)‖ ≤ ‖a x‖
      simp
    have eb : ‖bv‖ ≤ ‖b‖ := lp.norm_mono (by simp) fun x => by
      change ‖(b x : ℂ)*Complex.I‖ ≤ ‖b x‖
      simp
    have e : v = av + bv := by
      apply lp.ext
      funext x
      exact (Complex.re_add_im (v x)).symm
    exact (congrArg norm e).le.trans ((norm_add_le _ _).trans (add_le_add ea eb))
  have bound (L : ℂ →ₗ[ℝ] ℝ) (h : ∀ z, ‖L z‖ ≤ ‖z‖)
      (hle : ‖v‖ ≤ 2*‖component v L h‖) :
      ∃ w : Space V ℝ, (Function.support w).Finite ∧ ‖R w - t • w‖ < ε * ‖w‖ := by
    refine ⟨component v L h,hf.subset ?_,?_⟩
    · intro x hx e
      exact hx (show L (v x) = 0 by rw [e,map_zero])
    · have hb : ‖R (component v L h) - t • component v L h‖ ≤ ‖A v - t • v‖ := by
        apply lp.norm_mono (by simp)
        intro x
        refine le_trans ?_ (h ((A v - t • v) x))
        change ‖R (component v L h) x - t • L (v x)‖ ≤ ‖L (A v x - t • v x)‖
        rw [realAdj,adj,map_sub,map_sum,map_smul]
        exact le_rfl
      exact hb.trans_lt (hv.trans_le (by nlinarith))
  rcases le_total ‖a‖ ‖b‖ with h|h
  · exact bound _ hi (by change ‖v‖ ≤ 2*‖b‖; linarith)
  · exact bound _ hr (by change ‖v‖ ≤ 2*‖a‖; linarith)

theorem real_sequence {δ : ℝ} (G : DimensionGraph V δ)
    {A : Space V ℂ →L[ℂ] Space V ℂ} {R : Space V ℝ →L[ℝ] Space V ℝ}
    (ha : IsSelfAdjoint A) (ht : t ∈ spectrum ℝ A)
    (adj : ∀ v x, A v x = ∑ i, v (G.target x i))
    (realAdj : ∀ v x, R v x = ∑ i, v (G.target x i)) :
    ∃ v : ℕ → Space V ℝ, (∀ n, (Function.support (v n)).Finite) ∧
      (∀ n, ‖v n‖ = 1) ∧ Tendsto (fun n => R (v n) - t • v n) atTop (𝓝 0) := by
  have h (n : ℕ) := real_approximate G ha ht adj realAdj
    (by positivity : 0 < 1/((n:ℝ)+1))
  choose w hf hw using h
  have hp (n) : 0 < ‖w n‖ := by
    by_contra! h
    exact (norm_nonneg _).not_gt ((hw n).trans_le
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
  refine ⟨fun n => ‖w n‖⁻¹ • w n,fun n => (hf n).subset ?_,fun n => ?_,?_⟩
  · intro i hi e
    exact hi (show ‖w n‖⁻¹ • w n i = (0 : ℝ) by rw [e,smul_zero])
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp n)),inv_mul_cancel₀ (hp n).ne']
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [map_smul,smul_comm t,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hp n)),inv_mul_le_iff₀ (hp n),mul_comm ‖w n‖]
    exact (hw n).le
