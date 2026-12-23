module
public import SpectralBounds.Spectrum.Simples
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith

/-! Excluding the dimension endpoint for an infinite graph. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {δ b : ℝ}

theorem isolated_eigenvector {A : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    (ht : δ ∈ spectrum ℝ A) (hb : b < δ)
    (gap : ∀ x ∈ spectrum ℝ A, x ≠ δ → x ≤ b) :
    ∃ v : H, v ≠ 0 ∧ A v = δ • v := by
  let f (x : ℝ) := max (x-b) 0
  have hf : ContinuousOn f (spectrum ℝ A) := by unfold f; fun_prop
  have hn : cfc f A ≠ 0 := by
    intro h
    have he := eqOn_of_cfc_eq_cfc (h.trans (cfc_zero ℝ A).symm) hf
    have hh : max (δ-b) 0 = 0 := he ht
    linarith [le_max_left (δ-b) 0]
  have he : A * cfc f A = δ • cfc f A := by
    calc
      _ = cfc (fun x => id x * f x) A := by rw [cfc_mul (id : ℝ → ℝ) f A continuousOn_id hf,cfc_id ℝ A ha]
      _ = cfc (fun x => δ * f x) A := by
        apply cfc_congr
        intro x hx
        by_cases h : x = δ
        · simp [h]
        · simp [f,max_eq_right (sub_nonpos.mpr (gap x hx h))]
      _ = _ := cfc_const_mul δ f A
  obtain ⟨v,hv⟩ : ∃ v, cfc f A v ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  exact ⟨_,hv,DFunLike.congr_fun he v⟩

open Finset Filter
variable {V : Type*}

/-- Finitely many outgoing edges at each vertex, with multiplicities. -/
structure DimensionGraph (V : Type*) (δ : ℝ) where
  d : V → ℝ
  lower : ∀ x, 1 ≤ d x
  rank : V → ℕ
  target : ∀ x, Fin (rank x) → V
  dim : ∀ x, ∑ i, d (target x i) = δ * d x

/-- Every finite nonempty set has an outgoing edge, as on any infinite connected graph. -/
structure InfiniteGraph (V : Type*) (δ : ℝ) extends DimensionGraph V δ where
  escape : ∀ S : Set V, S.Finite → S.Nonempty →
    ∃ x ∈ S, ∃ i, target x i ∉ S

namespace InfiniteGraph
variable (G : InfiniteGraph V δ)

theorem no_top (hd : 0 < δ) (v : lp (fun _ : V => ℂ) 2)
    (he : ∀ x, ‖∑ i, v (G.target x i)‖ = ‖δ • v x‖) : v = 0 := by
  classical
  by_contra hn
  obtain ⟨x,hx⟩ : ∃ x, v x ≠ 0 := by
    by_contra! h
    exact hn (lp.ext (funext h))
  have hp (y) : 0 < G.d y := lt_of_lt_of_le zero_lt_one (G.lower y)
  let r (y : V) := ‖v y‖ / G.d y
  have hx' : 0 < r x := div_pos (norm_pos_iff.mpr hx) (hp x)
  have hf : {y | r x ≤ r y}.Finite := by
    have hs : Summable (fun y => ‖v y‖ ^ (2:ℕ)) := by
      convert! (lp.memℓp v).summable _ using 1
      · norm_cast
      · simp
    have ev := hs.tendsto_cofinite_zero.eventually_lt_const (pow_pos hx' 2)
    apply (show {y | ¬ ‖v y‖^2 < r x ^ 2}.Finite from ev).subset
    intro y hy
    exact not_lt.mpr (pow_le_pow_left₀ hx'.le
      (le_trans (show r x ≤ r y from hy) (div_le_self (norm_nonneg _) (G.lower y))) 2)
  obtain ⟨a,ha,hmax⟩ := hf.toFinset.exists_max_image r
    ⟨x,by simp⟩
  have hm (y) : r y ≤ r a := by
    by_cases h : r x ≤ r y
    · exact hmax y (by simpa)
    · exact (le_of_not_ge h).trans (by simpa using ha)
  obtain ⟨y,hy,i,hi⟩ := G.escape {y | r y = r a}
    (hf.subset fun z hz => (hm x).trans_eq (Eq.symm hz)) ⟨a,rfl⟩
  change r y = r a at hy
  have hlt : r (G.target y i) < r a := lt_of_le_of_ne (hm _) hi
  have h : δ * ‖v y‖ < δ * ‖v y‖ := by
    calc
      _ = ‖∑ j, v (G.target y j)‖ := by rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      _ ≤ ∑ j, ‖v (G.target y j)‖ := norm_sum_le _ _
      _ < ∑ j, r a * G.d (G.target y j) :=
        sum_lt_sum (fun j _ => (div_le_iff₀ (hp _)).mp (hm _))
          ⟨i,mem_univ _,(div_lt_iff₀ (hp _)).mp hlt⟩
      _ = _ := by rw [← mul_sum,G.dim,← hy,mul_left_comm,show r y * G.d y = ‖v y‖ from
        div_mul_cancel₀ _ (hp y).ne']
  exact lt_irrefl _ h

theorem exclude (hd : 0 < δ) (hb : b < δ)
    {A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2}
    (ha : IsSelfAdjoint A)
    (adj : ∀ v x, ‖A v x‖ = ‖∑ i, v (G.target x i)‖)
    (gap : ∀ x ∈ spectrum ℝ A, x ≠ δ → x ≤ b) :
    δ ∉ spectrum ℝ A := by
  intro ht
  obtain ⟨v,hv,he⟩ := isolated_eigenvector ha ht hb gap
  apply hv
  exact G.no_top hd v fun x => by rw [← adj,he]; rfl

theorem norm_le (hn : 0 ≤ b) (hd : 0 < δ) (hb : b < δ)
    {A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2}
    (ha : IsSelfAdjoint A)
    (adj : ∀ v x, A v x = ∑ i, v (G.target x i))
    (gap : ∀ x ∈ spectrum ℝ A, |x| ≠ δ → |x| ≤ b) :
    ‖A‖ ≤ b := by
  have top {B : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2}
      (hs : IsSelfAdjoint B) (he : ∀ v x, ‖B v x‖ = ‖∑ i, v (G.target x i)‖)
      (hg : ∀ x ∈ spectrum ℝ B, |x| ≠ δ → |x| ≤ b)
      (ht : ‖A‖ ∈ spectrum ℝ B) : ‖A‖ ≤ b := by
    have hx : δ ∉ spectrum ℝ B := G.exclude hd hb hs he fun x h hne => by
      by_cases h' : |x| = δ
      · have hneg := (abs_eq hd.le).mp h'
        rcases hneg with h1|h1
        · exact (hne h1).elim
        · linarith
      · exact (le_abs_self _).trans (hg x h h')
    have := hg _ ht
    rw [abs_norm] at this
    exact this (fun e => hx (e ▸ ht))
  by_cases hz : A = 0
  · simpa [hz] using hn
  let := nontrivial_of_ne A 0 hz
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum A ha with ht|ht
  · exact top ha (fun v x => by rw [adj]) gap ht
  · apply top ha.neg
    · intro v x
      simp [adj]
    · intro x hx
      rw [← spectrum.neg_eq] at hx
      simpa using gap (-x) hx
    · rw [← spectrum.neg_eq]
      exact ht

open Real

theorem spectral_bound {ι : Type*} {s : ℕ} {u : ℝ}
    (Γ : InfiniteGraph V (2*cosh u))
    {A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2}
    (ha : IsSelfAdjoint A)
    (adj : ∀ v x, A v x = ∑ i, v (Γ.target x i))
    (hs : 29 ≤ s) (hq : 17/10 ≤ exp u)
    (state : ∀ x ∈ spectrum ℝ A, |x| ≠ 2*cosh u → 2 < |x| →
      ∃ v, 0 ≤ v ∧ v < u ∧ |x| = 2*cosh v ∧ Nonempty (ProductState ι u v s)) :
    ‖A‖ ≤ 2*cosh ((1+28/(s:ℝ))*u/2) ∧ 2*cosh ((1+28/(s:ℝ))*u/2) < 2*cosh u := by
  have hb := (norm_bound (ι := ι) (r := 0) hs hq (by intro h; linarith)).2
  exact ⟨Γ.norm_le (by positivity) (by positivity) hb ha adj
    (fun x hx he => (norm_bound hs hq (state x hx he)).1), hb⟩
