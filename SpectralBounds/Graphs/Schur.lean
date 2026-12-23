module
public import SpectralBounds.Spectrum.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The weighted Schur estimate on the two parity components. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Finset Filter
open scoped Topology

variable {ι : Type*}

/-- Dimension summation on a finite restriction of one multiplication
matrix. The source and target indicators retain the two parity norms. -/
structure Schur (N : ι → ι → ℝ) (d : ι → ℝ) (D : ℝ) (p q : ι → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  nonneg : ∀ i j, 0 ≤ N i j
  row : ∀ i S, ∑ j ∈ S, N i j * d j ≤ D * d i * p i
  col : ∀ j S, ∑ i ∈ S, N i j * d i ≤ D * d j * q j

def mass (v : ι →₀ ℝ) (p : ι → ℝ) := ∑ i ∈ v.support, v i ^ 2 * p i

theorem Schur.bound {N : ι → ι → ℝ} {d p q : ι → ℝ} {D : ℝ}
    (h : Schur N d D p q) (v : ι →₀ ℝ) :
    |pair v v N| ≤ (mass v p + mass v q)/2 * D := by
  let B (i j : ι) := v i ^ 2 / d i * (N i j * d j)
  let C (i j : ι) := v j ^ 2 / d j * (N i j * d i)
  have one (i j : ι) : |v i * v j * N i j| ≤ (B i j + C i j)/2 := by
    have hi := h.pos i
    have hj := h.pos j
    rw [abs_mul,abs_mul,abs_of_nonneg (h.nonneg i j)]
    have e := mul_nonneg (sq_nonneg (|v i| * d j - |v j| * d i)) (h.nonneg i j)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at e
    unfold B C
    field_simp
    linarith
  have row (i) : ∑ j ∈ v.support, B i j ≤ v i ^ 2 * p i * D := by
    have hi := h.pos i
    unfold B
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (h.row i v.support)
      (show 0 ≤ v i ^ 2 / d i by positivity)).trans_eq
    field_simp
  have col (j) : ∑ i ∈ v.support, C i j ≤ v j ^ 2 * q j * D := by
    have hj := h.pos j
    unfold C
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (h.col j v.support)
      (show 0 ≤ v j ^ 2 / d j by positivity)).trans_eq
    field_simp
  calc
    _ ≤ ∑ i ∈ v.support, ∑ j ∈ v.support, (B i j + C i j)/2 := by
      unfold pair
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => one i j)
    _ = ((∑ i ∈ v.support, ∑ j ∈ v.support, B i j) +
         (∑ j ∈ v.support, ∑ i ∈ v.support, C i j))/2 := by
      simp only [← sum_div,sum_add_distrib]
      rw [sum_comm (f := C)]
    _ ≤ ((∑ i ∈ v.support, v i ^ 2 * p i * D) +
         (∑ j ∈ v.support, v j ^ 2 * q j * D))/2 :=
      div_le_div_of_nonneg_right (add_le_add (sum_le_sum fun i _ => row i)
        (sum_le_sum fun j _ => col j)) (by norm_num)
    _ = _ := by simp only [← sum_mul,mass]; ring

theorem Triple.schur_limits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : Triple ι H) (hd : ∀ i, 0 < T.d i)
    (ξ : ℕ → ι →₀ ℝ) (p : Bool → ι → ℝ)
    (hm : ∀ t, Tendsto (fun n => mass (ξ n) (p t)) atTop (𝓝 1))
    (h : ∀ i, ∃ s t, Schur (T.N i) T.d (T.d i) (p s) (p t)) :
    ∃ l : ι → ℝ,
      (∀ i, Tendsto (fun n => pair (ξ n) (ξ n) (T.N i)) tails (𝓝 (l i))) ∧
      (∀ i, |l i / T.d i| ≤ 1) ∧ PositiveMoments (T.moment l) := by
  let u (n) := max (mass (ξ n) (p true)) (mass (ξ n) (p false))
  have hu : Tendsto u atTop (𝓝 1) := by simpa using (hm true).max (hm false)
  apply T.coefficient_state hd ξ u hu
  intro n i
  obtain ⟨s,t,hs⟩ := h i
  have hle (a : Bool) : mass (ξ n) (p a) ≤ u n := by
    cases a
    · exact le_max_right _ _
    · exact le_max_left _ _
  exact (hs.bound _).trans (mul_le_mul_of_nonneg_right (by linarith [hle s,hle t]) (hd i).le)

open scoped InnerProductSpace

theorem parity_mass (v : Space ι ℝ) (hf : (Function.support v).Finite)
    (P : Space ι ℝ →L[ℝ] Space ι ℝ) (p : ι → ℝ)
    (hp : ∀ w i, (P w i)^2 = (w i)^2 * p i) :
    mass (Finsupp.ofSupportFinite v hf) p = ‖P v‖^2 := by
  have hn : ‖P v‖^2 = ∑' i, (P v i)^2 := by
    simpa [Real.norm_eq_abs] using lp.norm_rpow_eq_tsum
      (show 0 < (2 : ENNReal).toReal by simp) (P v)
  rw [hn,tsum_eq_sum (s := (Finsupp.ofSupportFinite v hf).support)]
  · exact sum_congr rfl fun i _ => (hp v i).symm
  · intro i hi
    have h : v i = 0 := by simpa [Finsupp.mem_support_iff] using hi
    rw [hp,h]
    simp

/-- From a spectral value to one common sequence for the two parities.
The normalization is asymptotic. -/
theorem Triple.graph_limits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : Triple ι H) (hd : ∀ i, 0 < T.d i)
    {δ t : ℝ} (G : DimensionGraph ι δ)
    {A : Space ι ℂ →L[ℂ] Space ι ℂ} {R : Space ι ℝ →L[ℝ] Space ι ℝ}
    (ha : IsSelfAdjoint A) (ht : t ∈ spectrum ℝ A) (ht' : t ≠ 0)
    (adj : ∀ v x, A v x = ∑ i, v (G.target x i))
    (realAdj : ∀ v x, R v x = ∑ i, v (G.target x i))
    (hr : ∀ a b, ⟪R a,b⟫_ℝ = ⟪a,R b⟫_ℝ)
    (P : Bool → Space ι ℝ →L[ℝ] Space ι ℝ) (p : Bool → ι → ℝ)
    (hp : ∀ b w i, (P b w i)^2 = (w i)^2 * p b i)
    (split : ∀ z, P true z + P false z = z) (orth : ∀ z, ⟪P true z,P false z⟫_ℝ = 0)
    (flip : ∀ b z, R (P b z) = P (!b) (R z))
    (h : ∀ i, ∃ s t, Schur (T.N i) T.d (T.d i) (p s) (p t)) :
    ∃ (w : ℕ → Space ι ℝ) (ξ : ℕ → ι →₀ ℝ) (l : ι → ℝ),
      (∀ n i, ξ n i = w n i) ∧
      Tendsto (fun n => R (w n) - t • w n) atTop (𝓝 0) ∧
      (∀ b, Tendsto (fun n => ‖P b (w n)‖^2) atTop (𝓝 1)) ∧
      (∀ i, Tendsto (fun n => pair (ξ n) (ξ n) (T.N i)) tails (𝓝 (l i))) ∧
      (∀ i, |l i / T.d i| ≤ 1) ∧ PositiveMoments (T.moment l) := by
  obtain ⟨v,hf,hv,he⟩ := real_sequence G ha ht adj realAdj
  obtain ⟨h₁,h₂,h₃⟩ := parity_limit ht' hr _ _ split orth (flip true) (flip false) v hv he
  let w (n) := Real.sqrt 2 • v n
  have hw (n) : (Function.support (w n)).Finite := by
    refine (hf n).subset fun i hi e => hi ?_
    change Real.sqrt 2 • v n i = (0:ℝ)
    rw [e,smul_zero]
  let ξ (n) := Finsupp.ofSupportFinite (w n) (hw n)
  have hm (b) : Tendsto (fun n => ‖P b (w n)‖^2) atTop (𝓝 1) := by
    cases b
    · exact h₂
    · exact h₁
  have hmass (b) : Tendsto (fun n => mass (ξ n) (p b)) atTop (𝓝 1) :=
    (hm b).congr fun n => (parity_mass _ (hw n) _ _ (hp b)).symm
  obtain ⟨l,hl,hl',hpos⟩ := T.schur_limits hd ξ p hmass h
  exact ⟨w,ξ,l,fun _ _ => rfl,h₃,hm,hl,hl',hpos⟩
