module
public import SpectralBounds.Measure.MomentMeasure
public import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Tactic.Linarith

/-! A positive sequence of word moments gives the state for the comparison. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Real
open scoped InnerProductSpace

def PositiveMoments (m : ℕ → ℝ) : Prop :=
  ∀ f : ℕ →₀ ℝ, 0 ≤ f.sum fun i a => f.sum fun j b => a*b*m (i+j)

variable {m : ℕ → ℝ}

@[instance_reducible] private def PositiveMoments.core (h : PositiveMoments m) :
    PreInnerProductSpace.Core ℝ (ℕ →₀ ℝ) where
  inner f g := f.sum fun i a => g.sum fun j b => a*b*m (i+j)
  conj_inner_symm f g := by
    rw [Finsupp.sum_comm]
    simp only [conj_trivial]
    apply Finsupp.sum_congr
    intro i _
    apply Finsupp.sum_congr
    intro j _
    rw [mul_comm (f _) (g _),add_comm]
  add_left _ _ _ := by
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  smul_left _ _ _ := by
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]
  re_inner_nonneg := h

theorem PositiveMoments.gram (h : PositiveMoments m) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (z : ℕ → H),
      ∀ i j, ⟪z i,z j⟫_ℝ = m (i+j) := by
  let := h.core
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := ℕ →₀ ℝ)
  let : InnerProductSpace ℝ (ℕ →₀ ℝ) := .ofCore _
  refine ⟨SeparationQuotient (ℕ →₀ ℝ),inferInstance,inferInstance,fun j =>
    SeparationQuotient.mk (Finsupp.single j (1:ℝ)),fun i j => ?_⟩
  rw [SeparationQuotient.inner_mk_mk]
  change (Finsupp.single i (1:ℝ)).sum (fun k a =>
    (Finsupp.single j (1:ℝ)).sum fun l b => a*b*m (k+l)) = _
  simp

theorem PositiveMoments.hankel {δ : ℝ} (h : PositiveMoments m) (hd : 1 ≤ δ)
    (hb : ∀ j, m (j+j) ≤ δ^(j+j)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (z : ℕ → H),
      Hankel δ z ∧ ∀ j, ⟪z 0,z j⟫_ℝ = m j := by
  obtain ⟨H,_,_,z,hz⟩ := h.gram
  refine ⟨H,inferInstance,inferInstance,z,⟨by linarith,?_,?_⟩,fun j => by rw [hz,zero_add]⟩
  · intro i j k l e
    rw [hz,hz,e]
  · intro j
    have hp : 0 < δ := by linarith
    apply le_of_sq_le_sq _ (by positivity)
    rw [← real_inner_self_eq_norm_sq,hz,← pow_mul]
    exact (hb j).trans (pow_le_pow_right₀ hd (by omega))

variable {ι : Type*} {u v : ℝ} {s : ℕ}

theorem word_bound {a : ℕ → ℝ} (ha : ∀ i, a i ≤ D u i) (j : ℕ) :
    word a j ≤ (2*cosh u)^j := by
  have hp : 0 < 2*cosh u := by positivity
  have he (n i : ℕ) : (extend^[n] a) i ≤ (2*cosh u)^n * D u i := by
    induction n generalizing i with
    | zero => simpa using ha i
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ,mul_assoc]
      cases i with
      | zero => simpa [extend,D,p,chain] using ih 1
      | succ i =>
        rw [extend]
        refine (add_le_add (ih (i+2)) (ih i)).trans_eq ?_
        rw [← mul_add,D,D,D,recurrence,sub_add_cancel]
  simpa [word,D,p,chain] using he j 0

theorem Word.second_le {j : ℕ} (w : Word ι u v j)
    (hx : ∀ i ∈ w.S, |w.x i| ≤ 1) : w.second ≤ D u j := by
  rw [← w.mass]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_of_le_one_right (w.nonneg i hi)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hx i hi) 2

namespace Branch
variable (b : Bool → Branch ι u v s)

def mean (j : ℕ) := (((b true).words j).second + ((b false).words j).second)/2

theorem state (hs : 1 ≤ s) (hb : ∀ t i, |(b t).coeff i| ≤ 1)
    (h : PositiveMoments (word (mean b))) : Nonempty (ProductState ι u v s) := by
  have he (t j) : ((b t).words j).second ≤ D u j := by
    apply Word.second_le
    intro i hi
    rw [(b t).value j i hi]
    exact hb t i
  have ha (i) : mean b i ≤ D u i := by
    unfold mean
    linarith [he true i,he false i]
  obtain ⟨H,_,_,z,hz,hw⟩ := h.hankel (by linarith [one_le_cosh u] : 1 ≤ 2*cosh u)
    (fun j => word_bound ha (j+j))
  obtain ⟨F,hF,hm⟩ := hz.functional hw
  exact ⟨product b hs F hF hm⟩

theorem comparison (hs : 29 ≤ s) (hq : 17/10 ≤ exp u) (hlt : v < u)
    (hb : ∀ t i, |(b t).coeff i| ≤ 1) (h : PositiveMoments (word (mean b))) :
    2*v ≤ (1+28/(s:ℝ))*u :=
  (state b (by omega) hb h).some.comparison hs hq hlt
