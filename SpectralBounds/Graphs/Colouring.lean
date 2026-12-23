module
public import SpectralBounds.Spectrum.Approximate

/-! A two-colouring gives spectral symmetry and orthogonal parity projections. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open scoped InnerProductSpace Pointwise
variable {V : Type*} {δ : ℝ} {G : DimensionGraph V δ}

structure Colouring (G : DimensionGraph V δ) where
  side : V → Bool
  edge : ∀ v i, side (G.target v i) = !(side v)

namespace Colouring
variable (C : Colouring G)

def diagonal {K : Type} [RCLike K] (f : V → K) (h : ∀ i, ‖f i‖ ≤ 1) :
    Space V K →L[K] Space V K :=
  let L : Space V K →ₗ[K] Space V K := {
    toFun := fun w => ⟨fun i => f i * w i,(lp.memℓp w).mono' fun i => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (h _)⟩
    map_add' := fun a b => lp.ext (funext fun i => mul_add (f i) (a i) (b i))
    map_smul' := fun c a => lp.ext (funext fun i => mul_left_comm (f i) c (a i))
  }
  L.mkContinuous 1 fun w => by
    rw [one_mul]
    apply lp.norm_mono (by simp)
    intro i
    change ‖f i * w i‖ ≤ ‖w i‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h _)

def signOp : Space V ℂ →L[ℂ] Space V ℂ :=
  diagonal (fun v => if C.side v then 1 else -1) (by intro v; split <;> simp)

theorem sign_apply (w : Space V ℂ) (v : V) :
    C.signOp w v = (if C.side v then 1 else -1) * w v := rfl

theorem involutive : C.signOp * C.signOp = 1 := by
  apply ContinuousLinearMap.ext
  intro w
  apply lp.ext
  funext i
  change C.signOp (C.signOp w) i = w i
  rw [sign_apply,sign_apply]
  split <;> simp

def unit : (Space V ℂ →L[ℂ] Space V ℂ)ˣ :=
  ⟨C.signOp,C.signOp,C.involutive,C.involutive⟩

variable {A : Space V ℂ →L[ℂ] Space V ℂ}

theorem conjugate (adj : ∀ w v, A w v = ∑ i, w (G.target v i)) :
    C.signOp * A * C.signOp = -A := by
  apply ContinuousLinearMap.ext
  intro w
  apply lp.ext
  funext v
  change C.signOp (A (C.signOp w)) v = -(A w v)
  simp only [sign_apply,adj,C.edge]
  cases C.side v <;> simp [Finset.sum_neg_distrib]

include C in
theorem symmetric (adj : ∀ w v, A w v = ∑ i, w (G.target v i)) :
    spectrum ℝ (-A) = spectrum ℝ A := by
  rw [← C.conjugate adj]
  exact spectrum.units_conjugate (u := C.unit)

include C in
theorem absolute (adj : ∀ w v, A w v = ∑ i, w (G.target v i))
    (t : ℝ) (ht : t ∈ spectrum ℝ A) : |t| ∈ spectrum ℝ A := by
  rcases le_total 0 t with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h,← C.symmetric adj,← spectrum.neg_eq,Set.mem_neg,neg_neg]
  exact ht

def mask (b : Bool) (v : V) : ℝ := if C.side v = b then 1 else 0

def P (b : Bool) : Space V ℝ →L[ℝ] Space V ℝ :=
  diagonal (C.mask b) (by intro v; unfold mask; split <;> simp)

theorem apply (b : Bool) (w : Space V ℝ) (i : V) :
    C.P b w i = C.mask b i * w i := rfl

theorem sq (b : Bool) (w : Space V ℝ) (i : V) :
    (C.P b w i)^2 = (w i)^2 * C.mask b i := by
  rw [apply,mask]
  split <;> simp

theorem split (w : Space V ℝ) : C.P true w + C.P false w = w := by
  apply lp.ext
  funext i
  change C.P true w i + C.P false w i = w i
  cases h : C.side i <;> simp [apply,mask,h]

theorem orth (w : Space V ℝ) : ⟪C.P true w,C.P false w⟫_ℝ = 0 := by
  change ∑' i, ⟪C.P true w i,C.P false w i⟫_ℝ = 0
  have h (i : V) : ⟪C.P true w i,C.P false w i⟫_ℝ = 0 := by
    cases e : C.side i <;> simp [apply,mask,e]
  simp only [h,tsum_zero]

theorem flip {R : Space V ℝ →L[ℝ] Space V ℝ}
    (adj : ∀ w v, R w v = ∑ i, w (G.target v i)) (b : Bool) (w : Space V ℝ) :
    R (C.P b w) = C.P (!b) (R w) := by
  apply lp.ext
  funext v
  change R (C.P b w) v = C.P (!b) (R w) v
  simp only [apply,adj,mask,C.edge]
  cases C.side v <;> cases b <;> simp
