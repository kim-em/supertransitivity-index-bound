module
public import SpectralBounds.Fourier.Concentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Averaging over the finite group fixing the dimension field.
The permutation statements only use preservation of support, masses and 1. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Real

variable {k : ℕ} {d E : ℝ} {μ : Indicator k d} {G : Type*}

structure Permutations (μ : Indicator k d) (G : Type*) where
  σ : G → Equiv.Perm ℂ
  one : ∀ g, σ g 1 = 1
  mem : ∀ g z, σ g z ∈ μ.S ↔ z ∈ μ.S
  invariant : ∀ g z, z ∈ μ.S → μ.w (σ g z) = μ.w z

namespace Permutations
variable (P : Permutations μ G)

theorem transport (g : G) (f : ℂ → ℝ) :
    (∑ z ∈ μ.S, μ.w z * f (P.σ g z)) = ∑ z ∈ μ.S, μ.w z * f z := by
  refine sum_bij (fun z _ => P.σ g z) (fun z hz => (P.mem g z).mpr hz)
    (fun _ _ _ _ h => (P.σ g).injective h) ?_ ?_
  · intro z hz
    refine ⟨(P.σ g).symm z,(P.mem g _).mp ?_,(P.σ g).apply_symm_apply z⟩
    simpa using hz
  · intro z hz
    rw [P.invariant g z hz]

variable [Fintype G] [Nonempty G]

def A (z : ℂ) := (Fintype.card G : ℂ)⁻¹ * ∑ g, P.σ g z

theorem A_one : P.A 1 = 1 := by
  have h : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [A,P.one,h]

theorem A_norm (z : ℂ) (hz : z ∈ μ.S) : ‖P.A z‖ ≤ 1 := by
  have hp : 0 < (Fintype.card G : ℝ) := by exact_mod_cast (Fintype.card_pos (α := G))
  rw [A,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hp,mul_one]
  apply (norm_sum_le _ _).trans
  simp [μ.unit _ ((P.mem _ z).mpr hz)]

omit [Nonempty G] in
theorem A_mean : ∑ z ∈ μ.S, μ.w z * (P.A z).re = 0 := by
  have b (g : G) : ∑ z ∈ μ.S, μ.w z * (P.σ g z).re = 0 := by
    rw [P.transport g Complex.re]
    simpa [Complex.re_sum] using congrArg Complex.re μ.first
  have a (z : ℂ) : (P.A z).re =
      (Fintype.card G : ℝ)⁻¹ * ∑ g, (P.σ g z).re := by
    rw [A,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum]
  simp_rw [a,mul_left_comm (μ.w _) (Fintype.card G : ℝ)⁻¹,← Finset.mul_sum]
  simp_rw [Finset.mul_sum (s := (univ : Finset G))]
  rw [sum_comm]
  simp [b]

/-- Arc counts in the group. Stabilizers are counted with multiplicity. -/
def F1 (t : ℂ → ℝ) (E : ℝ) : Prop :=
  ∀ z ∈ μ.off, ∀ y : ℝ, 0 < y → y ≤ 1 →
    ((univ.filter (fun g => t (P.σ g z) ≤ y)).card : ℝ) ≤
      Fintype.card G * (14*E*y*(1-log y))

theorem weighted_arc (he : 1 ≤ E) {t : ℂ → ℝ} (h : P.F1 t E) : μ.ArcBound t E := by
  intro y hy h1
  let f := fun z : ℂ => if z ≠ 1 ∧ t z ≤ y then (1:ℝ) else 0
  let C := 14*E*y*(1-log y)
  have hC : 0 ≤ C := by
    have : 0 ≤ 1-log y := by linarith [log_nonpos hy.le h1]
    have : 0 < E := by linarith
    unfold C
    positivity
  have count (z) (hz : z ∈ μ.S) : ∑ g, f (P.σ g z) ≤ Fintype.card G * C := by
    by_cases e : z = 1
    · subst z
      simpa [f,P.one] using (show 0 ≤ (Fintype.card G:ℝ)*C by positivity)
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply le_trans _ (h z (mem_filter.mpr ⟨hz,e⟩) y hy h1)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro g hg
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2.2⟩
  have eq : (∑ z ∈ μ.off with t z ≤ y, μ.w z) = ∑ z ∈ μ.S, μ.w z * f z := by
    unfold Indicator.off
    rw [filter_filter,sum_filter]
    simp [f,mul_ite]
  rw [eq]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast (Fintype.card_pos (α := G)) : 0 < (Fintype.card G : ℝ))
  calc
    _ = ∑ g : G, ∑ z ∈ μ.S, μ.w z * f (P.σ g z) := by
      simp_rw [P.transport]
      simp
    _ ≤ ∑ z ∈ μ.S, μ.w z * (Fintype.card G * C) := by
      rw [sum_comm]
      exact sum_le_sum fun z hz => by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (count z hz) (μ.pos z hz)
    _ = _ := by rw [← Finset.sum_mul,μ.mass]; unfold C; ring

theorem degree (hd : 3 ≤ d) (he : 1 ≤ E) (hk : 0 < k)
    (t : ℂ → ℝ) (arc : P.F1 t E) (chord : ∀ z ∈ μ.off, 4*t z ≤ ‖z-1‖)
    (low : Finset ℂ) (high : ∀ z ∈ μ.off, z ∉ low → ‖P.A z‖ ≤ 1/(8*d))
    (f3 : ∑ z ∈ low, ‖P.A z‖^2 ≤ 3/2*E*(2+log ((16*E*d)^4))^2) :
    (k:ℝ) ≤ 576*E*d^2*log (32*E*d)^2 :=
  μ.degree hd he hk t (P.weighted_arc he arc) chord P.A P.A_one P.A_mean P.A_norm low high f3

end Permutations
end SpectralBounds.Arithmetic
