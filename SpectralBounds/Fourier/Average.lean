module
public import SpectralBounds.Fourier.Actions
import Mathlib.Tactic.FieldSimp

/-! Averaging the twist measure. The chosen extensions of the cyclotomic
automorphisms to the complex numbers need only compose on the roots. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset ZMod Polynomial
open scoped Classical

variable {k m : ℕ} [NeZero m] {d : ℝ} {μ : Indicator k d}
variable {H : Subgroup (ZMod m)ˣ}

structure TwistAction (μ : Indicator k d) (H : Subgroup (ZMod m)ˣ) where
  sub : μ.S ⊆ rootsAt m
  σ : H → ℂ ≃+* ℂ
  act : ∀ g z, z ∈ rootsAt m → σ g z = z ^ (g.val : ZMod m).val
  fixed : ∀ g z, z ∈ μ.S → σ g (μ.w z : ℂ) = (μ.w z : ℂ)

namespace TwistAction
variable (T : TwistAction μ H)

theorem mem (g : H) (z : ℂ) : T.σ g z ∈ rootsAt m ↔ z ∈ rootsAt m := by
  simp only [rootsAt, mem_nthRootsFinset (NeZero.pos _), ← map_pow]
  exact (T.σ g).map_eq_one_iff

theorem comp (g h : H) (z : ℂ) (hz : z ∈ rootsAt m) :
    T.σ g (T.σ h z) = T.σ (g*h) z := by
  have hp : z ^ m = 1 := (mem_nthRootsFinset (NeZero.pos m) 1).mp hz
  rw [T.act h z hz, map_pow, T.act g z hz, T.act (g*h) z hz, ← pow_mul,
    Subgroup.coe_mul, Units.val_mul, val_mul, ← pow_eq_pow_mod _ hp]

def weight (μ : Indicator k d) (z : ℂ) := if z ∈ μ.S then μ.w z else 0

omit [NeZero m] in
theorem fixed_weight (g : H) (z : ℂ) :
    T.σ g (weight μ z : ℂ) = (weight μ z : ℂ) := by
  by_cases h : z ∈ μ.S
  · simp [weight, h, T.fixed g z h]
  · simp [weight, h]

theorem transport {R : Type*} [AddCommMonoid R] (g : H) (F : ℂ → R)
    (hF : ∀ z, z ∉ μ.S → F z = 0) :
    ∑ z ∈ rootsAt m, F (T.σ g z) = ∑ z ∈ μ.S, F z := by
  rw [sum_subset T.sub (fun z _ => hF z)]
  refine sum_bij (fun z _ => T.σ g z) (fun z hz => (T.mem g z).mpr hz)
    (fun _ _ _ _ h => (T.σ g).injective h) ?_ (fun _ _ => rfl)
  intro z hz
  refine ⟨(T.σ g).symm z, (T.mem g _).mp ?_, (T.σ g).apply_symm_apply z⟩
  simpa using hz

def avg (z : ℂ) := (Fintype.card H : ℝ)⁻¹ * ∑ g : H, weight μ (T.σ g z)

theorem invariant (h : H) (z : ℂ) (hz : z ∈ rootsAt m) :
    T.avg (T.σ h z) = T.avg z := by
  unfold avg
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => by rw [T.comp g h z hz]; rfl

theorem mass : ∑ z ∈ rootsAt m, T.avg z = d := by
  unfold avg
  rw [← mul_sum, sum_comm]
  have he (g : H) : ∑ z ∈ rootsAt m, weight μ (T.σ g z) = d := by
    rw [T.transport g (weight μ) (fun z hz => by simp [weight, hz])]
    refine Eq.trans ?_ μ.mass
    exact sum_congr rfl fun z hz => by simp [weight, hz]
  simp_rw [he]
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem moment (j : ℕ) (c : ℂ) (hc : ∀ g, T.σ g c = c)
    (hm : ∑ z ∈ μ.S, (μ.w z : ℂ) * z^j = c) :
    ∑ z ∈ rootsAt m, (T.avg z : ℂ) * z^j = c := by
  have he (g : H) : ∑ z ∈ rootsAt m, (weight μ (T.σ g z) : ℂ) * z^j = c := by
    apply (T.σ g).injective
    rw [map_sum, hc]
    simp_rw [map_mul, T.fixed_weight, map_pow]
    rw [T.transport g (fun z => (weight μ z : ℂ) * z^j) (fun z hz => by simp [weight, hz]),
      ← hm]
    exact sum_congr rfl fun z hz => by simp [weight, hz]
  simp only [avg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, mul_assoc, sum_mul]
  rw [← mul_sum, sum_comm]
  simp_rw [he]
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

def averaged : Indicator k d where
  S := rootsAt m
  w := T.avg
  pos z _ := by
    apply mul_nonneg (by positivity)
    apply sum_nonneg
    intro g _
    unfold weight
    split
    · exact μ.pos _ ‹_›
    · exact le_rfl
  unit z hz := by
    have hp : z ^ m = 1 := (mem_nthRootsFinset (NeZero.pos m) 1).mp hz
    exact Complex.norm_eq_one_of_pow_eq_one hp (NeZero.ne m)
  mass := T.mass
  first := by
    simpa using T.moment 1 0 (fun g => map_zero _) (by simpa using μ.first)
  higher j hj hk := T.moment j 1 (fun g => map_one _) (μ.higher j hj hk)

def perms : Permutations T.averaged H where
  σ g := (T.σ g).toEquiv
  one g := map_one (T.σ g)
  mem := T.mem
  invariant := T.invariant

include T in
theorem degree (hd : 3 ≤ d) (hk : 0 < k) :
    (k:ℝ) ≤ 576*H.index*d^2*Real.log (32*H.index*d)^2 := by
  apply subgroup_degree H T.perms hd hk _ T.act
  exact filter_subset _ _

end TwistAction
end SpectralBounds.Arithmetic
