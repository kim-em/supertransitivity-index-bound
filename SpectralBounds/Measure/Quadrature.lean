module
public import SpectralBounds.Measure.Hankel
public import SpectralBounds.Tower.Branch
import Mathlib.Tactic.Ring

/-! Finite positive quadrature on the interval for the product moments. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Finset
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {δ : ℝ} {N : ℕ}

structure Atomic (δ : ℝ) where
  L : Functional
  pos : ∀ f, Continuous f → (∀ x, |x| ≤ δ → 0 ≤ f x) → 0 ≤ L f

def atomicState {ι : Type*} [Fintype ι] (x a : ι → ℝ) (hx : ∀ i, |x i| ≤ δ) :
    Atomic δ where
  L := {
    toFun := fun f => ∑ i, (a i)^2 * f (x i)
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro c f
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  pos f _ hf := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hf _ (hx i))

theorem finite_quadrature [FiniteDimensional ℝ H] {T : H →ₗ[ℝ] H}
    (ht : T.IsSymmetric) (hb : ∀ z, ‖T z‖ ≤ δ*‖z‖) (p : H) :
    ∃ M : Atomic δ, ∀ j : ℕ, M.L (fun x => x^j) = ⟪p,(T^j) p⟫_ℝ := by
  let b := ht.eigenvectorBasis rfl
  let x := ht.eigenvalues rfl
  have he (i) : T (b i) = x i • b i := ht.apply_eigenvectorBasis rfl i
  have hx (i) : |x i| ≤ δ := by
    have h := hb (b i)
    rwa [he,norm_smul,b.orthonormal.norm_eq_one,Real.norm_eq_abs,mul_one,mul_one] at h
  have hpow (j : ℕ) (i) : ⟪b i,(T^j) p⟫_ℝ = x i ^ j * ⟪b i,p⟫_ℝ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,← ht _ _,he,real_inner_smul_left,ih,pow_succ']
      ring
  refine ⟨atomicState x (fun i => ⟪b i,p⟫_ℝ) hx, fun j => ?_⟩
  rw [← b.sum_inner_mul_inner p ((T^j) p)]
  change ∑ i, ⟪b i,p⟫_ℝ^2 * x i ^ j = _
  exact sum_congr rfl fun i _ => by rw [hpow,real_inner_comm p]; ring

theorem Hankel.quadrature {v : ℕ → H} (K : Hankel δ v) (N : ℕ) :
    ∃ M : Atomic δ, ∀ j ≤ N, M.L (fun x => x^j) = ⟪v 0,v j⟫_ℝ := by
  obtain ⟨T,p,hs,hb,hp⟩ := K.compress N
  obtain ⟨M,hm⟩ := finite_quadrature hs hb p
  refine ⟨M,fun j hj => ?_⟩
  rw [hm]
  have h0 : (p:H) = v 0 := by simpa using hp 0 (Nat.zero_le _)
  change ⟪(p:H),((T^j) p:H)⟫_ℝ = _
  rw [hp j hj,h0]

/-- Apply the chain recurrence to the moments of x^k. -/
def transform (m : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,k => m k
  | 1,k => m (k+1)
  | j+2,k => transform m (j+1) (k+1) - transform m j k

theorem transform_moments {m : ℕ → ℝ} (M : Atomic δ)
    (hm : ∀ j ≤ N, M.L (fun x => x^j) = m j) (j k : ℕ) (h : j+k ≤ N) :
    M.L (fun x => x^k * p j x) = transform m j k := by
  induction j using Nat.twoStepInduction generalizing k with
  | zero => simpa [p,chain,transform] using hm k (by omega)
  | one => simpa [p,chain,transform,pow_succ] using hm (k+1) (by omega)
  | more j ih ih' =>
    rw [show (fun x => x^k * p (j+2) x) =
        (fun x => x^(k+1) * p (j+1) x) - (fun x => x^k * p j x) by
        ext x; rw [Pi.sub_apply,recurrence,pow_succ]; ring,
      map_sub,ih' _ (by omega),ih _ (by omega)]
    rfl

/-- One right tensoring step on the Temperley–Lieb path. -/
def extend (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 1
  | i+1 => a (i+2) + a i

/-- The word of length k, evaluated by the values on its simple summands. -/
def word (a : ℕ → ℝ) (k : ℕ) := (extend^[k] a) 0

theorem invert_word (a : ℕ → ℝ) (j k : ℕ) :
    transform (word a) j k = (extend^[k] a) j := by
  induction j using Nat.twoStepInduction generalizing k with
  | zero => rfl
  | one => rw [transform,word,Function.iterate_succ_apply']; rfl
  | more j ih ih' =>
    rw [transform,ih',ih,Function.iterate_succ_apply',extend,add_sub_cancel_right]
