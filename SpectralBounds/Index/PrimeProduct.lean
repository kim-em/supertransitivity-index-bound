module
public import SpectralBounds.Fourier.Sieve
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The elementary logarithmic bound for a/φ(a). -/
@[expose] public section
namespace SpectralBounds.Arithmetic
open Finset Real
variable {a : ℕ}

private theorem interval_insert {i j : ℕ} (h : i ≤ j+1) :
    Icc i (j+1) = insert (j+1) (Icc i j) := by
  ext; simp only [mem_Icc,mem_insert]; omega

theorem harmonic_upper (ha : 1 ≤ a) :
    ∑ i ∈ Icc 1 a, (i:ℝ)⁻¹ ≤ 1 + log a := by
  induction a,ha using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [interval_insert (by omega),sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    have h : 0 < (j:ℝ) := by positivity
    have b := log_le_sub_one_of_pos (show 0 < (j:ℝ)/(j+1) by positivity)
    rw [log_div h.ne' (by positivity)] at b
    have e : (j:ℝ)/(j+1) - 1 = -(j+1:ℝ)⁻¹ := by field_simp; ring
    linarith only [e,b,ih]

theorem euler_lower (ha : 1 ≤ a) :
    ∏ i ∈ Icc 2 a, (1-((i:ℝ)⁻¹)^2) = ((a:ℝ)+1)/(2*a) := by
  induction a,ha using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [interval_insert (by omega),prod_insert (by simp),ih,Nat.cast_add,Nat.cast_one]
    have h : 0 < (j:ℝ) := by positivity
    field_simp
    ring

theorem subset_product (ha : 0 < a) :
    ∏ p ∈ a.primeFactors, (1+(p:ℝ)⁻¹) ≤ 1 + log a := by
  let S := a.primeFactors.powerset
  let f := fun t : Finset ℕ => ∏ p ∈ t, p
  have map (t) (h : t ∈ S) : (f t).primeFactors = t :=
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors ((mem_powerset.mp h) hp))
  have inj : Set.InjOn f S := by
    intro t ht u hu e
    rw [← map t ht,← map u hu,e]
  have sub : S.image f ⊆ Icc 1 a := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have h : f t ∣ a := dvd_trans (prod_dvd_prod_of_subset _ _ (fun i => i) (mem_powerset.mp ht))
      (Nat.prod_primeFactors_dvd a)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h ha,Nat.le_of_dvd ha h⟩
  apply le_trans _ (harmonic_upper ha)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f := fun i : ℕ => (i:ℝ)⁻¹)
    (fun _ _ _ => by positivity))
  rw [sum_image inj,prod_one_add]
  simp only [S,f,Nat.cast_prod,prod_inv_distrib,le_refl]

theorem totient_log (ha : 0 < a) : (a:ℝ) ≤ 2*(1+log a)*a.totient := by
  let S := a.primeFactors
  have lo (i : ℕ) (hi : i ∈ Icc 2 a) : 0 ≤ 1 - ((i:ℝ)⁻¹)^2 := by
    have h : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i from le_trans (by decide) (mem_Icc.mp hi).1)
    exact sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h))
  have sub : S ⊆ Icc 2 a := fun _ h => mem_Icc.mpr
    ⟨(Nat.prime_of_mem_primeFactors h).two_le,Nat.le_of_dvd ha (Nat.dvd_of_mem_primeFactors h)⟩
  have a0 : 0 < (a:ℝ) := by positivity
  have b : 1/2 ≤ ∏ i ∈ S, (1-((i:ℝ)⁻¹)^2) := by
    apply le_trans _ (prod_le_prod_of_subset_of_le_one₀ sub lo
      (fun i _ _ => sub_le_self _ (sq_nonneg _)))
    rw [euler_lower ha,le_div_iff₀ (by positivity)]
    linarith
  have eq (i : ℕ) : 1-((i:ℝ)⁻¹)^2 = (1-(i:ℝ)⁻¹)*(1+(i:ℝ)⁻¹) := by ring
  unfold S at b
  simp_rw [eq,prod_mul_distrib,prime_density ha] at b
  have t := b.trans (mul_le_mul_of_nonneg_left (subset_product ha) (by positivity))
  field_simp at t
  linarith only [t]

end SpectralBounds.Arithmetic
