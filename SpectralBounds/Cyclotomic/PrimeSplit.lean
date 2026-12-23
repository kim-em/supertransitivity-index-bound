module
public import SpectralBounds.Cyclotomic.MeanSquare
public import SpectralBounds.Cyclotomic.Columns
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset
open scoped ComplexConjugate Classical

variable {p : ℕ} [NeZero p]

private theorem orth_powers {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (i j : Fin p) (h : i ≠ j) :
    ∑ t : Fin p, (ζ^i.val * conj (ζ^j.val))^t.val = 0 := by
  let w := ζ^i.val * conj (ζ^j.val)
  have h1 : w^p = 1 := by
    unfold w
    rw [mul_pow, ← map_pow, pow_right_comm ζ i.val, pow_right_comm ζ j.val,
      hζ.pow_eq_one, one_pow, one_pow, map_one, mul_one]
  have h2 : w ≠ 1 := by
    intro he
    have hu : ζ^j.val * conj (ζ^j.val) = 1 := by
      rw [Complex.mul_conj']
      simp [norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (NeZero.ne p)]
    have hn : conj (ζ^j.val) ≠ 0 := right_ne_zero_of_mul (by rw [hu]; exact one_ne_zero)
    exact h (Fin.ext (hζ.pow_inj i.isLt j.isLt (mul_right_cancel₀ hn (he.trans hu.symm))))
  rw [Fin.sum_univ_eq_sum_range (fun t => w^t)]
  exact (mul_eq_zero.mp ((geom_sum_mul w p).trans (sub_eq_zero.mpr h1))).resolve_right
    (sub_ne_zero.mpr h2)

theorem parseval_powers {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (c : Fin p → ℂ) :
    ∑ t : Fin p, ‖∑ i : Fin p, c i * (ζ^i.val)^t.val‖^2 =
      (p : ℝ) * ∑ i, ‖c i‖^2 := by
  let u := fun (t i : Fin p) => c i * (ζ^i.val)^t.val
  have orth (i : Fin p) (_ : i ∈ univ) (j : Fin p) (_ : j ∈ univ) (h : i ≠ j) :
      ∑ t, u t i * conj (u t j) = 0 := by
    have e (t : Fin p) : u t i * conj (u t j) =
        c i * conj (c j) * (ζ^i.val * conj (ζ^j.val))^t.val := by
      simp only [u, map_mul, map_pow, mul_pow]
      ring
    simp_rw [e]
    rw [← mul_sum, orth_powers hζ i j h, mul_zero]
  rw [orthogonal_sum univ univ u orth, mul_sum]
  exact sum_congr rfl fun i _ => by
    simp [u, norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (NeZero.ne p)]

omit [NeZero p] in
theorem pair_variance (c : Fin p → ℂ) :
    ∑ i, ∑ j, ‖c i - c j‖^2 =
      2 * ((p : ℝ) * (∑ i, ‖c i‖^2) - ‖∑ i, c i‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_sub, sum_sub_distrib, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum,
    ← map_sum, ← sum_mul, Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
  ring

variable {L : Type*} [Field L] [NumberField L]

omit [NeZero p] in
def sample (ζ : L) (c : Fin p → L) (t : Fin p) :=
  ∑ i, c i * (ζ^i.val)^t.val

theorem parseval_meanSq {ζ : L} (hζ : IsPrimitiveRoot ζ p) (c : Fin p → L) :
    ∑ t, meanSq (sample ζ c t) = (p : ℝ) * ∑ i, meanSq (c i) := by
  simp only [meanSq, ← sum_div, ← mul_div_assoc]
  rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset (L →ₐ[ℚ] ℂ)))
    (f := fun i σ => ‖σ (c i)‖^2), mul_sum]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  simp only [sample, map_sum, map_mul, map_pow]
  exact parseval_powers (hζ.map_of_injective σ.injective) (fun i => σ (c i))

omit [NeZero p] in
theorem pair_meanSq (c : Fin p → L) :
    ∑ i, ∑ j, meanSq (c i - c j) =
      2 * ((p : ℝ) * (∑ i, meanSq (c i)) - meanSq (∑ i, c i)) := by
  have h := sum_congr (s₁ := (univ : Finset (L →ₐ[ℚ] ℂ))) rfl
    (fun σ _ => pair_variance (fun i => σ (c i)))
  simp only [← map_sub, ← map_sum, ← mul_sum, sum_sub_distrib] at h
  rw [sum_comm] at h
  simp_rw [sum_comm (s := (univ : Finset (L →ₐ[ℚ] ℂ))) (t := (univ : Finset (Fin p)))] at h
  simp only [meanSq, ← sum_div, ← mul_div_assoc, ← sub_div, h]

theorem meanSq_mul_root (x ζ : L) (hζ : ζ^p = 1) : meanSq (x * ζ) = meanSq x := by
  unfold meanSq
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul, norm_mul, Complex.norm_eq_one_of_pow_eq_one
    (show (σ ζ)^p = 1 by rw [← map_pow, hζ, map_one]) (NeZero.ne p), mul_one]

theorem full_split {ζ : L} (hζ : IsPrimitiveRoot ζ p) (c : Fin p → L) (x : L)
    (orbit : ∀ t, ∃ τ : L ≃ₐ[ℚ] L, τ x = sample ζ c t) :
    ∑ i, meanSq (c i) = meanSq x := by
  have he (t : Fin p) : meanSq (sample ζ c t) = meanSq x := by
    obtain ⟨τ,hτ⟩ := orbit t
    rw [← hτ, meanSq_aut]
  have h := parseval_meanSq hζ c
  simp_rw [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p)) h.symm

theorem primitive_split {ζ : L} (hζ : IsPrimitiveRoot ζ p) (c : Fin p → L) (x : L)
    (orbit : ∀ t : Fin p, t ≠ 0 → ∃ τ : L ≃ₐ[ℚ] L, τ x = sample ζ c t) :
    ∑ i, ∑ j, meanSq (c i - c j) = 2*((p:ℝ)-1)*meanSq x := by
  have e : ∑ t ∈ univ.erase (0 : Fin p), meanSq (sample ζ c t) =
      ∑ _t ∈ univ.erase (0 : Fin p), meanSq x := by
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨τ,hτ⟩ := orbit t (mem_erase.mp ht).1
    rw [← hτ, meanSq_aut]
  rw [sum_erase_eq_sub (mem_univ _), parseval_meanSq hζ, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (NeZero.pos p), Nat.cast_one] at e
  rw [pair_meanSq, mul_assoc, ← e]
  simp [sample]

end SpectralBounds.Arithmetic
