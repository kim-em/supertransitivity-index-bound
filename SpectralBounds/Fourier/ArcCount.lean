module
public import SpectralBounds.Index.PrimeProduct
public import SpectralBounds.Fourier.Chord
public import SpectralBounds.Fourier.Orbits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Arc concentration and the cutoff in the sum over orders. -/
@[expose] public section
namespace SpectralBounds.Arithmetic
open Finset Real

theorem short_interval {a : ℕ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) (h1 : y ≤ 1) :
    ((survivors a.primeFactors (y*a)).card:ℝ) ≤ 7*y*(1-log y)*a.totient := by
  have ly := log_nonpos hy.le h1
  have ha' : 0 < (a:ℝ) := by positivity
  rcases le_total 1 (y^2*a) with h|h
  · have b := discrepancy a.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      (y*a) (by positivity)
    rw [prime_density ha,show y*a*((a.totient:ℝ)/a) = y*a.totient by field_simp] at b
    have c := large_error ha hy.le h
    linarith only [(abs_le.mp b).2,c,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ y*a.totient by positivity) ly]
  · have l := log_le_log (by positivity : 0 < y^2*a) h
    rw [log_mul (by positivity) ha'.ne',log_pow,log_one] at l
    norm_num at l
    have b : ((survivors a.primeFactors (y*a)).card:ℝ) ≤ y*a := by
      apply le_trans _ (Nat.floor_le (by positivity : 0 ≤ y*a))
      apply Nat.cast_le.mpr
      unfold survivors
      apply le_trans (card_filter_le _ _)
      simp [Nat.card_Icc]
    have c : (a:ℝ) ≤ 7*(1-log y)*a.totient := by
      apply (totient_log ha).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    linarith only [b,mul_le_mul_of_nonneg_left c hy.le]

/-- A signed primitive residue for each image of a nonidentity root.
The fiber estimate says the orbit occupies at least a 1/E fraction of
the primitive roots, with equal multiplicity on the orbit. -/
structure Residues {G : Type*} [Fintype G] (z : G → ℂ) (a : ℕ) (E : ℝ) where
  pos : 0 < a
  code : G → Bool × ℕ
  num : ∀ g, 1 ≤ (code g).2
  prime : ∀ g p, p ∈ a.primeFactors → ¬ p ∣ (code g).2
  dist : ∀ g, turns (z g) = ((code g).2:ℝ)/a
  fiber : ∀ b, ((univ.filter (fun g => code g = b)).card:ℝ) * a.totient ≤ Fintype.card G * E

theorem Residues.count {G : Type*} [Fintype G] {z : G → ℂ} {a : ℕ} {E : ℝ}
    (r : Residues z a E) (he : 1 ≤ E) {y : ℝ} (hy : 0 < y) (h1 : y ≤ 1) :
    ((univ.filter (fun g => turns (z g) ≤ y)).card:ℝ) ≤
      Fintype.card G * (14*E*y*(1-log y)) := by
  let S := survivors a.primeFactors (y*a)
  let T := (univ : Finset Bool) ×ˢ S
  have ha := r.pos
  have he' : 0 < E := by linarith
  have hp : 0 < (a.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr ha)
  have eq (g) : turns (z g) ≤ y ↔ r.code g ∈ T := by
    rw [r.dist,div_le_iff₀ (by positivity)]
    simp only [T,S,mem_product,mem_univ,true_and,survives (by positivity : 0 ≤ y*a),
      r.num g]
    exact ⟨fun h => ⟨h,r.prime g⟩,And.left⟩
  simp_rw [eq]
  rw [← sum_card_fiberwise_eq_card_filter univ T r.code]
  apply le_of_mul_le_mul_right _ hp
  rw [Nat.cast_sum,Finset.sum_mul]
  apply le_trans (sum_le_sum (fun b (_ : b ∈ T) => r.fiber b))
  rw [sum_const,nsmul_eq_mul,show T.card = 2*S.card by simp [T],Nat.cast_mul,Nat.cast_ofNat]
  have b : (S.card:ℝ) ≤ 7*y*(1-log y)*a.totient := short_interval ha hy h1
  linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ Fintype.card G * E by positivity)]

theorem high_order {a : ℕ} {E d x : ℝ} (ha : 0 < a) (hd : 0 < d) (he : 0 < E)
    (high : (16*E*d)^4 ≤ a) (gauss : x * a.totient ≤ E*√a) :
    x ≤ 1/(8*d) := by
  have ht : 0 < (a.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr ha)
  apply le_of_mul_le_mul_right _ ht
  apply gauss.trans
  rw [one_div,le_inv_mul_iff₀ (by positivity : 0 < 8*d)]
  apply (pow_le_pow_iff_left₀ (by positivity) ht.le (by decide : 4 ≠ 0)).mp
  have s : (√a)^4 = (a:ℝ)^2 := by rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt (by positivity)]
  rw [mul_pow,mul_pow,mul_pow,s]
  linarith only [(totient_bounds ha).1,mul_le_mul_of_nonneg_right high (sq_nonneg (a:ℝ))]

namespace Permutations
variable {k : ℕ} {d E : ℝ} {μ : Indicator k d} {G : Type*} [Fintype G] [Nonempty G]

theorem indicator_degree (P : Permutations μ G) (hd : 3 ≤ d) (he : 1 ≤ E) (hk : 0 < k)
    (order : ℂ → ℕ)
    (code : ∀ z ∈ μ.off, Nonempty (Residues (fun g => P.σ g z) (order z) E))
    (gauss : ∀ z ∈ μ.off, ‖P.A z‖ * (order z).totient ≤ E*√(order z))
    (low : Finset ℂ) (cut : ∀ z ∈ μ.off, z ∉ low → (16*E*d)^4 ≤ order z)
    (f3 : ∑ z ∈ low, ‖P.A z‖^2 ≤ 3/2*E*(2+log ((16*E*d)^4))^2) :
    (k:ℝ) ≤ 576*E*d^2*log (32*E*d)^2 := by
  refine P.degree hd he hk turns ?_ (fun z hz => chord (μ.unit z (mem_filter.mp hz).1)) low ?_ f3
  · intro z hz y hy h1
    exact (code z hz).some.count he hy h1
  · intro z hz h
    exact high_order (code z hz).some.pos (by linarith) (by linarith) (cut z hz h) (gauss z hz)

end Permutations
end SpectralBounds.Arithmetic
