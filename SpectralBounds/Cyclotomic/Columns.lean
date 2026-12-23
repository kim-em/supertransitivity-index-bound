module
public import SpectralBounds.Fourier.Conductors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The pointwise and mean square Gauss estimates from the same table
of character sums. There is one column per inflated character. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset Real
open scoped ComplexConjugate

variable {χ : Type*} [Fintype χ] {A : ℂ → ℂ} {E : ℝ}

omit [Fintype χ] in
theorem orthogonal_sum {α : Type*} (Z : Finset α) (C : Finset χ) (u : α → χ → ℂ)
    (orth : ∀ c ∈ C, ∀ b ∈ C, c ≠ b → ∑ z ∈ Z, u z c * conj (u z b) = 0) :
    ∑ z ∈ Z, ‖∑ c ∈ C, u z c‖^2 = ∑ c ∈ C, ∑ z ∈ Z, ‖u z c‖^2 := by
  classical
  have h : (∑ z ∈ Z, (∑ c ∈ C, u z c) * conj (∑ c ∈ C, u z c)) =
      ∑ c ∈ C, ∑ z ∈ Z, u z c * conj (u z c) := by
    simp_rw [Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    simp_rw [map_sum,Finset.mul_sum]
    rw [sum_comm]
    exact sum_eq_single_of_mem c hc (fun b hb hbc => orth c hc b hb hbc.symm)
  simpa only [Complex.mul_conj',Complex.re_sum,← Complex.ofReal_pow,Complex.ofReal_re]
    using congrArg Complex.re h

structure Columns (A : ℂ → ℂ) (χ : Type*) [Fintype χ] where
  roots : Finset ℂ
  order : ℂ → ℕ
  pos : ∀ z ∈ roots, 1 ≤ order z
  count : ∀ a, (roots.filter (fun z => order z = a)).card ≤ a.totient
  f : χ → ℕ
  conductor : ∀ c, 1 ≤ f c
  u : ℂ → χ → ℂ
  expansion : ∀ z ∈ roots, A z * (order z).totient =
    ∑ c : χ with f c ∣ order z, u z c
  gauss : ∀ z ∈ roots, ∀ c, f c ∣ order z → ‖u z c‖ ≤ √(f c)
  orth : ∀ a, ∀ c, f c ∣ a → ∀ b, f b ∣ a → c ≠ b →
    ∑ z ∈ roots with order z = a, u z c * conj (u z b) = 0

namespace Columns
variable (T : Columns A χ)

theorem pointwise (size : Fintype.card χ ≤ E) (z) (hz : z ∈ T.roots) :
    ‖A z‖ * (T.order z).totient ≤ E*√(T.order z) := by
  have h := norm_sum_le (univ.filter fun c => T.f c ∣ T.order z) (T.u z)
  rw [← T.expansion z hz,norm_mul,Complex.norm_natCast] at h
  apply h.trans
  calc
    _ ≤ ∑ _c ∈ univ.filter (fun c => T.f c ∣ T.order z), √(T.order z) := by
      refine sum_le_sum fun c hc => ?_
      have dv := (mem_filter.mp hc).2
      exact (T.gauss z hz c dv).trans (sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_of_dvd (T.pos z hz) dv)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (by rwa [card_univ])

theorem per_order (a : ℕ) (ha : 1 ≤ a) :
    (∑ z ∈ T.roots with T.order z = a, ‖A z‖^2) ≤
      ∑ c : χ with T.f c ∣ a, (T.f c:ℝ)/a.totient := by
  let Z := T.roots.filter fun z => T.order z = a
  let C := univ.filter fun c => T.f c ∣ a
  have ht : 0 < (a.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (a.totient:ℝ)^2)
  rw [Finset.sum_mul,Finset.sum_mul]
  have e (z) (hz : z ∈ Z) : ‖A z‖^2 * (a.totient:ℝ)^2 = ‖∑ c ∈ C, T.u z c‖^2 := by
    have h := T.expansion z (mem_filter.mp hz).1
    rw [(mem_filter.mp hz).2] at h
    unfold C
    rw [← h,norm_mul,Complex.norm_natCast,mul_pow]
  rw [sum_congr rfl e,orthogonal_sum Z C T.u (fun c hc b hb =>
    T.orth a c (mem_filter.mp hc).2 b (mem_filter.mp hb).2)]
  refine sum_le_sum fun c hc => ?_
  calc
    _ ≤ ∑ _z ∈ Z, (T.f c:ℝ) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hr,he⟩ := mem_filter.mp hz
      have h := T.gauss z hr c (by rw [he]; exact (mem_filter.mp hc).2)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (sq_sqrt (by positivity))
    _ ≤ (a.totient:ℝ)*T.f c := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (T.count a)) (by positivity)
    _ = _ := by field_simp

def low (M : ℝ) := T.roots.filter fun z => (T.order z:ℝ) ≤ M

theorem total {M : ℝ} (hm : 1 ≤ M) (size : Fintype.card χ ≤ E) :
    ∑ z ∈ T.low M, ‖A z‖^2 ≤ 3/2*E*(2+log M)^2 := by
  apply orbit_squares T.f T.conductor hm size A T.order (T.low M)
    (fun z hz => ⟨T.pos z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
  intro a ha
  apply le_trans _ (T.per_order a (mem_Icc.mp ha).1)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro z hz
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩

end Columns

theorem from_characters {k : ℕ} {d : ℝ} {μ : Indicator k d}
    {G : Type*} [Fintype G] [Nonempty G] (P : Permutations μ G)
    (hd : 3 ≤ d) (he : 1 ≤ E) (hk : 0 < k)
    (T : Columns P.A χ) (size : Fintype.card χ ≤ E) (sub : μ.off ⊆ T.roots)
    (code : ∀ z ∈ μ.off, Nonempty (Residues (fun g => P.σ g z) (T.order z) E)) :
    (k:ℝ) ≤ 576*E*d^2*log (32*E*d)^2 := by
  have hm : 1 ≤ (16*E*d)^4 := one_le_pow₀ (by nlinarith)
  apply P.indicator_degree hd he hk T.order code (fun z hz => T.pointwise size z (sub hz))
    (T.low ((16*E*d)^4)) _ (T.total hm size)
  intro z hz h
  exact le_of_not_ge (fun e => h (mem_filter.mpr ⟨sub hz,e⟩))

end SpectralBounds.Arithmetic
