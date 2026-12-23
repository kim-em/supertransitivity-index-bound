module
public import SpectralBounds.Degree.OrbitTest
public import SpectralBounds.Cyclotomic.Cosets
public import SpectralBounds.Index.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset IntermediateField Polynomial
open scoped Classical

variable {L : Type*} [Field L] [NumberField L] {N P : ℕ} [NeZero N] {β x : L}
    [IsCyclotomicExtension {N} ℚ L]

theorem fixing_simple (x : L) : (ℚ⟮x⟯).fixingSubgroup = fixingRoot x := by
  ext τ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  change (∀ y ∈ ℚ⟮x⟯, τ y = y) ↔ τ x = x
  refine ⟨fun h => h x (mem_adjoin_simple_self _ _), fun h y hy => ?_⟩
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz => rwa [Set.mem_singleton_iff.mp hz]
  | algebraMap r => exact τ.commutes r
  | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  | inv _ _ h₁ => rw [map_inv₀, h₁]
  | mul _ _ _ _ h₁ h₂ => rw [map_mul, h₁, h₂]

omit [NeZero N] in
include N in
theorem degree_relative {B : ℕ} [NeZero B] (hβ : IsPrimitiveRoot β B) (x : L) :
    Module.finrank ℚ ℚ⟮x⟯ ≤ relativeDegree β x * B.totient := by
  have := IsCyclotomicExtension.isGalois {N} ℚ L
  have h : (fixingRoot β).index = B.totient := by
    rw [← fixing_simple, ← IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ β),
      ← hβ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (NeZero.pos B)),
      natDegree_cyclotomic]
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixing_simple, ← h]
  let H := fixingRoot x
  let G := fixingRoot β
  change H.index ≤ H.relIndex G * G.index
  rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index inf_le_right]
  exact Subgroup.index_antitone inf_le_left

theorem CosetExpansion.linear_test (s : CosetExpansion (primorial P) N β x)
    (σ : L →ₐ[ℚ] ℂ) (q c : ℂ)
    (hd : primorial P ∣ N) (hp : 0 < P) (hb : β^primorial P = 1)
    (bound : ∀ τ : fixingRoot β, τ.val x ≠ x → ‖q * σ (τ.val x) + c‖ ≤ 1)
    (hy : 0 < ‖q * σ x + c‖) {n : ℝ} (hn : 0 < n) (size : Fintype.card s.ι + (1:ℝ) ≤ n) :
    (1-(n-1)/P)/n - 1/‖q * σ x + c‖^2 ≤ 1/(relativeDegree β x : ℝ) := by
  let z : Option s.ι → L := fun o => Option.elim o 1 s.z
  let a : Option s.ι → ℂ := fun o => Option.elim o (q * σ s.a + c) (fun i => q * σ (s.c i))
  apply orbit_test (x := x) σ (fun y => q * σ y + c) (dvd_refl _) hd hp hb a z _ _ _ bound hy hn
  · simpa using size
  · rintro (_|i)
    · exact one_pow _
    · exact s.root i
  · rintro (_|i) (_|j) he
    · rfl
    · exact (s.nonconstant j (he.symm.trans (one_pow _))).elim
    · exact (s.nonconstant i (he.trans (one_pow _))).elim
    · exact congrArg some (s.distinct he)
  · intro τ
    have h := congrArg σ (congrArg τ.val s.expansion)
    have ht : τ.val β = β := τ.property
    simp only [map_add, map_sum, map_mul, fixed_digit τ.val ht s.constant,
      fun i => fixed_digit τ.val ht (s.coeff i)] at h
    rw [h, Fintype.sum_option]
    simp only [z,a,Option.elim_none,Option.elim_some,map_one,mul_one,mul_add,mul_sum,mul_assoc]
    ring


theorem linear_primorial {I : ℝ} (hi : 60 ≤ I) (σ : L →ₐ[ℚ] ℂ) (q c : ℂ)
    (hx : IsIntegral ℤ x) (hn : ∀ z : ℤ, x ≠ z)
    (hv : variance x + 1/4 ≤ 41/100 * I)
    (hp : 4 * (variance x + 1/4) ≤ P)
    (hd : primorial P ∣ N)
    (hy : 2*I ≤ ‖q * σ x + c‖^2)
    (bound : ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x → ‖q * σ (τ x) + c‖ ≤ 1) :
    (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≤ 10*I * primorial P := by
  have hv0 : 0 ≤ variance x := by unfold variance; positivity
  have hp0 : 0 < P := by exact_mod_cast (show (0:ℝ) < P by linarith)
  have : NeZero (primorial P) := ⟨(primorial_pos P).ne'⟩
  obtain ⟨β,hβ⟩ : ∃ β : L, IsPrimitiveRoot β (primorial P) := by
    obtain ⟨t,ht⟩ := hd
    have hnz : t ≠ 0 := by intro h; exact NeZero.ne N (by rw [ht,h,mul_zero])
    have h := (IsCyclotomicExtension.zeta_spec N ℚ L).pow_of_dvd hnz
      (show t ∣ N by rw [ht]; exact dvd_mul_left _ _)
    rw [show N / t = primorial P by rw [ht, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hnz)]] at h
    exact ⟨_,h⟩
  obtain ⟨s⟩ := coset_expansion P hp hd hx hn hβ
  have hy' : 0 < ‖q * σ x + c‖ := by nlinarith [norm_nonneg (q * σ x + c)]
  have hn' : 0 < 2 * (variance x + 1/4) := by positivity
  have ht := s.linear_test σ q c hd hp0 hβ.pow_eq_one (fun τ => bound τ.val) hy' hn'
    (by linarith [s.size])
  have hb : (0:ℝ) < relativeDegree β x := by exact_mod_cast (jointFix β x).index_pos
  have hsmall := orbit_size (by linarith : 0 < I) hb hn' (by linarith only [hp]) (by linarith only [hv]) hy ht
  apply le_trans _ (mul_le_mul_of_nonneg_right hsmall.le (Nat.cast_nonneg (primorial P)))
  exact_mod_cast (degree_relative (N := N) hβ x).trans
    (Nat.mul_le_mul_left _ (Nat.totient_le _))

theorem linear_degree {I : ℝ} (hi : 60 ≤ I) (σ : L →ₐ[ℚ] ℂ) (q c : ℂ)
    (hx : IsIntegral ℤ x) (hn : ∀ z : ℤ, x ≠ z)
    (hv : variance x + 1/4 ≤ 41/100 * I)
    (hp : 4 * (variance x + 1/4) ≤ P) (hp' : (P:ℝ) ≤ 1 + 164/100*I)
    (hd : primorial P ∣ N)
    (hy : 2*I ≤ ‖q * σ x + c‖^2)
    (bound : ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x → ‖q * σ (τ x) + c‖ ≤ 1) :
    (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≤ Real.exp (3*I) := by
  exact degree_large hi (linear_primorial hi σ q c hx hn hv hp hd hy bound) le_rfl hp'

end SpectralBounds.Arithmetic
