module
public import SpectralBounds.Degree.LinearTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The distinct conjugates in the ambient Galois field. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Real Finset IntermediateField
open scoped Classical

variable {L : Type*} [Field L] [NumberField L] {x y : L}

def conjugates (x : L) := univ.image (fun τ : L ≃ₐ[ℚ] L => τ x)

@[simp] theorem self_mem_conjugates (x : L) : x ∈ conjugates x :=
  mem_image.mpr ⟨1,mem_univ _,rfl⟩

theorem conjugates_mem (τ : L ≃ₐ[ℚ] L) (hy : y ∈ conjugates x) : τ y ∈ conjugates x := by
  obtain ⟨g,_,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨τ*g,mem_univ _,rfl⟩

theorem sum_conjugates (x : L) (τ : L ≃ₐ[ℚ] L) (f : L → ℝ) :
    ∑ y ∈ conjugates x, f (τ y) = ∑ y ∈ conjugates x, f y := by
  refine sum_bij (fun y _ => τ y) (fun _ hy => conjugates_mem τ hy)
    (fun _ _ _ _ e => τ.injective e) ?_ (fun _ _ => rfl)
  exact fun y hy => ⟨τ.symm y,conjugates_mem τ.symm hy,τ.apply_symm_apply y⟩

theorem orbit_fiber (hy : y ∈ conjugates x) :
    (univ.filter (fun τ : L ≃ₐ[ℚ] L => τ x = y)).card = Fintype.card (fixingRoot x) := by
  obtain ⟨g,_,rfl⟩ := mem_image.mp hy
  rw [← card_univ]
  symm
  refine card_bij (fun h _ => g*h.val) ?_ ?_ ?_
  · intro h _
    exact mem_filter.mpr ⟨mem_univ _,congrArg g (show h.val x = x from h.property)⟩
  · exact fun _ _ _ _ he => Subtype.ext (mul_left_cancel he)
  · intro τ hτ
    have he : (g⁻¹ * τ) x = x := by
      change g.symm (τ x) = x
      rw [(mem_filter.mp hτ).2, g.symm_apply_apply]
    exact ⟨⟨_,he⟩,mem_univ _,mul_inv_cancel_left _ _⟩

theorem orbit_sum (x : L) (f : L → ℝ) :
    ∑ τ : L ≃ₐ[ℚ] L, f (τ x) = Fintype.card (fixingRoot x) * ∑ y ∈ conjugates x, f y := by
  rw [← sum_fiberwise_of_maps_to' (g := fun τ : L ≃ₐ[ℚ] L => τ x) (t := conjugates x)
    (fun τ hτ => mem_image.mpr ⟨τ,hτ,rfl⟩) f, mul_sum]
  exact sum_congr rfl fun y hy => by rw [sum_const, orbit_fiber hy, nsmul_eq_mul]

variable [IsGalois ℚ L]

theorem conjugates_card (x : L) : (conjugates x).card = Module.finrank ℚ ℚ⟮x⟯ := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixing_simple]
  have h := orbit_sum x (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have he : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card (fixingRoot x) * (conjugates x).card :=
    by exact_mod_cast h
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := fixingRoot x))
  rw [mul_comm, ← he]
  simpa [Nat.card_eq_fintype_card] using (fixingRoot x).index_mul_card.symm

variable [Algebra L ℂ]

theorem log_integral (hx : IsIntegral ℤ x) :
    0 ≤ ∑ τ : L ≃ₐ[ℚ] L, log ‖algebraMap L ℂ (τ x)‖ := by
  by_cases hn : x = 0
  · simp [hn]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  have nz : z ≠ 0 := by
    rintro rfl
    exact hn (by simpa using hz.symm)
  have hp : 1 ≤ ∏ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ := by
    rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, ← hz]
    change 1 ≤ ‖algebraMap ℚ ℂ (z : ℚ)‖
    rw [map_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs nz
  have h := log_nonneg hp
  rw [log_prod (fun σ _ => norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hn)),
    ← Equiv.sum_comp (Normal.algHomEquivAut ℚ ℂ L).symm (fun σ => log ‖σ x‖)] at h
  exact h

omit [IsGalois ℚ L] [Algebra L ℂ] in
theorem conjugate_integral (hx : IsIntegral ℤ x) (hy : y ∈ conjugates x) : IsIntegral ℤ y := by
  obtain ⟨τ,_,rfl⟩ := mem_image.mp hy
  exact map_isIntegral_int τ hx

/-- The diagonal contributes zero by the convention for log zero. -/
theorem log_discriminant (hx : IsIntegral ℤ x) :
    0 ≤ ∑ y ∈ conjugates x, ∑ z ∈ conjugates x, log ‖algebraMap L ℂ (y-z)‖ := by
  let f := fun y z : L => log ‖algebraMap L ℂ (y-z)‖
  have ht (τ : L ≃ₐ[ℚ] L) :
      ∑ y ∈ conjugates x, ∑ z ∈ conjugates x, log ‖algebraMap L ℂ (τ (y-z))‖ =
      ∑ y ∈ conjugates x, ∑ z ∈ conjugates x, f y z := by
    rw [← sum_conjugates x τ (fun y => ∑ z ∈ conjugates x, f y z)]
    refine sum_congr rfl fun y _ => ?_
    simp_rw [map_sub τ]
    exact sum_conjugates x τ (f (τ y))
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr (Fintype.card_pos (α := L ≃ₐ[ℚ] L)))
  change 0 ≤ _ * ∑ y ∈ conjugates x, ∑ z ∈ conjugates x, f y z
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine le_trans ?_ (sum_congr rfl (fun τ _ => ht τ)).le
  rw [sum_comm]
  refine sum_nonneg fun y hy => ?_
  rw [sum_comm]
  exact sum_nonneg fun z hz => log_integral ((conjugate_integral hx hy).sub
    (conjugate_integral hx hz))

theorem variance_le_orbit (x : L) (r : ℝ) :
    (conjugates x).card * variance x ≤ ∑ y ∈ conjugates x, ‖algebraMap L ℂ y - (↑r : ℂ)‖^2 := by
  let e := (Normal.algHomEquivAut ℚ ℂ L).symm
  have hc := orbit_sum x (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hc
  have h := le_add_of_nonneg_right (a := variance x) (sq_nonneg (centroid x - r))
  rw [← translate_variance, ← Fintype.card_congr e, le_div_iff₀ (by positivity),
    ← Equiv.sum_comp e (fun σ => ‖σ x - (↑r : ℂ)‖^2), hc] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := fixingRoot x)))
  rw [← orbit_sum x (fun y => ‖algebraMap L ℂ y - (↑r : ℂ)‖^2), ← mul_assoc, mul_comm _ (variance x)]
  exact h

theorem log_erase {α : Type*} (S : Finset α) {i : α} (hi : i ∈ S) (v : α → ℝ) {I : ℝ}
    (h : 0 ≤ ∑ j ∈ S, ∑ k ∈ S, log |v j - v k|)
    (hI : ∀ j ∈ S.erase i, log |v i - v j| ≤ log I) :
    -2*(S.erase i).card*log I ≤ ∑ j ∈ S.erase i, ∑ k ∈ S.erase i, log |v j - v k| := by
  have he : 0 ≤ ∑ j ∈ insert i (S.erase i), ∑ k ∈ insert i (S.erase i), log |v j - v k| := by
    rwa [insert_erase hi]
  simp only [sum_insert (notMem_erase _ _), sub_self, abs_zero, log_zero, zero_add,
    sum_add_distrib] at he
  have hl := sum_le_sum hI
  have hr := sum_le_sum (s := S.erase i) fun j hj =>
    (show log |v j - v i| ≤ log I by rw [abs_sub_comm]; exact hI j hj)
  rw [sum_const, nsmul_eq_mul] at hl hr
  linarith
