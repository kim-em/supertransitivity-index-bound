module
public import SpectralBounds.Cyclotomic.RootColumns
import Mathlib.Tactic.Linarith

/-! Uniqueness on sparse unions of root cosets. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset
open scoped Classical

variable {L : Type*} [Field L] [NumberField L] {N B P : ℕ} [NeZero N] [NeZero B]
  [IsCyclotomicExtension {N} ℚ L] {β : L} {ι : Type*} [Fintype ι]

omit [NeZero B] in
theorem distinct_columns_zero (σ : L →ₐ[ℚ] ℂ) (a : ι → ℂ) (z : ι → L)
    (hB : primorial P ∣ B) (hd : B ∣ N) (hp : 0 < P) (hb : β ^ B = 1)
    (root : ∀ i, z i ^ N = 1) (inj : Function.Injective fun i => z i ^ B)
    (size : Fintype.card ι ≤ P)
    (hz : ∀ τ : fixingRoot β, ∑ i, a i * σ (τ.val (z i)) = 0) (i : ι) : a i = 0 := by
  let v := fun j => column β σ (a j) (z j)
  have h : ∑ j, v j = 0 := by
    ext τ
    simpa [v,column] using hz τ
  have g := gram univ v (by positivity : (0:ℝ) ≤ 1/P) (fun j _ k _ hjk =>
    column_cross σ _ _ hB hd hp hb (root j) (root k) (inj.ne hjk))
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), card_univ] at g
  have hpos : 0 < 1 - ((Fintype.card ι:ℝ)-1)*(1/P) := by
    rw [sub_pos, ← div_eq_mul_one_div, div_lt_iff₀ (by positivity : (0:ℝ) < P)]
    linarith [show (Fintype.card ι:ℝ) ≤ P by exact_mod_cast size]
  have hi := (single_le_sum (f := fun j => ‖v j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (nonpos_of_mul_nonpos_right g hpos)
  rw [show v i = column β σ (a i) (z i) from rfl, column_norm_sq β σ _ (root i)] at hi
  by_contra hn
  exact hi.not_gt (by have := norm_pos_iff.mpr hn; positivity)

omit [IsCyclotomicExtension {N} ℚ L] [NeZero N] in
theorem column_ratio (hb : IsPrimitiveRoot β B) (τ : fixingRoot β) {u v : L}
    (hv : v ≠ 0) (h : u^B = v^B) : τ.val u = (u/v) * τ.val v := by
  obtain ⟨j,_,hj⟩ := hb.eq_pow_of_pow_eq_one
    (show (u/v)^B = 1 by rw [div_pow, h, div_self (pow_ne_zero _ hv)])
  have he : τ.val (u/v) = u/v := by rw [← hj, map_pow, show τ.val β = β from τ.property]
  rw [← he, ← map_mul, div_mul_cancel₀ _ hv]

omit [IsCyclotomicExtension {N} ℚ L] in
/-- Merge terms with equal B-th powers using a chosen representative for each fiber. -/
theorem merge_columns (σ : L →ₐ[ℚ] ℂ) (a : ι → ℂ) (z : ι → L)
    (hb : IsPrimitiveRoot β B) (root : ∀ i, z i ^ N = 1)
    (S : Finset L) (f : ι → S) (hf : ∀ i, (f i).val = z i ^ B)
    (r : S → ι) (hr : ∀ k, z (r k) ^ B = k.val) (τ : fixingRoot β) :
    ∑ k : S, (∑ j with f j = k, a j * σ (z j / z (r k))) * σ (τ.val (z (r k))) =
      ∑ i, a i * σ (τ.val (z i)) := by
  have hn (j) : z j ≠ 0 := fun e => by have h := root j; simp [e, NeZero.ne N] at h
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) (fun j _ => mem_univ _)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hc : z j ^ B = z (r k) ^ B := by
    rw [hr, ← hf, (mem_filter.mp hj).2]
  rw [column_ratio hb τ (hn _) hc, map_mul, mul_assoc]

/-- An isolated term in any short relation must vanish, even if the
remaining terms share cosets. -/
theorem isolated_column_zero (σ : L →ₐ[ℚ] ℂ) (a : ι → ℂ) (z : ι → L)
    (hB : primorial P ∣ B) (hd : B ∣ N) (hp : 0 < P) (hb : IsPrimitiveRoot β B)
    (root : ∀ i, z i ^ N = 1) (size : Fintype.card ι ≤ P)
    (hz : ∀ τ : fixingRoot β, ∑ i, a i * σ (τ.val (z i)) = 0)
    (i : ι) (isolated : ∀ j, z j ^ B = z i ^ B → j = i) : a i = 0 := by
  let S := univ.image (fun j => z j ^ B)
  let f : ι → S := fun j => ⟨_, mem_image_of_mem _ (mem_univ j)⟩
  have hr (k : S) : ∃ j, z j ^ B = k.val := by
    obtain ⟨j,_,hj⟩ := mem_image.mp k.property
    exact ⟨j,hj⟩
  choose r hr using hr
  have hn (j) : z j ≠ 0 := fun e => by have h := root j; simp [e, NeZero.ne N] at h
  let b := fun k : S => ∑ j with f j = k, a j * σ (z j / z (r k))
  have he (τ : fixingRoot β) : ∑ k : S, b k * σ (τ.val (z (r k))) = 0 :=
    (merge_columns σ a z hb root S f (fun _ => rfl) r hr τ).trans (hz τ)
  have hs : Fintype.card S ≤ P := by
    rw [Fintype.card_coe]
    exact card_image_le.trans (by simpa using size)
  have hi := distinct_columns_zero σ b (fun k => z (r k)) hB hd hp hb.pow_eq_one
    (fun k => root _) (fun k l h => Subtype.ext ((hr k).symm.trans (h.trans (hr l)))) hs he (f i)
  have hri := isolated (r (f i)) (hr (f i))
  unfold b at hi
  have hsing : univ.filter (fun j => f j = f i) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => isolated j (congrArg Subtype.val h), fun h => congrArg f h⟩
  rw [hsing, sum_singleton, hri, div_self (hn i), map_one, mul_one] at hi
  exact hi
