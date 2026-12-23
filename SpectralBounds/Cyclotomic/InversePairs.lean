module
public import SpectralBounds.Cyclotomic.ColumnUniqueness
public import SpectralBounds.Cyclotomic.Cosets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.CosetExpansion
open Finset
open scoped Classical ComplexConjugate

variable {L : Type*} [Field L] [NumberField L] {N B P : ℕ} [NeZero N] [NeZero B]
  [IsCyclotomicExtension {N} ℚ L] {β x : L}

theorem inverse_mem (s : CosetExpansion B N β x) (σ : L →ₐ[ℚ] ℂ)
    (hB : primorial P ∣ B) (hd : B ∣ N) (hp : 0 < P) (hb : IsPrimitiveRoot β B)
    (size : 4 * (variance x + 1/4) ≤ P)
    (real : ∀ τ : fixingRoot β, conj (σ (τ.val x)) = σ (τ.val x)) (i : s.ι) :
    ∃ j, (s.z j)⁻¹ ^ B = s.z i ^ B := by
  let z : Unit ⊕ (s.ι ⊕ s.ι) → L := Sum.elim (fun _ => 1)
    (Sum.elim s.z (fun j => (s.z j)⁻¹))
  let a : Unit ⊕ (s.ι ⊕ s.ι) → ℂ := Sum.elim (fun _ => σ s.a - conj (σ s.a))
    (Sum.elim (fun j => σ (s.c j)) (fun j => -conj (σ (s.c j))))
  have root (j) : z j ^ N = 1 := by
    rcases j with u | j | j <;> simp [z, inv_pow, s.root]
  have hs : Fintype.card (Unit ⊕ (s.ι ⊕ s.ι)) ≤ P := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    have : (1:ℝ) + (Fintype.card s.ι + (Fintype.card s.ι:ℝ)) ≤ P := by linarith [s.size]
    exact_mod_cast this
  have hz (τ : fixingRoot β) : ∑ j, a j * σ (τ.val (z j)) = 0 := by
    have ht : τ.val β = β := τ.property
    have he := congrArg σ (congrArg τ.val s.expansion)
    simp only [map_add, map_sum, map_mul, fixed_digit τ.val ht s.constant,
      fun j => fixed_digit τ.val ht (s.coeff j)] at he
    have hc (j) : (σ (τ.val (s.z j)))⁻¹ = conj (σ (τ.val (s.z j))) :=
      Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one
        (by rw [← map_pow, ← map_pow, s.root, map_one, map_one]) (NeZero.ne N))
    have hr := real τ
    rw [he, map_add, map_sum] at hr
    simp only [map_mul] at hr
    simp [a, z, Fintype.sum_sum_type, hc, neg_mul, sum_neg_distrib]
    linear_combination -hr
  by_contra! hn
  have he := isolated_column_zero σ a z hB hd hp hb root hs hz (Sum.inr (Sum.inl i)) (by
    rintro (u | j | j) h
    · exact ((s.nonconstant i) (by simpa [z] using h.symm)).elim
    · exact congrArg (fun k => Sum.inr (Sum.inl k)) (s.distinct h)
    · exact (hn j h).elim)
  exact s.nz i (σ.injective (he.trans (map_zero σ).symm))

omit [IsCyclotomicExtension {N} ℚ L] [NeZero B] in
/-- Select one representative of each two-cycle. A fixed point disappears
when the base is enlarged from B-th to 2B-th roots. -/
theorem representatives (s : CosetExpansion B N β x)
    (h : ∀ i, ∃ j, (s.z j)⁻¹ ^ B = s.z i ^ B) :
    ∃ R : Finset s.ι, 2 * R.card ≤ Fintype.card s.ι ∧
      ∀ i, s.z i ^ (2*B) = 1 ∨ ∃ j ∈ R,
        s.z i ^ B = s.z j ^ B ∨ s.z i ^ B = (s.z j)⁻¹ ^ B := by
  choose f hf using h
  have inv (i) : s.z (f i) ^ B = (s.z i ^ B)⁻¹ := by
    rw [← hf i, inv_pow, inv_inv]
  have hinv : Function.Involutive f := fun i => s.distinct (by
    change s.z (f (f i)) ^ B = s.z i ^ B
    rw [inv, inv, inv_inv])
  let e := Fintype.equivFin s.ι
  let R := univ.filter fun i => e i < e (f i)
  have hm (i) : i ∈ R ↔ e i < e (f i) := by simp [R]
  have hd : Disjoint R (R.image f) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨j,hmem,rfl⟩ := mem_image.mp hj
    rw [hm, hinv j] at hi
    exact hi.not_ge (hm j |>.mp hmem).le
  refine ⟨R, ?_, fun i => ?_⟩
  · have hc := card_le_univ (R ∪ R.image f)
    rw [card_union_of_disjoint hd, card_image_of_injective _ hinv.injective, ← two_mul] at hc
    exact hc
  rcases lt_trichotomy (e i) (e (f i)) with hi | hi | hi
  · exact Or.inr ⟨i,(hm i).mpr hi,Or.inl rfl⟩
  · left
    have hn : s.z i ^ B ≠ 0 := pow_ne_zero _ (by
      intro hz
      have hr := s.root i
      simp [hz, NeZero.ne N] at hr)
    have he := inv i
    rw [← e.injective hi] at he
    rw [mul_comm, pow_mul, sq]
    exact (congrArg (fun z => s.z i ^ B * z) he).trans (mul_inv_cancel₀ hn)
  · exact Or.inr ⟨f i,(hm _).mpr (by rwa [hinv i]),Or.inr (hf i).symm⟩
