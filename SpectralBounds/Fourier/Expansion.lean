module
public import SpectralBounds.Fourier.Roots
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset ZMod DirichletCharacter
open scoped Classical

variable {m a : ℕ} [NeZero m] [NeZero a]
variable (H : Subgroup (ZMod m)ˣ)

def fixedChars : Finset (DirichletCharacter ℂ m) :=
  univ.filter fun χ => ∀ h : H, χ (h.val : ZMod m) = 1

theorem sum_subgroup (χ : DirichletCharacter ℂ m) :
    ∑ h : H, χ (h.val : ZMod m) =
      if χ ∈ fixedChars H then (Fintype.card H : ℂ) else 0 := by
  by_cases he : ∀ h : H, χ (h.val : ZMod m) = 1
  · rw [ite_eq_left (show χ ∈ fixedChars H from mem_filter.mpr ⟨mem_univ _, he⟩)]
    simp [he]
  rw [ite_eq_right (by simpa [fixedChars] using he)]
  push Not at he
  obtain ⟨g,hg⟩ := he
  refine eq_zero_of_mul_eq_self_left hg ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  simp

theorem projector (x : (ZMod m)ˣ) :
    (Fintype.card H : ℂ) * ∑ χ ∈ fixedChars H, χ (x : ZMod m) =
      ∑ h : H, if h.val = x then (m.totient : ℂ) else 0 := by
  calc
    _ = ∑ χ : DirichletCharacter ℂ m, (∑ h : H, χ (h.val : ZMod m)) * χ x := by
      rw [mul_sum]
      unfold fixedChars
      rw [sum_filter]
      refine sum_congr rfl fun χ _ => ?_
      rw [sum_subgroup]
      simp [fixedChars, ite_mul]
    _ = _ := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine Fintype.sum_equiv (Equiv.inv H) _ _ fun h => ?_
      simpa [← Units.ext_iff] using
        (sum_char_inv_mul_char_eq ℂ (h.val⁻¹).isUnit (x : ZMod m))

theorem fixed_card : (fixedChars H).card = H.index := by
  have h := projector H 1
  have hi (u : H) : u.val = 1 ↔ u = 1 := ⟨fun e => Subtype.ext e, fun e => by rw [e]; rfl⟩
  simp [hi] at h
  have hn : Fintype.card H * (fixedChars H).card = m.totient := by exact_mod_cast h
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := H))
  rw [hn, mul_comm]
  simpa [Nat.card_eq_fintype_card, card_units_eq_totient] using H.index_mul_card.symm

theorem weighted_projector (F : (ZMod m)ˣ → ℂ) :
    (Fintype.card H : ℂ) * (∑ χ ∈ fixedChars H, ∑ x : (ZMod m)ˣ, χ x * F x) =
      (m.totient : ℂ) * ∑ h : H, F h.val := by
  rw [sum_comm, mul_sum]
  simp_rw [← sum_mul, ← mul_assoc, projector, sum_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun h _ => by simp [ite_mul]

theorem push_sum {G D : Type*} [Group G] [Group D] [Fintype G] [Fintype D]
    (π : G →* D) (hs : Function.Surjective π) (f : D → ℂ) :
    (Fintype.card D : ℂ) * (∑ x : G, f (π x)) =
      (Fintype.card G : ℂ) * ∑ y : D, f y := by
  calc
    _ = ∑ y : D, ∑ x : G, f (y * π x) := by
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
      refine sum_congr rfl fun y _ => ?_
      obtain ⟨g, rfl⟩ := hs y
      exact (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => by simp).symm
    _ = _ := by
      rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.mulRight (π x)) _ _ fun y => rfl

omit [NeZero a] in
theorem cancel_kernel (ha : a ∣ m) (χ : DirichletCharacter ℂ m)
    (h : ¬ χ.conductor ∣ a) (f : (ZMod a)ˣ → ℂ) :
    ∑ x : (ZMod m)ˣ, χ x * f (unitsMap ha x) = 0 := by
  have hn : ¬ (unitsMap ha).ker ≤ χ.toUnitHom.ker := fun e =>
    h (χ.conductor_dvd_of_mem_conductorSet ((χ.factorsThrough_iff_ker_unitsMap ha).mpr e))
  obtain ⟨g, hg, hc⟩ := Set.not_subset.mp hn
  change unitsMap ha g = 1 at hg
  change χ.toUnitHom g ≠ 1 at hc
  have hg' : χ g ≠ 1 := fun e => hc (Units.ext (by simpa using e))
  refine eq_zero_of_mul_eq_self_left hg' ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => ?_
  simp [hg, mul_assoc]

omit [NeZero m] in
theorem entry_units (z : ℂ) (χ : DirichletCharacter ℂ m) (hd : χ.conductor ∣ a) :
    entryAt a z χ =
      ∑ x : (ZMod a)ˣ, changeLevel hd χ.primitiveCharacter x * z ^ (x : ZMod a).val := by
  simp only [entryAt, dite_eq_left (NeZero.ne a), dite_eq_left hd]
  symm
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
  intro x hx
  rw [MulChar.map_nonunit _ (fun hu => hx ⟨hu.unit,rfl⟩), zero_mul]

omit [NeZero a] in
theorem power_reduce (ha : a ∣ m) (z : ℂ) (hz : z ^ a = 1) (x : (ZMod m)ˣ) :
    z ^ (x : ZMod m).val = z ^ (unitsMap ha x : ZMod a).val := by
  rw [unitsMap_val, ← natCast_val, val_natCast, ← pow_eq_pow_mod _ hz]

theorem reduce_sum (ha : a ∣ m) (z : ℂ) (hz : z ^ a = 1) (χ : DirichletCharacter ℂ m) :
    (a.totient : ℂ) * (∑ x : (ZMod m)ˣ, χ x * z ^ (x : ZMod m).val) =
      (m.totient : ℂ) * (if χ.conductor ∣ a then entryAt a z χ else 0) := by
  let f := fun x : (ZMod a)ˣ => z ^ (x : ZMod a).val
  simp_rw [power_reduce ha z hz]
  by_cases hd : χ.conductor ∣ a
  · rw [ite_eq_left hd, entry_units z χ hd]
    let ψ := changeLevel hd χ.primitiveCharacter
    have hψ (x : (ZMod m)ˣ) : χ x = ψ (unitsMap ha x) := by
      rw [unitsMap_val, ← changeLevel_eq_cast_of_dvd ψ ha]
      unfold ψ
      rw [← changeLevel_trans, changeLevel_primitiveCharacter]
    simp_rw [hψ]
    simpa only [card_units_eq_totient] using
      push_sum (unitsMap ha) (unitsMap_surjective ha) (fun y => ψ y * f y)
  · rw [ite_eq_right hd, cancel_kernel ha χ hd f, mul_zero, mul_zero]

def orbitMean (z : ℂ) : ℂ :=
  (Fintype.card H : ℂ)⁻¹ * ∑ h : H, z ^ (h.val : ZMod m).val

theorem orbit_expansion (z : ℂ) (hz : z ∈ rootsAt m) :
    orbitMean H z * (orderOf z).totient =
      ∑ χ ∈ fixedChars H, if χ.conductor ∣ orderOf z then entry z χ else 0 := by
  have ha := mem_rootsAt.mp hz
  have : NeZero (orderOf z) := ⟨(Nat.pos_of_dvd_of_pos ha (NeZero.pos m)).ne'⟩
  have ht : (m.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  have hh : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ ht
  apply mul_left_cancel₀ hh
  have e := weighted_projector H (fun x => z ^ (x : ZMod m).val)
  have r := sum_congr (s₁ := fixedChars H) rfl
    (fun χ _ => reduce_sum ha z (pow_orderOf_eq_one z) χ)
  rw [← mul_sum, ← mul_sum] at r
  unfold entry orbitMean
  rw [← r, mul_left_comm (Fintype.card H : ℂ) ((orderOf z).totient : ℂ), e]
  field_simp

def fixedEmbedding : ↥(fixedChars H) ↪ DirichletCharacter ℂ m :=
  ⟨Subtype.val, Subtype.val_injective⟩

def orbitTable : Columns (orbitMean H) ↥(fixedChars H) :=
  characterTable (orbitMean H) (fixedEmbedding H) (by
    intro z hz
    rw [orbit_expansion H z hz, sum_filter]
    exact ((fixedChars H).sum_attach (fun χ =>
      if χ.conductor ∣ orderOf z then entry z χ else 0)).symm)
end SpectralBounds.Arithmetic
