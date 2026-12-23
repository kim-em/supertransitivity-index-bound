module
public import SpectralBounds.Fourier.Gauss
public import SpectralBounds.Cyclotomic.Columns
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset ZMod DirichletCharacter Polynomial
open scoped ComplexConjugate

variable {a m : ℕ} [NeZero a] [NeZero m]

theorem primitive_unit (u : (ZMod a)ˣ) :
    IsPrimitiveRoot (stdAddChar (u : ZMod a)) a := by
  constructor
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  · intro k hk
    rw [← AddChar.map_nsmul_eq_pow, ← (stdAddChar (N := a)).map_zero_eq_one,
      injective_stdAddChar.eq_iff, nsmul_eq_mul] at hk
    exact (natCast_eq_zero_iff _ _).mp (u.isUnit.mul_left_eq_zero.mp hk)

def rootsAt (m : ℕ) := nthRootsFinset m (1 : ℂ)

theorem mem_rootsAt {z : ℂ} : z ∈ rootsAt m ↔ orderOf z ∣ m := by
  rw [rootsAt, mem_nthRootsFinset (NeZero.pos _), orderOf_dvd_iff_pow_eq_one]

theorem roots_filter (ha : a ∣ m) :
    (rootsAt m).filter (fun z => orderOf z = a) = primitiveRoots a ℂ := by
  ext z
  rw [mem_filter, mem_rootsAt, mem_primitiveRoots (NeZero.pos a), IsPrimitiveRoot.iff_orderOf]
  exact and_iff_right_of_imp fun h => h.symm ▸ ha

theorem units_image :
    univ.image (fun u : (ZMod a)ˣ => stdAddChar (u : ZMod a)) = primitiveRoots a ℂ := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨u, _, rfl⟩ := mem_image.mp hz
    exact (mem_primitiveRoots (NeZero.pos a)).mpr (primitive_unit u)
  · rw [(primitive_unit (1 : (ZMod a)ˣ)).card_primitiveRoots,
      card_image_of_injective _ (f := fun u : (ZMod a)ˣ => stdAddChar (u : ZMod a)) (injective_stdAddChar.comp Units.val_injective),
      card_univ, card_units_eq_totient]

def entryAt (a : ℕ) (z : ℂ) (χ : DirichletCharacter ℂ m) : ℂ :=
  if h : a ≠ 0 then
    have : NeZero a := ⟨h⟩
    if hd : χ.conductor ∣ a then
      ∑ x : ZMod a, changeLevel hd χ.primitiveCharacter x * z ^ x.val
    else 0
  else 0

def entry (z : ℂ) (χ : DirichletCharacter ℂ m) := entryAt (orderOf z) z χ

omit [NeZero m] in
theorem entry_unit (u : (ZMod a)ˣ) (χ : DirichletCharacter ℂ m) (hd : χ.conductor ∣ a) :
    entry (stdAddChar (u : ZMod a)) χ =
      gaussSum (changeLevel hd χ.primitiveCharacter) (stdAddChar.mulShift u) := by
  unfold entry
  rw [← (primitive_unit u).eq_orderOf]
  simp only [entryAt, dite_eq_left (NeZero.ne a), dite_eq_left hd, gaussSum]
  refine sum_congr rfl fun x _ => ?_
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val, AddChar.mulShift_apply]
  simp [mul_comm]

theorem entry_norm (z : ℂ) (hz : z ∈ rootsAt m) (χ : DirichletCharacter ℂ m)
    (hd : χ.conductor ∣ orderOf z) : ‖entry z χ‖ ≤ Real.sqrt χ.conductor := by
  have ha := mem_rootsAt.mp hz
  have : NeZero (orderOf z) := ⟨(Nat.pos_of_dvd_of_pos ha (NeZero.pos m)).ne'⟩
  have h : z ∈ primitiveRoots (orderOf z) ℂ :=
    (mem_primitiveRoots (NeZero.pos _)).mpr (.orderOf z)
  rw [← units_image] at h
  obtain ⟨u, _, hu⟩ := mem_image.mp h
  rw [← hu, entry_unit u χ hd]
  exact column_norm χ hd u

theorem entry_orth (a : ℕ) (χ ψ : DirichletCharacter ℂ m) (hc : χ.conductor ∣ a)
    (hd : ψ.conductor ∣ a) (hne : χ ≠ ψ) :
    ∑ z ∈ rootsAt m with orderOf z = a, entry z χ * conj (entry z ψ) = 0 := by
  by_cases ha : a ∣ m
  · have : NeZero a := ⟨(Nat.pos_of_dvd_of_pos ha (NeZero.pos m)).ne'⟩
    rw [roots_filter ha, ← units_image, sum_image]
    · exact Eq.trans (sum_congr rfl (fun u _ => by rw [entry_unit u χ hc, entry_unit u ψ hd]))
        (column_orth ha χ ψ hc hd hne)
    · exact (injective_stdAddChar.comp Units.val_injective).injOn
  · apply sum_eq_zero
    intro z hz
    obtain ⟨hzr, rfl⟩ := mem_filter.mp hz
    exact (ha (mem_rootsAt.mp hzr)).elim

theorem roots_count (a : ℕ) :
    ((rootsAt m).filter (fun z => orderOf z = a)).card ≤ a.totient := by
  by_cases ha : a ∣ m
  · have : NeZero a := ⟨(Nat.pos_of_dvd_of_pos ha (NeZero.pos m)).ne'⟩
    rw [roots_filter ha, (primitive_unit (1 : (ZMod a)ˣ)).card_primitiveRoots]
  · have h : (rootsAt m).filter (fun z => orderOf z = a) = ∅ := by
      ext z
      simp only [mem_filter, mem_rootsAt, notMem_empty, iff_false]
      exact fun ⟨h,e⟩ => ha (e ▸ h)
    simp [h]

/-- Construct the table for the Fourier estimates from the character
expansion of the orbit average. -/
def characterTable {C : Type*} [Fintype C] (A : ℂ → ℂ)
    (χ : C ↪ DirichletCharacter ℂ m)
    (expansion : ∀ z ∈ rootsAt m, A z * (orderOf z).totient =
      ∑ c : C with (χ c).conductor ∣ orderOf z, entry z (χ c)) : Columns A C where
  roots := rootsAt m
  order := orderOf
  pos _ hz := Nat.pos_of_dvd_of_pos (mem_rootsAt.mp hz) (NeZero.pos m)
  count := roots_count
  f c := (χ c).conductor
  conductor c := Nat.pos_of_ne_zero (χ c).conductor_ne_zero
  u z c := entry z (χ c)
  expansion := expansion
  gauss z hz c := entry_norm z hz (χ c)
  orth a c hc b hb hne := entry_orth a (χ c) (χ b) hc hb (χ.injective.ne hne)

end SpectralBounds.Arithmetic
