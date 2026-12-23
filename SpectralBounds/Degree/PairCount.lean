module
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Root products needed for the linear, quadratic and one-pair cubic tests. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset
open scoped Classical

variable {L : Type*} [Field L]

def singles (R : Finset L) := insert 1 (R ∪ R.image Inv.inv)

def doubles (R : Finset L) :=
  singles R ∪ R.sym2.image Sym2.mul ∪ R.sym2.image (fun p => (Sym2.mul p)⁻¹) ∪
    R.offDiag.image (fun p => p.1 * p.2⁻¹)

theorem singles_card (R : Finset L) : (singles R).card ≤ 1 + 2 * R.card := by
  unfold singles
  have h := card_union_le R (R.image Inv.inv)
  have h' := card_insert_le 1 (R ∪ R.image Inv.inv)
  have h'' := card_image_le (s := R) (f := Inv.inv)
  omega

theorem doubles_card (R : Finset L) : (doubles R).card ≤ 1 + 2 * R.card + 2 * R.card^2 := by
  unfold doubles
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) card_image_le).trans ?_)
  refine (Nat.add_le_add (Nat.add_le_add (card_union_le _ _) card_image_le) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (singles_card R)
    card_image_le) le_rfl) le_rfl).trans ?_
  rw [card_sym2, offDiag_card, Nat.choose_two_right, Nat.add_sub_cancel, Nat.add_mul,
    one_mul, sq]
  have := Nat.le_mul_self R.card
  omega

theorem mul_mem_doubles {R : Finset L} (hne : ∀ z ∈ R, z ≠ 0)
    {u v : L} (hu : u ∈ singles R) (hv : v ∈ singles R) : u*v ∈ doubles R := by
  have sub : singles R ⊆ doubles R := fun _ h =>
    mem_union_left _ (mem_union_left _ (mem_union_left _ h))
  have div (x y : L) (hx : x ∈ R) (hy : y ∈ R) : x*y⁻¹ ∈ doubles R := by
    by_cases he : x = y
    · rw [he, mul_inv_cancel₀ (hne y hy)]
      exact sub (mem_insert_self _ _)
    exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,he⟩,rfl⟩)
  rcases mem_insert.mp hu with rfl | hu'
  · rw [one_mul]; exact sub hv
  rcases mem_insert.mp hv with rfl | hv'
  · rw [mul_one]; exact sub hu
  rcases mem_union.mp hu' with h | h
  · rcases mem_union.mp hv' with k | k
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨s(u,v),mk_mem_sym2_iff.mpr ⟨h,k⟩,rfl⟩)))
    obtain ⟨y,hy,rfl⟩ := mem_image.mp k
    exact div u y h hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rcases mem_union.mp hv' with k | k
  · rw [mul_comm]; exact div v x k hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp k
  rw [← mul_inv]
  exact mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨s(x,y),mk_mem_sym2_iff.mpr ⟨hx,hy⟩,rfl⟩))

def triples (R : Finset L) :=
  doubles R ∪ R.image (fun x => x*x*x) ∪ R.image (fun x => x⁻¹*x⁻¹*x⁻¹)

theorem triples_card {R : Finset L} (hr : R.card ≤ 1) : (triples R).card ≤ 7 := by
  unfold triples
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) card_image_le).trans ?_)
  refine (Nat.add_le_add (Nat.add_le_add (doubles_card R) card_image_le) le_rfl).trans ?_
  have h : R.card^2 ≤ 1 := by simpa using Nat.pow_le_pow_left hr 2
  omega

theorem mul_mem_triples {R : Finset L} (hne : ∀ z ∈ R, z ≠ 0) (hr : R.card ≤ 1)
    {u v w : L} (hu : u ∈ singles R) (hv : v ∈ singles R) (hw : w ∈ singles R) :
    u*v*w ∈ triples R := by
  have sub {x y} (hx : x ∈ singles R) (hy : y ∈ singles R) : x*y ∈ triples R :=
    mem_union_left _ (mem_union_left _ (mul_mem_doubles hne hx hy))
  rcases mem_insert.mp hu with rfl | hu'
  · rw [one_mul]; exact sub hv hw
  rcases mem_insert.mp hv with rfl | hv'
  · rw [mul_one]; exact sub hu hw
  rcases mem_insert.mp hw with rfl | hw'
  · rw [mul_one]; exact sub hu hv
  have ex {t : L} (h : t ∈ R ∪ R.image Inv.inv) : ∃ x ∈ R, t = x ∨ t = x⁻¹ := by
    rcases mem_union.mp h with h | h
    · exact ⟨t,h,Or.inl rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨x,hx,Or.inr rfl⟩
  obtain ⟨x,hx,eu⟩ := ex hu'
  obtain ⟨y,hy,ev⟩ := ex hv'
  obtain ⟨z,hz,ew⟩ := ex hw'
  rw [card_le_one] at hr
  rw [hr y hy x hx] at ev
  rw [hr z hz x hx] at ew
  have hn := hne x hx
  rcases eu with rfl | rfl <;> rcases ev with rfl | rfl <;> rcases ew with rfl | rfl
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hx,rfl⟩))
  · rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]
    simpa using sub hu (show (1:L) ∈ singles R from mem_insert_self _ _)
  · rw [mul_inv_cancel₀ hn]; exact sub (mem_insert_self _ _) hw
  · rw [mul_inv_cancel₀ hn]; exact sub (mem_insert_self _ _) hw
  · rw [inv_mul_cancel₀ hn]; exact sub (mem_insert_self _ _) hw
  · rw [inv_mul_cancel₀ hn]; exact sub (mem_insert_self _ _) hw
  · rw [mul_assoc, inv_mul_cancel₀ hn, mul_one]
    simpa using sub hu (show (1:L) ∈ singles R from mem_insert_self _ _)
  · exact mem_union_right _ (mem_image.mpr ⟨_,hx,rfl⟩)
