module
public import SpectralBounds.Cyclotomic.ColumnUniqueness
public import SpectralBounds.Degree.OrbitTest
public import SpectralBounds.Degree.PairCount
public import SpectralBounds.Cyclotomic.InversePairs
import Mathlib.Tactic.Ring

/-! Column support on a fiber, allowing repeated terms before collection. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset
open scoped Classical

variable {L : Type*} [Field L] [NumberField L]

def Supported (N B : ℕ) (β : L) (σ : L →ₐ[ℚ] ℂ) (S : Finset L)
    (F : fixingRoot β → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (z : ι → L),
    (∀ i, z i ^ N = 1) ∧ (∀ i, z i ^ B ∈ S) ∧
    ∀ τ : fixingRoot β, F τ = ∑ i, a i * σ (τ.val (z i))

namespace Supported

variable {N B P : ℕ} {β x : L} {σ : L →ₐ[ℚ] ℂ} {S T U : Finset L}
  {F G : fixingRoot β → ℂ}

theorem const (h : (1:L) ∈ S) (c : ℂ) : Supported N B β σ S (fun _ => c) := by
  exact ⟨Unit, inferInstance, fun _ => c, fun _ => 1, fun _ => one_pow _,
    fun _ => by simpa using h, fun τ => by simp⟩

theorem add (hf : Supported N B β σ S F) (hg : Supported N B β σ S G) :
    Supported N B β σ S (fun τ => F τ + G τ) := by
  obtain ⟨ι,fi,a,z,hz,hs,he⟩ := hf
  obtain ⟨κ,fk,b,w,hw,ht,hd⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a b, Sum.elim z w, ?_, ?_, ?_⟩
  · exact Sum.rec hz hw
  · exact Sum.rec hs ht
  · intro τ
    simp [Fintype.sum_sum_type, he, hd]

theorem mul (hf : Supported N B β σ S F) (hg : Supported N B β σ T G)
    (hm : ∀ u ∈ S, ∀ v ∈ T, u*v ∈ U) :
    Supported N B β σ U (fun τ => F τ * G τ) := by
  obtain ⟨ι,fi,a,z,hz,hs,he⟩ := hf
  obtain ⟨κ,fk,b,w,hw,ht,hd⟩ := hg
  refine ⟨ι × κ, inferInstance, fun p => a p.1 * b p.2, fun p => z p.1 * w p.2,
    fun p => by rw [mul_pow, hz, hw, one_mul], fun p => by rw [mul_pow]; exact hm _ (hs _) _ (ht _), ?_⟩
  intro τ
  dsimp only
  rw [he, hd, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp only [map_mul]; ring

theorem scale (hf : Supported N B β σ S F) (c : ℂ) :
    Supported N B β σ S (fun τ => c * F τ) := by
  obtain ⟨ι,fi,a,z,hz,hs,he⟩ := hf
  refine ⟨ι,fi,fun i => c * a i,z,hz,hs,fun τ => ?_⟩
  simp only [he, mul_sum, mul_assoc]

theorem mono (hf : Supported N B β σ S F) (h : S ⊆ T) : Supported N B β σ T F := by
  obtain ⟨ι,fi,a,z,hz,hs,he⟩ := hf
  exact ⟨ι,fi,a,z,hz,fun i => h (hs i),he⟩

theorem test [NeZero N] [NeZero B] [IsCyclotomicExtension {N} ℚ L]
    (f : L → ℂ) (hf : Supported N B β σ S (fun τ => f (τ.val x)))
    (hB : primorial P ∣ B) (hd : B ∣ N) (hp : 0 < P) (hb : IsPrimitiveRoot β B)
    (bound : ∀ τ : fixingRoot β, τ.val x ≠ x → ‖f (τ.val x)‖ ≤ 1)
    (hy : 0 < ‖f x‖) {n : ℝ} (hn : 0 < n) (size : S.card ≤ n) :
    (1-(n-1)/P)/n - 1/‖f x‖^2 ≤ 1/(relativeDegree β x : ℝ) := by
  obtain ⟨ι,fi,a,z,hz,hs,he⟩ := hf
  let A := univ.image (fun j => z j ^ B)
  let g : ι → A := fun j => ⟨_, mem_image_of_mem _ (mem_univ j)⟩
  have hr (k : A) : ∃ j, z j ^ B = k.val := by
    obtain ⟨j,_,hj⟩ := mem_image.mp k.property
    exact ⟨j,hj⟩
  choose r hr using hr
  let b := fun k : A => ∑ j with g j = k, a j * σ (z j / z (r k))
  refine orbit_test σ f hB hd hp hb.pow_eq_one b (fun k => z (r k)) (fun _ => hz _)
    (fun k l h => Subtype.ext ((hr k).symm.trans (h.trans (hr l)))) ?_ bound hy hn ?_
  · exact fun τ => (he τ).trans (merge_columns σ a z hb hz A g (fun _ => rfl) r hr τ).symm
  · rw [Fintype.card_coe]
    exact le_trans (Nat.cast_le.mpr (card_le_card (show A ⊆ S from image_subset_iff.mpr
      (fun i _ => hs i)))) size

theorem quadratic {R : Finset L} (hf : Supported N B β σ (singles R) F)
    (hne : ∀ z ∈ R, z ≠ 0) :
    Supported N B β σ (doubles R) (fun τ => 2 * (F τ)^2 - 1) := by
  have h2 := hf.mul hf (U := doubles R) (fun _ hu _ hv => mul_mem_doubles hne hu hv)
  have h1 : (1:L) ∈ doubles R := by
    simpa using mul_mem_doubles hne (show (1:L) ∈ singles R from mem_insert_self _ _)
      (show (1:L) ∈ singles R from mem_insert_self _ _)
  simp only [sq, sub_eq_add_neg]
  exact (h2.scale 2).add (const h1 (-1))

theorem cubic {R : Finset L} (hf : Supported N B β σ (singles R) F)
    (hne : ∀ z ∈ R, z ≠ 0) (hr : R.card ≤ 1) :
    Supported N B β σ (triples R) (fun τ => 4 * (F τ)^3 - 3 * F τ) := by
  let A := ((singles R) ×ˢ (singles R)).image (fun p => p.1 * p.2)
  have h2 := hf.mul hf (U := A) (fun u hu v hv =>
    mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩)
  have h3 := h2.mul hf (U := triples R) (by
    intro t ht w hw
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp ht
    exact mul_mem_triples hne hr (mem_product.mp hp).1 (mem_product.mp hp).2 hw)
  have hs : singles R ⊆ triples R := by
    intro t ht
    have ho : (1:L) ∈ singles R := mem_insert_self _ _
    simpa using mul_mem_triples hne hr ht ho ho
  simp only [show ∀ y : ℂ, 4*y^3 - 3*y = 4*(y*y*y) + (-3)*y by intro y; ring]
  exact (h3.scale 4).add ((hf.mono hs).scale (-3))

end Supported

namespace CosetExpansion
variable {N B : ℕ} [NeZero N] [NeZero B] {β γ x : L}

theorem paired_support (s : CosetExpansion B N β x) (σ : L →ₐ[ℚ] ℂ)
    (hb : β ^ B = 1) (hg : IsPrimitiveRoot γ (2*B))
    (pairs : ∀ i, ∃ j, (s.z j)⁻¹ ^ B = s.z i ^ B) (q c : ℂ) :
    ∃ R : Finset L, 2 * R.card ≤ Fintype.card s.ι ∧ (∀ z ∈ R, z ≠ 0) ∧
      Supported N (2*B) γ σ (singles R) (fun τ => q * σ (τ.val x) + c) := by
  obtain ⟨A,hA,ha⟩ := s.representatives pairs
  let R := A.image (fun i => s.z i ^ (2*B))
  refine ⟨R,(Nat.mul_le_mul_left 2 card_image_le).trans hA,?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have hn : s.z i ≠ 0 := fun e => by have h := s.root i; simp [e, NeZero.ne N] at h
    exact pow_ne_zero _ hn
  have hs (i) : s.z i ^ (2*B) ∈ singles R := by
    rcases ha i with h | ⟨j,hj,h⟩
    · rw [h]; exact mem_insert_self _ _
    have hm : s.z j ^ (2*B) ∈ R := mem_image.mpr ⟨j,hj,rfl⟩
    rcases h with h | h
    · rw [show s.z i ^ (2*B) = s.z j ^ (2*B) by rw [mul_comm, pow_mul, pow_mul,h]]
      exact mem_insert_of_mem (mem_union_left _ hm)
    · refine mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨_,hm,?_⟩))
      rw [mul_comm, pow_mul, pow_mul,h,inv_pow,inv_pow]
  have hfix (τ : fixingRoot γ) : τ.val β = β := by
    obtain ⟨j,_,hj⟩ := hg.eq_pow_of_pow_eq_one (show β ^ (2*B) = 1 by
      rw [mul_comm, pow_mul, hb, one_pow])
    rw [← hj, map_pow, show τ.val γ = γ from τ.property]
  have h : Supported N (2*B) γ σ (singles R) (fun τ => σ (τ.val x)) := by
    let a := fun o : Option s.ι => Option.elim o (σ s.a) (fun i => σ (s.c i))
    let z := fun o : Option s.ι => Option.elim o 1 s.z
    refine ⟨Option s.ι,inferInstance,a,z,?_,?_,?_⟩
    · rintro (_|i) <;> simp [z,s.root]
    · rintro (_|i)
      · simp [z,singles]
      · exact hs i
    · intro τ
      simp only [s.expansion, map_add, map_sum, map_mul, fixed_digit τ.val (hfix τ) s.constant,
        fun i => fixed_digit τ.val (hfix τ) (s.coeff i),Fintype.sum_option]
      simp [a,z]
  exact (h.scale q).add (Supported.const (mem_insert_self _ _) c)
