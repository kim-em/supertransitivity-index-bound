module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Parseval for the three independent changes of basis in the cyclic trace. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.Triangle
open Finset
open scoped ComplexConjugate Classical

variable {I J K X Y Z L : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- Columns are the coordinates of matrix units in the chosen orthonormal
basis of a bent Hom space. Only columns that occur in a triangle are needed. -/
def Columns (U : I → X → ℂ) : Prop :=
  ∀ x y, ∑ i, conj (U i x) * U i y = if x = y then 1 else 0

theorem Columns.product {U : I → X → ℂ} {V : J → Y → ℂ}
    (hu : Columns U) (hv : Columns V) :
    Columns (fun (i : I × J) (x : X × Y) => U i.1 x.1 * V i.2 x.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ i, conj (U i a) * U i c) * ∑ j, conj (V j b) * V j d := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by simp only [map_mul]; ring
    _ = _ := by
      rw [hu,hv]
      by_cases h : a = c <;> simp [h]

theorem Columns.reindex {U : I → X → ℂ} (hu : Columns U)
    (e : L → X) (he : Function.Injective e) : Columns (fun i k => U i (e k)) := by
  intro a b
  rw [hu (e a) (e b)]; simp [he.eq_iff]

theorem Columns.parseval [Fintype X] {U : I → X → ℂ}
    (hu : Columns U) (c : X → ℂ) :
    ∑ i, ‖∑ x, c x * U i x‖^2 = ∑ x, ‖c x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul',map_sum,map_mul]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ y, (conj (c y)*c x) * ∑ i, conj (U i y)*U i x := by
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by unfold Columns at hu; simp [hu]

/-- A normalized matrix unit from the first object to the second. -/
abbrev UnitIndex (a b : Z → ℕ) := Σ z, Fin (a z) × Fin (b z)

/-- Three matching matrix units share a block and one index at each vertex. -/
abbrev Cycle (a b c : Z → ℕ) := Σ z, Fin (a z) × Fin (b z) × Fin (c z)

def edges {a b c : Z → ℕ} (x : Cycle a b c) :
    UnitIndex a b × UnitIndex b c × UnitIndex c a :=
  (⟨x.1,x.2.1,x.2.2.1⟩,⟨x.1,x.2.2.1,x.2.2.2⟩,⟨x.1,x.2.2.2,x.2.1⟩)

theorem edges_injective {a b c : Z → ℕ} : Function.Injective (edges (a := a) (b := b) (c := c)) := by
  rintro ⟨z,i,j,k⟩ ⟨w,r,s,t⟩ h
  have e : z = w := congrArg (fun x => x.1.1) h
  subst w
  simp [edges] at h
  obtain ⟨⟨rfl,rfl⟩,⟨_,rfl⟩,_⟩ := h
  rfl

variable [Fintype Z] {a b c : Z → ℕ}

/-- The weighted trace of a product of three normalized block matrices. -/
def trace (d : Z → ℝ) (U : I → UnitIndex a b → ℂ)
    (V : J → UnitIndex b c → ℂ) (W : K → UnitIndex c a → ℂ) (i : I × J × K) : ℂ :=
  ∑ x : Cycle a b c, ((d x.1 / (Real.sqrt (d x.1))^3 : ℝ) : ℂ) *
    (U i.1 (edges x).1 * (V i.2.1 (edges x).2.1 * W i.2.2 (edges x).2.2))

theorem trace_sum (d : Z → ℝ) (hd : ∀ z, 0 < d z)
    {U : I → UnitIndex a b → ℂ} {V : J → UnitIndex b c → ℂ}
    {W : K → UnitIndex c a → ℂ} (hu : Columns U) (hv : Columns V) (hw : Columns W) :
    ∑ i, ‖trace d U V W i‖^2 = ∑ z, (a z : ℝ) * b z * c z / d z := by
  have h := (hu.product (hv.product hw)).reindex (edges (a := a) (b := b) (c := c)) edges_injective
  unfold trace
  rw [h.parseval (fun x => ((d x.1 / (Real.sqrt (d x.1))^3 : ℝ) : ℂ)),Fintype.sum_sigma]
  refine sum_congr rfl fun z _ => ?_
  have hp := hd z
  have he : (d z / Real.sqrt (d z)^3)^2 = 1 / d z := by
    rw [div_pow,← pow_mul,mul_comm 3, pow_mul,Real.sq_sqrt hp.le]
    field_simp
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,he]
  simp
  ring
