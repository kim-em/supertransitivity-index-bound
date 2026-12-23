module
public import SpectralBounds.SubfactorTheorems
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.CategoryTheory.Semisimple.Rigid
public import SpectralBounds.Positivity.MatrixRows
public import SpectralBounds.Positivity.Triple
public import SpectralBounds.Spectrum.ClassState
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Tactic.Ring

/-! From the matrix entries of the bent cups to the three-matrix kernel. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.Triangle
open scoped InnerProductSpace TensorProduct
open Real Finset
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

/-- The real tensor representing a complex rank-one operator. -/
def projector (x : H) : H ⊗[ℝ] H :=
  ((√2)⁻¹ • x) ⊗ₜ[ℝ] x + ((√2)⁻¹ • (Complex.I • x)) ⊗ₜ[ℝ] (Complex.I • x)

theorem projector_inner (x y : H) :
    ⟪projector x,projector y⟫_ℝ = ‖⟪x,y⟫_ℂ‖^2 := by
  simp only [projector,inner_add_left,inner_add_right,TensorProduct.inner_tmul,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,inv_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he (a b : H) : ⟪a,b⟫_ℝ = (⟪a,b⟫_ℂ).re := rfl
  simp [he,inner_smul_left,inner_smul_right,Complex.sq_norm,Complex.normSq_apply]
  ring

/-- A bent orthonormal basis gives Parseval columns when evaluated on
the normalized matrix units of any collection of simple blocks. -/
theorem Columns.of_basis {I X : Type*} [Fintype I]
    (b : OrthonormalBasis I ℂ H) {e : X → H} (he : Orthonormal ℂ e) :
    Columns (fun i x => ⟪e x,b i⟫_ℂ) := by
  classical
  intro x y
  simp only [inner_conj_symm]
  simp_rw [mul_comm (⟪b _,e x⟫_ℂ)]
  rw [b.sum_inner_mul_inner,orthonormal_iff_ite.mp he]
  by_cases h : x = y
  · subst y; simp
  · simp [h,Ne.symm h]

variable {R T : Type} [Fintype R] [Fintype T]

def gramVector (v : R → H) : H ⊗[ℝ] H :=
  (√2)⁻¹ • ∑ i, projector (v i)

theorem gramVector_inner (v : R → H) (w : T → H) :
    ⟪gramVector v,gramVector w⟫_ℝ =
      (∑ i : R × T, ‖⟪v i.1,w i.2⟫_ℂ‖^2)/2 := by
  have scalar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
      ⟪(√2)⁻¹ • x,(√2)⁻¹ • y⟫_ℝ = ⟪x,y⟫_ℝ / 2 := by
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,inv_pow,sq_sqrt (by norm_num)]
    ring
  unfold gramVector
  refine (scalar (∑ i, projector (v i)) (∑ j, projector (w j))).trans ?_
  rw [Fintype.sum_prod_type,sum_inner]
  simp only [inner_sum,projector_inner]

open scoped Classical
variable {ι : Type} {S : Strips ι} {a b c x y z : ι}
namespace Leg
open scoped ComplexConjugate

theorem Basis.columns {L : Leg S a b} {M : Leg S x y} (B : L.Basis M) (s : Finset ι) :
    Columns (fun i => coord s S.d (L.matrix M i)) := by
  let e : UnitIndex (part (S.N a x) s) (part (S.N b y) s) → UnitIndex (S.N a x) (S.N b y) :=
    fun i => ⟨i.1.val,i.2⟩
  have hi : Function.Injective e := by
    rintro ⟨⟨p,hp⟩,i,j⟩ ⟨⟨r,hr⟩,u,v⟩ h
    have t : p = r := congrArg Sigma.fst h
    subst r
    simp [e] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  suffices h : Columns (fun k (i : UnitIndex (S.N a x) (S.N b y)) =>
      (√(S.d i.1) : ℂ) * L.matrix M k i.1 i.2.1 i.2.2) from h.reindex e hi
  intro i j
  have t := congrArg (fun m : Mat (S.N a x) (S.N b y) => m j.1 j.2.1 j.2.2) (B.expand i)
  simp only [Finset.sum_apply,Matrix.sum_apply,Pi.smul_apply,Matrix.smul_apply,
    smul_eq_mul,singleBlock] at t
  have hp : (√(S.d i.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (S.pos _)).ne'
  apply mul_left_cancel₀ hp
  rw [mul_sum]
  have sqr : (√(S.d i.1) : ℂ)^2 = (S.d i.1 : ℂ) := by
    rw [← Complex.ofReal_pow,sq_sqrt (S.pos _).le]
  refine Eq.trans (b := (∑ k, ((S.d i.1 : ℂ) * conj (L.matrix M k i.1 i.2.1 i.2.2)) *
      L.matrix M k j.1 j.2.1 j.2.2) * (√(S.d j.1) : ℂ)) ?_ ?_
  · rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul,Complex.conj_ofReal,← sqr]
    ring
  · rw [t]
    by_cases h : i = j
    · subst j; simp
    · simp [h,Ne.symm h]

variable (L : Leg S a b) (M : Leg S b c) (N : Leg S c a)
    (U : Leg S x y) (V : Leg S y z) (W : Leg S z x)

abbrev Slots := L.Slot × M.Slot × N.Slot

def vector (i : L.Slots M N) : RowSpace ι :=
  S.state (S.stack (S.stack (L.row i.1.1 i.1.2) (M.row i.2.1.1 i.2.1.2))
    (N.row i.2.2.1 i.2.2.2))

def matching : (L.Match U × M.Match V × N.Match W) ↪ (L.Slots M N × U.Slots V W) where
  toFun i := (( (L.split U i.1).1,(M.split V i.2.1).1,(N.split W i.2.2).1),
    ( (L.split U i.1).2,(M.split V i.2.1).2,(N.split W i.2.2).2))
  inj' := by
    intro i j h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (L.injective U (Prod.ext h.1.1 h.2.1))
      (Prod.ext (M.injective V (Prod.ext h.1.2.1 h.2.2.1))
        (N.injective W (Prod.ext h.1.2.2 h.2.2.2)))

theorem off (i : L.Slots M N × U.Slots V W) (hi : i ∉ Set.range (L.matching M N U V W)) :
    ⟪L.vector M N i.1,U.vector V W i.2⟫_ℂ = 0 := by
  rcases i with ⟨⟨⟨p,l⟩,⟨q,m⟩,⟨r,n⟩⟩,⟨s,u⟩,⟨t,v⟩,⟨f,w⟩⟩
  apply S.orth
  simp only [List.cons_append,List.nil_append]
  rintro ⟨rfl,rfl,rfl,_⟩
  exact hi ⟨(⟨p,l,u⟩,⟨q,m,v⟩,⟨r,n,w⟩),rfl⟩

theorem kernel (A : L.Basis U) (B : M.Basis V) (C : N.Basis W) (s : Finset ι)
    (cover : ∀ t ∉ s, S.N a x t = 0) :
    ⟪gramVector (L.vector M N),gramVector (U.vector V W)⟫_ℝ =
      ∑ t ∈ s, (S.N a x t : ℝ) * S.N b y t * S.N c z t / (2*S.d t) := by
  have h := Fintype.sum_of_injective (L.matching M N U V W) (L.matching M N U V W).injective
    (fun i => ‖trace (fun z : ↥s => S.d z) (fun j => coord s S.d (L.matrix U j))
      (fun j => coord s S.d (M.matrix V j)) (fun j => coord s S.d (N.matrix W j)) i‖^2)
    (fun i => ‖⟪L.vector M N i.1,U.vector V W i.2⟫_ℂ‖^2)
    (fun i hi => by simp [L.off M N U V W i hi]) (fun i => by
      rw [← cyclic S.d S.pos s cover]
      exact (congrArg (fun s : ℂ => ‖s‖^2) (S.triangle (L.row i.1.1 i.1.2.1) (U.row i.1.1 i.1.2.2)
        (M.row i.2.1.1 i.2.1.2.1) (V.row i.2.1.1 i.2.1.2.2)
        (N.row i.2.2.1 i.2.2.2.1) (W.row i.2.2.1 i.2.2.2.2))).symm)
  rw [gramVector_inner,← h,trace_sum (fun t : ↥s => S.d t) (fun t => S.pos t) (A.columns s) (B.columns s)
    (C.columns s),sum_div,sum_subtype s (fun _ => Iff.rfl)]
  exact sum_congr rfl fun _ _ => by ring

end Leg

open CategoryTheory MonoidalCategory TauCeti

namespace Cups
variable (C : Cups ι)

def A (i : ℕ) : ι →₀ ℝ :=
  let m := simpleMultiplicities (tensorPow C.U i)
  { support := m.support.map C.S.label.symm.toEmbedding
    toFun := fun a => m (C.S.label a)
    mem_support_toFun := by
      intro a
      simp only [mem_map,Equiv.toEmbedding_apply,Equiv.symm_apply_eq,Finsupp.mem_support_iff,
        Nat.cast_ne_zero]
      simp }

theorem nonneg (i : ℕ) (a : ι) : 0 ≤ C.A i a := Nat.cast_nonneg _

open TauCeti.SplitK0
theorem power (i : ℕ) : (of C.U : SplitK0 C.S.C)^i = of (tensorPow C.U i) := by
  induction i with
  | zero => rw [pow_zero,one_def,tensorPow_zero]
  | succ i ih => rw [pow_succ',ih,of_mul_of,tensorPow_succ]

theorem dual_power (i : ℕ) :
    SplitK0.dual ((of C.U : SplitK0 C.S.C)^i) = (of C.U)^i := by
  induction i with
  | zero => rw [pow_zero,dual_one]
  | succ i ih =>
    rw [pow_succ,dual_mul,ih,dual_of,of_congr C.selfDual,← pow_succ',← pow_succ]

theorem reciprocity (i j : ℕ) (z : ι) :
    pair (C.A i) (C.A j) (fun a b => C.S.N a b z) = C.A (i+j) z := by
  have h : SplitK0.dual (of (tensorPow C.U i) : SplitK0 C.S.C) * of (tensorPow C.U j) =
      of (tensorPow C.U (i+j)) := by
    rw [← C.power,← C.power,← C.power,C.dual_power,pow_add]
  rw [of_eq_sum (tensorPow C.U i),of_eq_sum (tensorPow C.U j)] at h
  have t := congrArg (fun x => (simpleBasis C.S.C).repr x (C.S.label z)) h
  simp only [Finsupp.sum,map_sum,map_nsmul,dual_of] at t
  rw [Finset.sum_mul] at t
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,of_mul_of,map_sum,map_nsmul,
    simpleBasis_repr_of,sum_apply,smul_apply,Finsupp.mapRange_apply] at t
  simp only [nsmul_eq_mul,← mul_assoc] at t
  unfold pair
  have supp (k : ℕ) : (C.A k).support =
      (simpleMultiplicities (tensorPow C.U k)).support.map C.S.label.symm.toEmbedding := rfl
  rw [supp,supp,sum_map]
  have v := congrArg (Int.cast : ℤ → ℝ) t
  push_cast at v
  refine Eq.trans ?_ v
  apply sum_congr rfl
  intro a _
  rw [sum_map]
  apply sum_congr rfl
  intro b _
  have entry (k : ℕ) (x : ι) : C.A k x =
      (simpleMultiplicities (tensorPow C.U k) (C.S.label x) : ℝ) := rfl
  simp only [entry,Strips.N,Words.left,Words.obj,Words.mult,Equiv.toEmbedding_apply,
    Equiv.apply_symm_apply]
  rw [mul_comm (↑(simpleMultiplicities (tensorPow C.U i) a) : ℝ)]
  exact congrArg (fun x : SimpleClasses C.S.C =>
    (simpleMultiplicities (tensorPow C.U j) b : ℝ) * simpleMultiplicities (tensorPow C.U i) a *
      simpleMultiplicities (x.reprᘁ ⊗ b.repr) (C.S.label z)) (C.S.label.apply_symm_apply a)

theorem cover {i j : ℕ} {a b : ι} (ha : a ∈ (C.A i).support) (hb : b ∈ (C.A j).support)
    (z : ι) (hz : z ∉ (C.A (i+j)).support) : C.S.N a b z = 0 := by
  have t := C.reciprocity i j z
  rw [Finsupp.notMem_support_iff.mp hz,pair] at t
  have p (x y) : 0 ≤ C.A i x * C.A j y * (C.S.N x y z : ℝ) :=
    mul_nonneg (mul_nonneg (C.nonneg _ _) (C.nonneg _ _)) (by positivity)
  have u := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg (fun y _ => p x y))).mp t a ha
  have r := (sum_eq_zero_iff_of_nonneg (fun y _ => p a y)).mp u b hb
  exact_mod_cast (mul_eq_zero.mp r).resolve_left
    (mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb))

def triple : Triple ι (RowSpace ι ⊗[ℝ] RowSpace ι) where
  N z a b := C.S.N a b z
  A := C.A
  S k := (C.A k).support
  d := C.S.d
  Q a b c := gramVector ((C.S.leg a b).vector (C.S.leg b c) (C.S.leg c a))
  gram _ _ a ha x hx b y c z :=
    Leg.kernel _ _ _ _ _ _ (C.S.rotation a b x y).basis (C.S.rotation b c y z).basis (C.S.rotation c a z x).basis _ (C.cover ha hx)
  reciprocity i j z _ := C.reciprocity i j z

def levels (exhaust : ∀ a, ∃ i, a ∈ (C.A i).support) : C.triple.Levels where
  L a := (exhaust a).choose
  mem a := (exhaust a).choose_spec
  support a b z h := by
    by_contra hz
    apply h
    change (C.S.N a b z : ℝ) = 0
    rw [C.cover (exhaust a).choose_spec (exhaust b).choose_spec z hz,Nat.cast_zero]

end Cups
end SpectralBounds.Spectral.Triangle
