module
import Mathlib.Analysis.Complex.Polynomial.Basic
public import SpectralBounds.Tower.Shading
import Mathlib.Tactic.Ring

/-! Reassociation, duality and the two recurrences for strand entries. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Finset Real
open scoped Classical InnerProductSpace
open CategoryTheory MonoidalCategory TauCeti
local instance {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] :
    InnerProductSpace ℝ Y := InnerProductSpace.complexToReal

variable {ι : Type}
variable {T : Triangle.Cups ι} {s : ℕ} {u : ℝ} {B : Strands T.triple s u}
  {G : DimensionGraph ι (2*cosh u)} {C : Colouring G} {W : WordGraph T G s}

namespace Triangle.Cups
variable (T : Cups ι)

theorem involution (x : SimpleClasses T.S.C) : x.dual.dual = x := by
  rw [SimpleClasses.eq_iff_nonempty_iso]
  exact ⟨SimpleClasses.dualReprIso x.dual ≪≫ (SimpleClasses.dualReprIso x).rightAdjointMate.symm ≪≫
    (pivotalIsoApp x.repr).symm⟩

def dual : ι ≃ ι :=
  T.S.label.trans ((Function.Involutive.toPerm _ T.involution).trans T.S.label.symm)

theorem transpose (i x y : ι) : T.triple.N (T.dual i) y x = T.triple.N i x y := by
  have entry (a b c : ι) : T.triple.N b a c =
      (fusionCoeff ℂ (T.S.label a) (T.S.label b) (T.S.label c) : ℝ) := by
    rw [fusionCoeff_eq_simpleMultiplicities_rightDual_tensor]
    rfl
  have h : T.S.label (T.dual i) = (T.S.label i).dual := T.S.label.apply_symm_apply _
  rw [entry,entry,h,fusionCoeff_dual_right]

theorem positive (i x y : ι) : 0 ≤ T.triple.N i x y := Nat.cast_nonneg _

def support (x y : ι) : Finset ι :=
  (simpleMultiplicities (T.S.left x ⊗ T.S.obj y)).support.map T.S.label.symm.toEmbedding

theorem off (x y z : ι) (h : z ∉ T.support x y) : T.triple.N z x y = 0 := by
  change (T.S.N x y z : ℝ) = 0
  rw [Nat.cast_eq_zero]
  exact Finsupp.notMem_support_iff.mp fun hz =>
    h (mem_map.mpr ⟨T.S.label z,hz,T.S.label.symm_apply_apply _⟩)

theorem coeff (i x y : ι) :
    T.triple.N i x y = T.S.mult (T.S.obj x ⊗ T.S.obj i) y := by
  have h := (fusionCoeff_eq_simpleMultiplicities_rightDual_tensor ℂ
    (T.S.label x) (T.S.label i) (T.S.label y)).symm.trans
      (fusionCoeff_eq_simpleMultiplicities ℂ _ _ _)
  exact congrArg (Nat.cast : ℕ → ℝ) h

theorem dual_dim (i : ι) : T.triple.d (T.dual i) = T.triple.d i := by
  change T.S.d _ = T.S.d _
  apply Complex.ofReal_injective
  rw [← T.S.size,← T.S.size,leftTrace_id]
  have h : T.S.label (T.dual i) = (T.S.label i).dual := T.S.label.apply_symm_apply _
  unfold Triangle.Words.obj
  rw [h,leftDim_congr (SimpleClasses.dualReprIso _),leftDim_rightDual,T.S.balance,rightTrace_id]

end Triangle.Cups

open TauCeti.SplitK0

namespace RootPair
variable (W : RootPair T)

theorem product (scalar : ∀ (b : Bool) (f : W.seed b ⟶ W.seed b), ∃ c : ℂ, c • 𝟙 _ = f)
    (x i : ι) :
    T.S.scalar (leftTrace (𝟙 (T.S.obj x ⊗ T.S.obj i))) =
      (↑(T.triple.d i * T.triple.d x * (if W.target x = W.source i then 1 else 0)) : ℂ) := by
  rw [← id_tensorHom_id,leftTrace_tensorHom,leftTrace_id,
    W.close scalar (x := x) (b := W.target x) (by rw [W.end_colour,ite_eq_left rfl]),
    MonoidalLinear.smul_whiskerRight,W.colour]
  by_cases h : W.target x = W.source i
  · simp only [h,↓reduceIte,Category.id_comp,Category.comp_id,Linear.smul_comp,
      Linear.comp_smul,Iso.inv_hom_id,leftTrace_smul,map_smul,T.S.size,smul_eq_mul,
      mul_one,Complex.ofReal_mul]
    rw [mul_comm]
    rfl
  · simp [h]

end RootPair

namespace WordGraph
variable (W : WordGraph T G s)

theorem total (i x : ι) : HasSum (fun y => T.triple.N i x y * T.triple.d y)
    (T.triple.d i * T.triple.d x * W.colouring.mask (W.source i) x) := by
  simp_rw [T.coeff]
  have h := (WordGraph.dimension_sum T (T.S.obj x ⊗ T.S.obj i)).trans (W.product W.root_scalar x i)
  erw [← Complex.ofReal_injective h]
  apply hasSum_sum_of_ne_finset_zero
  intro y hn
  rw [not_ne_iff.mp (mt (T.S.mem _ _).mpr hn),Nat.cast_zero,zero_mul]

theorem zero_entry (b : Bool) (x y : ι) :
    W.strands.entry b 0 x y = W.colouring.mask b x * (if x = y then 1 else 0) := by
  have h := W.root_action x b
  rw [← of_mul_of,of_eq_sum (W.strand b 0),Finsupp.sum,Finset.mul_sum] at h
  have e := congrArg (fun z => (simpleBasis T.S.C).repr z (T.S.label y)) h
  simp only [mul_smul_comm,of_mul_of,map_sum,map_nsmul,simpleBasis_repr_of,sum_apply,
    smul_apply,Finsupp.mapRange_apply] at e
  simp only [nsmul_eq_mul] at e
  rw [Strands.entry,show W.strands.S b 0 = T.S.support (W.strand b 0) from rfl,
    Triangle.Words.support,sum_map]
  simp only [T.coeff]
  have t (a : SimpleClasses T.S.C) : W.strands.m b 0 (T.S.label.symm a) =
      simpleMultiplicities (W.strand b 0) a := by
    change simpleMultiplicities _ (T.S.label (T.S.label.symm a)) = _
    rw [Equiv.apply_symm_apply]
  simp only [Equiv.toEmbedding_apply,t,Triangle.Words.obj,Triangle.Words.mult,
    Equiv.apply_symm_apply]
  split_ifs at e ⊢ <;>
    simp_all only [Colouring.mask,WordGraph.colouring,Triangle.Words.obj,map_zero,simpleBasis_repr_of,
      Finsupp.mapRange_apply,simpleMultiplicities_simple,SimpleClasses.classOf_repr,
      Finsupp.single_apply,zero_apply,Equiv.apply_eq_iff_eq,@eq_comm _ y,↓reduceIte,one_mul,zero_mul] <;>
    exact_mod_cast e

theorem row (i x : ι) (s : Finset ι) :
    ∑ y ∈ s, T.triple.N i x y * T.triple.d y ≤ T.triple.d i * T.triple.d x * W.colouring.mask (W.source i) x := by
  rw [← (W.total i x).tsum_eq]
  exact (W.total i x).summable.sum_le_tsum s fun y _ => mul_nonneg (T.positive _ _ _) (W.strands.dim _).le

theorem schur (i : ι) : Schur (T.triple.N i) T.triple.d (T.triple.d i) (W.colouring.mask (W.source i))
    (W.colouring.mask (W.source (T.dual i))) where
  pos := W.strands.dim
  nonneg := T.positive i
  row := W.row i
  col y s := by simpa only [T.transpose,T.dual_dim] using W.row (T.dual i) y s

theorem restrict (b : Bool) (j : ℕ) (x y : ι) :
    W.strands.entry b j x y = ∑ z ∈ T.support x y, W.strands.m b j z * T.triple.N z x y := by
  unfold Strands.entry
  apply sum_congr_of_eq_on_inter
  · intro z _ hz
    rw [T.off _ _ _ hz,mul_zero]
  · intro z _ hz
    rw [W.strands.mem,not_lt,Nat.le_zero] at hz
    simp [hz]
  · intros; rfl

theorem assoc (i x y : ι) : ∑ k, T.triple.N i x (G.target y k) =
    ∑ z ∈ T.support x y, W.strands.edge i z * T.triple.N z x y := by
  have h := W.edges y
  have e := congrArg (fun a => (of (T.S.left x) : SplitK0 T.S.C) * a) h
  rw [← mul_assoc,of_mul_of,of_mul_of,mul_sum] at e
  have t := congrArg (fun a => (simpleBasis T.S.C).repr a (T.S.label i)) e
  simp only [of_mul_of,map_sum,simpleBasis_repr_of,sum_apply,Finsupp.mapRange_apply] at t
  have v := W.tensor (T.S.left x ⊗ T.S.obj y) i
  refine Eq.trans ?_ (v.symm.trans ?_)
  · unfold Triangle.Words.mult
    change (∑ k, (T.S.N x (G.target y k) i : ℝ)) = _
    unfold Triangle.Strips.N Triangle.Words.mult
    exact_mod_cast t.symm
  · rw [Triangle.Cups.support,sum_map]
    apply sum_congr rfl
    intro a _
    rw [W.strands.symm]
    change _ = (G.multiplicity (T.S.label.symm a) i : ℝ) *
      simpleMultiplicities (T.S.left x ⊗ T.S.obj y) (T.S.label (T.S.label.symm a))
    rw [Equiv.apply_symm_apply,mul_comm]

theorem right (b : Bool) (j : ℕ) (x y : ι) :
    W.strands.entry b (j+2) x y + W.strands.entry b j x y =
      ∑ k, W.strands.entry b (j+1) x (G.target y k) := by
  rw [restrict (W := W) b (j+2),restrict (W := W) b j,← sum_add_distrib]
  simp only [Strands.entry]
  rw [sum_comm (s := univ)]
  simp only [← mul_sum,assoc (W := W)]
  simp only [mul_sum]
  rw [sum_comm (s := W.strands.S b (j+1))]
  refine sum_congr rfl fun z _ => ?_
  have h : ∑ i ∈ W.strands.S b (j+1), (W.strands.m b (j+1) i : ℝ) * W.strands.edge i z =
      (W.strands.m b (j+2) z : ℝ) + W.strands.m b j z := by
    exact_mod_cast W.strands.step b (j+1) (by omega) z
  rw [← add_mul,← h,sum_mul]
  simp only [mul_assoc]

theorem right_one (b : Bool) (x y : ι) :
    W.strands.entry b 1 x y = ∑ k, W.strands.entry b 0 x (G.target y k) := by
  rw [restrict (W := W) b 1]
  simp only [Strands.entry]
  rw [sum_comm (s := univ)]
  simp only [← mul_sum,assoc (W := W)]
  simp only [mul_sum]
  rw [sum_comm (s := W.strands.S b 0)]
  refine sum_congr rfl fun z _ => ?_
  have h : ∑ i ∈ W.strands.S b 0, (W.strands.m b 0 i : ℝ) * W.strands.edge i z =
      W.strands.m b 1 z := by exact_mod_cast W.first b z
  rw [← h,sum_mul]
  simp only [mul_assoc]

theorem commute (b : Bool) (j : ℕ) (x y : ι) :
    ∑ k, W.strands.entry b j x (G.target y k) =
      ∑ i, W.strands.entry (!b) j (G.target x i) y := by
  have start (x y : ι) : ∑ k, W.strands.entry b 0 x (G.target y k) =
      ∑ i, W.strands.entry (!b) 0 (G.target x i) y := by
    have h (i) : W.colouring.mask (!b) (G.target x i) = W.colouring.mask b x := by
      simp [Colouring.mask,W.colouring.edge]
    simp only [W.zero_entry,h,← mul_sum]
    have t := W.reversal.symm y x
    unfold DimensionGraph.multiplicity at t
    simp only [eq_comm (a := x),sum_boole,t]
  induction j using Nat.twoStepInduction generalizing y with
  | zero => exact start x y
  | one =>
    simp only [W.right_one,start]
    rw [sum_comm]
  | more j ih ik =>
    simp only [eq_sub_of_add_eq (right (W := W) _ _ _ _),sum_sub_distrib]
    rw [ih,sum_comm (s := univ) (t := univ) (f := fun i k =>
      W.strands.entry (!b) (j+1) (G.target x i) (G.target y k))]
    simp only [ik]

theorem generator (b : Bool) (x y : ι) :
    W.strands.entry b 1 x y = W.colouring.mask b x * ∑ i, if G.target x i = y then 1 else 0 := by
  rw [W.right_one,W.commute]
  have h (i) : W.colouring.mask (!b) (G.target x i) = W.colouring.mask b x := by simp [Colouring.mask,W.colouring.edge]
  simp only [W.zero_entry,h,mul_sum]

theorem regular : Regular W.strands W.colouring where
  schur i := ⟨_,_,W.schur i⟩
  zero := W.zero_entry
  one := W.generator
  step b j x y := (W.right b j x y).trans (W.commute b (j+1) x y)

end WordGraph

def WordGraph.model (W : WordGraph T G s) : Model W.strands G :=
  W.regular.model W.reversal
