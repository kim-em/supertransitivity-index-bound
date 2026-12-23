module
public import SpectralBounds.Indicators.Perron
public import TauCeti.CategoryTheory.Monoidal.Center.Pivotal
import Mathlib.Tactic.FieldSimp

/-! The masses on the twists of the Drinfeld center. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Spectral Finset IntermediateField Real
open CategoryTheory TauCeti CategoryTheory.Center
attribute [local instance] Abelian.hasFiniteBiproducts
variable {I : ℝ} {m k : ℕ} {G : Generator I}

instance Generator.centerSemisimple (G : Generator I) :
    IsFiniteSemisimpleCategory (Center G.V) :=
  isFiniteSemisimpleCategory_of_charZero ℂ

noncomputable instance Generator.centerFinite (G : Generator I) :
    Fintype (SimpleClasses (Center G.V)) :=
  @Fintype.ofFinite _ (finite_simpleClasses_of_charZero ℂ)

theorem Generator.global_pos (G : Generator I) : 0 < frobeniusPerronGlobalDim ℂ G.V :=
  lt_of_lt_of_le zero_lt_one (one_le_frobeniusPerronGlobalDim ℂ)

/-- Twist eigenvalues on the simple classes of the actual Drinfeld center. -/
def Generator.twist (G : Generator I) (z : SimpleClasses (Center G.V)) : ℂ :=
  endAlgEquivOfSimple ℂ z.repr
    (CategoryTheory.End.of ((balancedOfBraidedPivotal (Center G.V)).twist.hom.app z.repr))

/-- The finite-order input of the indicator theorem. -/
def CenterData (G : Generator I) (m : ℕ) : Prop := ∀ z, G.twist z ^ m = 1

namespace CenterData

theorem induction_dim (G : Generator I) (x : SimpleClasses G.V) :
    ∑ z : SimpleClasses (Center G.V), (simpleMultiplicities z.repr.1 x : ℝ) *
      frobeniusPerronDim ℂ z.repr.1 = frobeniusPerronGlobalDim ℂ G.V * G.d x := by
  rw [Generator.d,← frobeniusPerronDim_inductionCenterObj ℂ x.repr,
    frobeniusPerronDim_eq_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [simpleMultiplicities_inductionCenterObj_apply,SimpleClasses.classOf_repr,
    ← (forget G.V).frobeniusPerronDim_obj (k := ℂ) z.repr,forget_obj]

def weight (G : Generator I) (z : SimpleClasses (Center G.V)) : ℝ :=
  simpleMultiplicities z.repr.1 G.X * frobeniusPerronDim ℂ z.repr.1 /
    frobeniusPerronGlobalDim ℂ G.V

theorem nonneg (G : Generator I) (z : SimpleClasses (Center G.V)) : 0 ≤ weight G z :=
  div_nonneg (mul_nonneg (by positivity) (frobeniusPerronDim_nonneg ℂ _)) G.global_pos.le

theorem total (G : Generator I) : ∑ z, weight G z = I-1 := by
  unfold weight
  rw [← sum_div,induction_dim,mul_div_cancel_left₀ _ G.global_pos.ne',Generator.d,G.dim]

theorem field (G : Generator I) (z : SimpleClasses (Center G.V)) :
    (weight G z : ℂ) ∈ ℚ⟮(I:ℂ)⟯ := by
  let K := ℚ⟮(I:ℂ)⟯
  rw [weight,frobeniusPerronGlobalDim_def,frobeniusPerronDim_eq_sum ℂ z.repr.1]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_pow,Complex.ofReal_natCast]
  exact K.div_mem (K.mul_mem (K.natCast_mem _) (K.sum_mem fun v _ =>
    K.mul_mem (K.natCast_mem _) (G.complex_dim v)))
    (K.sum_mem fun v _ => K.pow_mem (G.complex_dim v) 2)

def moment (G : Generator I) (j : ℕ) := ∑ z, (weight G z : ℂ) * G.twist z ^ j

def twists (C : CenterData G m) (h : ∀ j, 1 ≤ j → j ≤ k →
    CenterData.moment G j = if j = 1 then 0 else 1) (hk : 1 ≤ k) : TwistData (SimpleClasses (Center G.V)) m k (I-1) where
  θ := G.twist
  root := C
  w := weight G
  pos := nonneg G
  total := total G
  first := by simpa [moment] using h 1 le_rfl hk
  higher j hj ht := by simpa [moment,show j ≠ 1 by omega] using h j (by omega) ht

end CenterData

theorem FiniteDepth.of_center {u : ℝ}
    {J H : Type} [Fintype J] [Nonempty J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Triple J H} {B : Strands T k u} {Γ : DimensionGraph J (2*cosh u)}
    (M : Model B Γ) (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    (classification : 29 ≤ k → 21/4 ≤ I)
    {c : ℕ} [NeZero c] [NeZero m]
    (K : IntermediateField ℚ ℂ) [IsCyclotomicExtension {c} ℚ K] (hi : (I : ℂ) ∈ K)
    (C : CenterData G m)
    (h : ∀ j, 1 ≤ j → j ≤ k → CenterData.moment G j = if j = 1 then 0 else 1) :
    FiniteDepth I k where
  classification := classification
  data hk := (FiniteDepth.of_twists (c := c) M hu eq classification K hi
    (C.twists h (by omega : 1 ≤ k)) (CenterData.field G)).data hk
