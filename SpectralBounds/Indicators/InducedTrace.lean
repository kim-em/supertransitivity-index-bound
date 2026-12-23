module
public import SpectralBounds.Indicators.GeneratorDim
public import SpectralBounds.Indicators.CenterWeights
import TauCeti.CategoryTheory.Monoidal.Center.Simple
import Mathlib.Tactic.FieldSimp

/-! Compute the trace of powers of the central twist on the induction
of the generating simple. The trace is taken before forgetting. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open CategoryTheory CategoryTheory.Limits TauCeti MonoidalCategory Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C]

def traceInvariant (a : ∀ X : C, X ⟶ X)
    (h : ∀ {X Y : C} (f : X ⟶ Y), a X ≫ f = f ≫ a Y) :
    SplitK0.AdditiveInvariant C (𝟙_ C ⟶ 𝟙_ C) where
  obj X := leftTrace (a X)
  map_iso X Y e := by
    calc
      _ = leftTrace (e.hom ≫ a Y ≫ e.inv) := by rw [← Category.assoc,← h]; simp
      _ = _ := by rw [leftTrace_comm]; simp
  map_biprod X Y := by
    have e : a (X ⊞ Y) =
        (biprod.fst ≫ a X ≫ biprod.inl) + (biprod.snd ≫ a Y ≫ biprod.inr) := by
      rw [h biprod.inl,h biprod.inr,← Category.assoc,← Category.assoc,← Preadditive.add_comp,
        biprod.total,Category.id_comp]
    rw [e,leftTrace_add,leftTrace_comm biprod.fst,leftTrace_comm biprod.snd]
    simp

variable [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)]

theorem traceExpansion (a : ∀ X : C, X ⟶ X)
    (h : ∀ {X Y : C} (f : X ⟶ Y), a X ≫ f = f ≫ a Y) (X : C) :
    leftTrace (a X) = ∑ i : SimpleClasses C, simpleMultiplicities X i • leftTrace (a i.repr) := by
  have e := congrArg (SplitK0.lift (traceInvariant a h)) (SplitK0.of_eq_sum X)
  rw [map_finsuppSum,Finsupp.sum_fintype _ _ (by simp)] at e
  simp only [map_nsmul,SplitK0.lift_of] at e
  exact e

end

namespace Generator
open CategoryTheory.Center
variable {I : ℝ} (G : Generator I)

def power (X : Center G.V) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | j+1 => power X j ≫ (balancedOfBraidedPivotal (Center G.V)).twist.hom.app X

theorem power_natural (j : ℕ) {X Y : Center G.V} (f : X ⟶ Y) :
    G.power X j ≫ f = f ≫ G.power Y j := by
  induction j with
  | zero => simp [power]
  | succ j ih =>
    have h : (balancedOfBraidedPivotal (Center G.V)).twist.hom.app X ≫ f =
        f ≫ (balancedOfBraidedPivotal (Center G.V)).twist.hom.app Y :=
      ((balancedOfBraidedPivotal (Center G.V)).twist.hom.naturality f).symm
    rw [power,power,Category.assoc,h,← Category.assoc,ih,Category.assoc]

theorem power_scalar (z : SimpleClasses (Center G.V)) (j : ℕ) :
    G.power z.repr j = G.twist z ^ j • 𝟙 z.repr := by
  induction j with
  | zero => simp [power]
  | succ j ih =>
    have h : G.twist z • 𝟙 z.repr = (balancedOfBraidedPivotal (Center G.V)).twist.hom.app z.repr :=
      endAlgEquivOfSimple_smul_id (k := ℂ) (CategoryTheory.End.of _)
    rw [power,ih,← h,Linear.smul_comp,Category.id_comp,smul_smul,pow_succ]

theorem induced (j : ℕ) :
    leftTrace (G.power (inductionCenterObj ℂ G.X.repr) j) =
      ∑ z : SimpleClasses (Center G.V), simpleMultiplicities z.repr.1 G.X •
        (G.twist z ^ j • leftDim z.repr) := by
  rw [traceExpansion (fun X => G.power X j) (G.power_natural j)]
  exact sum_congr rfl fun z _ => by
    rw [simpleMultiplicities_inductionCenterObj_apply,SimpleClasses.classOf_repr,
      G.power_scalar,leftTrace_smul,leftTrace_id]

theorem dimension (h : G.Normalized) (X : G.V) :
    leftDim X = (frobeniusPerronDim ℂ X : ℂ) • 𝟙 (𝟙_ G.V) := by
  rw [← leftTrace_id,traceExpansion (fun Y => 𝟙 Y) (fun f => by simp),frobeniusPerronDim_eq_sum,
    Complex.ofReal_sum,sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [leftTrace_id,G.normalized_simple h i,Complex.ofReal_mul,Complex.ofReal_natCast,mul_smul,Nat.cast_smul_eq_nsmul]

theorem central_dimension (h : G.Normalized) (X : Center G.V) :
    leftDim X = (frobeniusPerronDim ℂ X.1 : ℂ) • 𝟙 (𝟙_ (Center G.V)) := by
  ext
  rw [leftDim_f,smul_f,G.dimension h]
  rfl

theorem weighted (h : G.Normalized) (j : ℕ) :
    leftTrace (G.power (inductionCenterObj ℂ G.X.repr) j) =
      ((frobeniusPerronGlobalDim ℂ G.V : ℂ) * CenterData.moment G j) • 𝟙 (𝟙_ (Center G.V)) := by
  rw [G.induced,CenterData.moment,mul_sum,sum_smul]
  refine sum_congr rfl fun z _ => ?_
  rw [G.central_dimension h,smul_smul,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  congr 1
  have ne : (frobeniusPerronGlobalDim ℂ G.V : ℂ) ≠ 0 := by exact_mod_cast G.global_pos.ne'
  unfold CenterData.weight
  push_cast
  field_simp

def IndicatorTrace : Prop := ∀ j (hj : 1 ≤ j),
  leftTrace (G.power (inductionCenterObj ℂ G.X.repr) j) =
    ((frobeniusPerronGlobalDim ℂ G.V : ℂ) * frobeniusSchurIndicator ℂ G.X.repr ⟨j,hj⟩) •
      𝟙 (𝟙_ (Center G.V))

theorem formula (h : G.Normalized) (e : G.IndicatorTrace) (j : ℕ) (hj : 1 ≤ j) :
    CenterData.moment G j = frobeniusSchurIndicator ℂ G.X.repr ⟨j,hj⟩ := by
  have ne : (frobeniusPerronGlobalDim ℂ G.V : ℂ) ≠ 0 := by exact_mod_cast G.global_pos.ne'
  exact mul_left_cancel₀ ne (smul_left_injective ℂ (id_ne_zero (𝟙_ (Center G.V)))
    ((G.weighted h j).symm.trans (e j hj)))

end Generator
end SpectralBounds.Arithmetic
