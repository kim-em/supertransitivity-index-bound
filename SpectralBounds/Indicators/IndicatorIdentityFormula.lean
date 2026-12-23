module
public import SpectralBounds.Indicators.IndicatorIdentityTrace
public import SpectralBounds.Indicators.IndicatorIdentityConjugate
import Mathlib.Tactic.FieldSimp

/-! The twist expression for the Frobenius–Schur indicators needed by the
index bound. The geometric calculation closes the inverse twist,
and the finite orders recover the positive twist. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Generator
open CategoryTheory CategoryTheory.Limits CategoryTheory.Center MonoidalCategory TauCeti Finset
open scoped Classical ComplexConjugate
open IndicatorIdentity
variable {I : ℝ} (G : Generator I)

def inversePower (Z : Center G.V) (j : ℕ) : Z ⟶ Z :=
  ((CategoryTheory.End.of ((balancedOfBraidedPivotal (Center G.V)).twist.inv.app Z)) ^ j).asHom

theorem inversePower_succ (Z : Center G.V) (j : ℕ) :
    inversePower G Z (j+1) =
      inversePower G Z j ≫ (balancedOfBraidedPivotal (Center G.V)).twist.inv.app Z := by
  rw [inversePower, pow_succ', CategoryTheory.End.mul_asHom]
  rfl

theorem inversePower_natural (j : ℕ) {Z Y : Center G.V} (f : Z ⟶ Y) :
    inversePower G Z j ≫ f = f ≫ inversePower G Y j := by
  induction j with
  | zero => simp [inversePower]
  | succ j ih =>
    have hn : f ≫ (balancedOfBraidedPivotal (Center G.V)).twist.inv.app Y =
        (balancedOfBraidedPivotal (Center G.V)).twist.inv.app Z ≫ f :=
      (balancedOfBraidedPivotal (Center G.V)).twist.inv.naturality f
    rw [inversePower_succ, inversePower_succ, Category.assoc, ← hn,
      ← Category.assoc, ih, Category.assoc]

theorem inversePower_scalar (z : SimpleClasses (Center G.V)) (j : ℕ) :
    inversePower G z.repr j = conj (G.twist z) ^ j • 𝟙 z.repr := by
  obtain ⟨m,hm,horder⟩ := G.period
  have hne : G.twist z ≠ 0 := by
    intro h
    have e := horder z
    rw [h, zero_pow hm.ne'] at e
    exact zero_ne_one e
  have hi : (balancedOfBraidedPivotal (Center G.V)).twist.inv.app z.repr =
      conj (G.twist z) • 𝟙 _ := by
    let t := (balancedOfBraidedPivotal (Center G.V)).twist.app z.repr
    change t.inv = _
    apply (cancel_mono t.hom).mp
    have tscalar : G.twist z • 𝟙 _ = t.hom :=
      endAlgEquivOfSimple_smul_id (k := ℂ) (CategoryTheory.End.of _)
    rw [t.inv_hom_id, Linear.smul_comp, Category.id_comp, ← tscalar,
      smul_smul, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (horder z) hm.ne'),
      inv_mul_cancel₀ hne, one_smul]
  induction j with
  | zero => simp [inversePower]
  | succ j ih =>
    rw [inversePower_succ, hi, ih, Linear.smul_comp, Category.id_comp, smul_smul, pow_succ]
    rfl

theorem inversePower_weighted (h : G.Normalized) (j : ℕ) :
    leftTrace (inversePower G (inductionCenterObj ℂ G.X.repr) j) =
      ((frobeniusPerronGlobalDim ℂ G.V : ℂ) * conj (CenterData.moment G j)) •
        𝟙 (𝟙_ (Center G.V)) := by
  rw [traceExpansion (fun Z => inversePower G Z j) (inversePower_natural G j)]
  simp only [CenterData.moment, map_sum, map_mul, Complex.conj_ofReal, map_pow, mul_sum, sum_smul]
  apply sum_congr rfl
  intro z _
  rw [simpleMultiplicities_inductionCenterObj_apply, SimpleClasses.classOf_repr,
    inversePower_scalar, leftTrace_smul, leftTrace_id, G.central_dimension h,
    smul_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have ne : (frobeniusPerronGlobalDim ℂ G.V : ℂ) ≠ 0 := by exact_mod_cast G.global_pos.ne'
  unfold CenterData.weight
  push_cast
  field_simp

theorem inversePower_indicator (h : G.Normalized) (n : ℕ) :
    (leftTrace (inversePower G (inductionCenterObj ℂ G.X.repr) (n+1))).f =
      ((frobeniusPerronGlobalDim ℂ G.V : ℂ) *
        conj (frobeniusSchurIndicator ℂ G.X.repr n.succPNat)) • 𝟙 (𝟙_ G.V) := by
  let sph := G.spherical h
  have he := G.trace_induced_component h G.X.repr
    (G.inversePower (inductionCenterObj ℂ G.X.repr) (n+1))
  rw [he, SphericalCategory.leftTrace_eq_rightTrace]
  change _ • rightTrace (unitInclusion ℂ G.X.repr ≫
    (((CategoryTheory.End.of (inverseTwist ℂ G.X.repr)) ^ (n+1)).asHom).f ≫
      (forgetInductionAdjunction ℂ G.V).counit.app G.X.repr) = _
  rw [trace_compressed_inverseTwist, frobeniusSchurIndicator_succPNat, smul_smul]
  have e : (rotatePow ℂ G.X.repr n).toLinearMap = frobeniusSchurEnd ℂ G.X.repr n :=
    LinearMap.ext fun f => (rotatePow_apply ℂ G.X.repr n f).trans
      (congrFun (coe_frobeniusSchurEnd ℂ G.X.repr n) f).symm
  rw [trace_inv_conj _ (Nat.succ_pos n) (by rw [e]; exact frobeniusSchurEnd_pow_eq_one _ _ _), e]

/-- The center trace formula, with the pivotal structure normalized on the generator. -/
theorem indicatorTrace (h : G.Normalized) : G.IndicatorTrace := by
  intro j hj
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have eq := G.inversePower_indicator h n
  rw [G.inversePower_weighted h, Center.smul_f, Center.id_f] at eq
  have hne : (frobeniusPerronGlobalDim ℂ G.V : ℂ) ≠ 0 := by exact_mod_cast G.global_pos.ne'
  have e := smul_left_injective ℂ (id_ne_zero (𝟙_ G.V)) eq
  have m := (starRingEnd ℂ).injective (mul_left_cancel₀ hne e)
  exact (G.weighted h _).trans (by rw [m]; rfl)

end SpectralBounds.Arithmetic.Generator
