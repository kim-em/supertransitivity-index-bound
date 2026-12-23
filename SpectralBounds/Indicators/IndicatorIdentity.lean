module
public import SpectralBounds.Indicators.InducedTrace
public import TauCeti.CategoryTheory.Monoidal.Center.Induction.LeftAdjunction
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Semisimple
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! The trace of a central endomorphism of an induced object is determined
by its component on the summand indexed by the tensor unit. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Generator
open CategoryTheory CategoryTheory.Limits CategoryTheory.Center TauCeti MonoidalCategory Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
variable {I : ℝ} (G : Generator I)

theorem spherical (h : G.Normalized) : SphericalCategory G.V := by
  apply (sphericalCategory_iff_leftDim_eq_rightDim ℂ).mpr
  intro X _
  rw [← leftDim_rightDual, G.dimension h X, G.dimension h _, frobeniusPerronDim_rightDual]

theorem globalDimension (h : G.Normalized) :
    globalDim G.V = (frobeniusPerronGlobalDim ℂ G.V : ℂ) • 𝟙 (𝟙_ G.V) := by
  rw [globalDim_def, frobeniusPerronGlobalDim_def, Complex.ofReal_sum, sum_smul]
  apply sum_congr rfl
  intro S _
  rw [leftDim_rightDual, ← leftDim_rightDual S.repr, G.dimension h, G.dimension h,
    frobeniusPerronDim_rightDual, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    smul_smul, Complex.ofReal_pow, pow_two]

def epsilon (X : G.V) : inductionObj X ⟶ X :=
  (forgetInductionAdjunction ℂ G.V).counit.app X

def eta (X : G.V) : X ⟶ inductionObj X :=
  (inductionForgetAdjunction ℂ G.V).unit.app X

def average (Z : Center G.V) (f : Z.1 ⟶ Z.1) : Z ⟶ Z :=
  (forgetInductionAdjunction ℂ G.V).unit.app Z ≫ (induction ℂ G.V).map f ≫
    (inductionForgetAdjunction ℂ G.V).counit.app Z

theorem average_unit (X : G.V) :
    average G (inductionCenterObj ℂ X) (epsilon G X ≫ eta G X) = 𝟙 _ := by
  let F := forget G.V
  let J := induction ℂ G.V
  let a := forgetInductionAdjunction ℂ G.V
  let b := inductionForgetAdjunction ℂ G.V
  change a.unit.app (J.obj X) ≫ J.map (a.counit.app X ≫ b.unit.app X) ≫ b.counit.app (J.obj X) = _
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, a.right_triangle_components,
    ]
  change (𝟙 (J.obj X) ≫ J.map (b.unit.app X)) ≫ b.counit.app (J.obj X) = 𝟙 (J.obj X)
  rw [Category.id_comp]
  exact b.left_triangle_components X

theorem average_comp (Z : Center G.V) (f : Z.1 ⟶ Z.1) (h : Z ⟶ Z) :
    average G Z (f ≫ h.f) = average G Z f ≫ h := by
  unfold average
  let F := forget G.V
  let J := induction ℂ G.V
  let a := forgetInductionAdjunction ℂ G.V
  let b := inductionForgetAdjunction ℂ G.V
  change a.unit.app Z ≫ J.map (f ≫ F.map h) ≫ b.counit.app Z =
    (a.unit.app Z ≫ J.map f ≫ b.counit.app Z) ≫ h
  erw [J.map_comp f (F.map h)]
  simp only [Category.assoc]
  have hn : J.map (F.map h) ≫ b.counit.app Z = b.counit.app Z ≫ h :=
    b.counit.naturality h
  erw [Category.assoc, Category.assoc, hn]
  rfl


section Averaging
variable (Z : Center G.V) (S : SimpleClasses G.V)

private def capP :=
  @ExactPairing.evaluation G.V _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr)

private def capN :=
  @ExactPairing.evaluation G.V _ _ S.reprᘁ S.repr (normalizedExactPairing ℂ S.repr)

private theorem capN_factor :
    ∃ c : ℂ, capN G S = c • capP G S := by
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ
    ((normalizedDoubleDualIso ℂ S.repr).hom ≫ (pivotalIsoApp S.repr).inv)
  refine ⟨c,?_⟩
  have he : (normalizedDoubleDualIso ℂ S.repr).hom = c • (pivotalIsoApp S.repr).hom := by
    rw [← Category.id_comp ((pivotalIsoApp S.repr).hom), ← Linear.smul_comp,
      hc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [capN,capP, normalizedExactPairing_evaluation, pivotalExactPairing_evaluation, he,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

private theorem component (f : Z.1 ⟶ Z.1) {c : ℂ} (hc : capN G S = c • capP G S) :
    rightTrace ((((forgetInductionAdjunction ℂ G.V).unit.app Z).f ≫
          biproduct.π (inductionSummand Z.1) S) ≫
        (S.repr ◁ f ▷ S.reprᘁ) ≫
        (biproduct.ι (inductionSummand Z.1) S ≫
          ((inductionForgetAdjunction ℂ G.V).counit.app Z).f)) =
      c • rightTrace (S.repr ◁ f) := by
  let X := S.repr
  let A := Z.1
  let b := Z.2.β X
  have hnat := Z.2.naturality (capP G S)
  rw [Z.2.monoidal, HalfBraiding.β_tensorUnit_hom] at hnat
  rw [forgetInductionAdjunction_unit_app_f_comp_π,
    ι_inductionForgetAdjunction_counit_app_f]
  change rightTrace
    (((ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫ b.hom ▷ Xᘁ ≫ (α_ X A Xᘁ).hom) ≫
      X ◁ f ▷ Xᘁ ≫ X ◁ (Z.2.β Xᘁ).hom ≫ (α_ X Xᘁ A).inv ≫ capN G S ▷ A ≫ (λ_ A).hom) = _
  rw [hc, MonoidalLinear.smul_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul, rightTrace_smul]
  have he :
      (α_ X A Xᘁ).hom ≫ X ◁ (Z.2.β Xᘁ).hom ≫ (α_ X Xᘁ A).inv ≫
        capP G S ▷ A ≫ (λ_ A).hom =
      b.inv ▷ Xᘁ ≫ (α_ A X Xᘁ).hom ≫ A ◁ capP G S ≫ (ρ_ A).hom := by
    apply (cancel_epi (b.hom ▷ Xᘁ)).mp
    have hn : (α_ A X Xᘁ).inv ≫ b.hom ▷ Xᘁ ≫ (α_ X A Xᘁ).hom ≫
        X ◁ (Z.2.β Xᘁ).hom ≫ (α_ X Xᘁ A).inv ≫ capP G S ▷ A =
      A ◁ capP G S ≫ (ρ_ A).hom ≫ (λ_ A).inv := by
      simpa only [Category.assoc] using hnat.symm
    have hn' := congrArg (fun q => (α_ A X Xᘁ).hom ≫ q ≫ (λ_ A).hom) hn
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.hom_inv_id, ← comp_whiskerRight_assoc, id_whiskerRight, Category.id_comp] using hn'
  congr 1
  have ht : rightTrace (b.hom ≫ X ◁ f ≫ b.inv) = rightTrace (X ◁ f) := by
    rw [rightTrace_comm, Category.assoc, b.inv_hom_id, Category.comp_id]
  erw [← ht, rightTrace_tensorObj (b.hom ≫ X ◁ f ≫ b.inv)]
  calc
    _ = rightTrace ((ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫
        b.hom ▷ Xᘁ ≫ (X ◁ f) ▷ Xᘁ ≫
        ((α_ X A Xᘁ).hom ≫ X ◁ (Z.2.β Xᘁ).hom ≫ (α_ X Xᘁ A).inv ≫
          capP G S ▷ A ≫ (λ_ A).hom)) := by
      congr 1
      monoidal
    _ = _ := by rw [he, comp_whiskerRight, comp_whiskerRight]; simp only [Category.assoc]; rfl

private theorem component_trace (sph : SphericalCategory G.V) (f : Z.1 ⟶ Z.1) :
    rightTrace ((((forgetInductionAdjunction ℂ G.V).unit.app Z).f ≫
          biproduct.π (inductionSummand Z.1) S) ≫
        (S.repr ◁ f ▷ S.reprᘁ) ≫
        (biproduct.ι (inductionSummand Z.1) S ≫
          ((inductionForgetAdjunction ℂ G.V).counit.app Z).f)) =
      squaredNorm (normalizedDoubleDualIso ℂ S.repr) ≫ rightTrace f := by
  obtain ⟨c,hc⟩ := capN_factor G S
  have hd : c • rightDim S.repr = squaredNorm (normalizedDoubleDualIso ℂ S.repr) := by
    rw [← coevaluation_comp_normalizedExactPairing_evaluation]
    change _ = η_ S.repr S.reprᘁ ≫ capN G S
    rw [hc, Linear.comp_smul, ← rightTrace_id, rightTrace_def, id_whiskerRight, Category.id_comp]
    rfl
  rw [component G Z S f hc]
  have he : rightTrace (S.repr ◁ f) = rightDim S.repr ≫ rightTrace f := by
    let := sph
    rw [← id_tensorHom, ← trace_eq_rightTrace, trace_tensorHom, trace_eq_rightTrace,
      trace_eq_rightTrace, rightTrace_id]
  rw [he, ← Linear.smul_comp, hd]

end Averaging

theorem trace_average (h : G.Normalized) (Z : Center G.V) (f : Z.1 ⟶ Z.1) :
    (leftTrace (average G Z f)).f =
      (frobeniusPerronGlobalDim ℂ G.V : ℂ) • leftTrace f := by
  let sph := G.spherical h
  rw [leftTrace_f, SphericalCategory.leftTrace_eq_rightTrace, SphericalCategory.leftTrace_eq_rightTrace]
  let a : Z.1 ⟶ inductionObj Z.1 := ((forgetInductionAdjunction ℂ G.V).unit.app Z).f
  let b : inductionObj Z.1 ⟶ Z.1 := ((inductionForgetAdjunction ℂ G.V).counit.app Z).f
  change rightTrace (a ≫ inductionMap f ≫ b) = _
  have e : inductionMap f = ∑ S : SimpleClasses G.V,
      biproduct.π (inductionSummand Z.1) S ≫ S.repr ◁ f ▷ S.reprᘁ ≫
        biproduct.ι (inductionSummand Z.1) S := by
    unfold inductionMap
    rw [biproduct.map_eq]
  calc
    _ = rightTrace (a ≫ (∑ S : SimpleClasses G.V,
        biproduct.π (inductionSummand Z.1) S ≫ S.repr ◁ f ▷ S.reprᘁ ≫
          biproduct.ι (inductionSummand Z.1) S) ≫ b) :=
      congrArg (fun g => rightTrace (a ≫ g ≫ b)) e
    _ = ∑ S : SimpleClasses G.V, rightTrace ((a ≫ biproduct.π (inductionSummand Z.1) S) ≫
        (S.repr ◁ f ▷ S.reprᘁ) ≫ (biproduct.ι (inductionSummand Z.1) S ≫ b)) := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, rightTrace_sum]
    _ = ∑ S : SimpleClasses G.V,
        squaredNorm (normalizedDoubleDualIso ℂ S.repr) ≫ rightTrace f :=
      sum_congr rfl fun S _ => component_trace G Z S sph f
    _ = _ := by
      rw [← Preadditive.sum_comp, ← normGlobalDim_def, normGlobalDim_eq_globalDim G.V ℂ,
        G.globalDimension h, Linear.smul_comp, Category.id_comp]

theorem trace_induced_component (h : G.Normalized) (X : G.V)
    (f : inductionCenterObj ℂ X ⟶ inductionCenterObj ℂ X) :
    (leftTrace f).f = (frobeniusPerronGlobalDim ℂ G.V : ℂ) •
      leftTrace (G.eta X ≫ f.f ≫ G.epsilon X) := by
  have e := average_comp G _ (G.epsilon X ≫ G.eta X) f
  rw [average_unit, Category.id_comp] at e
  have eq := congrArg (fun g : inductionCenterObj ℂ X ⟶ inductionCenterObj ℂ X =>
    (leftTrace g).f) e.symm
  refine eq.trans ((trace_average G h (inductionCenterObj ℂ X) _).trans ?_)
  exact congrArg ((frobeniusPerronGlobalDim ℂ G.V : ℂ) • ·)
    (by erw [Category.assoc, leftTrace_comm (G.epsilon X), Category.assoc]; rfl)

end SpectralBounds.Arithmetic.Generator
