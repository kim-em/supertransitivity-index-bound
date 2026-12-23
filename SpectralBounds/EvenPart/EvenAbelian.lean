module
public import SpectralBounds.EvenPart.EvenCorner
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.CategoryTheory.Linear.FullyFaithful
public import TauCeti.CategoryTheory.Semisimple.Finrank

/-! The full subcategory supported on an even root is abelian and semisimple. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.EvenCorner
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti Real
open scoped Classical ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
variable {ι : Type} {T : Triangle.Cups ι} {u : ℝ} (W : ShadedTower T u)

private def leftAction (X : T.S.C) : X ⟶ X :=
  (λ_ X).inv ≫ W.shade true ▷ X ≫ (λ_ X).hom

private def rightAction (X : T.S.C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ W.shade true ≫ (ρ_ X).hom

private theorem left_natural {X Y : T.S.C} (f : X ⟶ Y) :
    leftAction W X ≫ f = f ≫ leftAction W Y := by
  simp only [leftAction, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

private theorem right_natural {X Y : T.S.C} (f : X ⟶ Y) :
    rightAction W X ≫ f = f ≫ rightAction W Y := by
  simp only [rightAction, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

private theorem support_iff (X : T.S.C) :
    support W X ↔ leftAction W X = 𝟙 _ ∧ rightAction W X = 𝟙 _ := by
  constructor
  · rintro ⟨h₁,h₂⟩
    simp [leftAction, rightAction, h₁, h₂]
  · rintro ⟨h₁,h₂⟩
    constructor
    · unfold leftAction at h₁
      simpa [Category.assoc] using congrArg (fun f => (λ_ X).hom ≫ f ≫ (λ_ X).inv) h₁
    · unfold rightAction at h₂
      simpa [Category.assoc] using congrArg (fun f => (ρ_ X).hom ≫ f ≫ (ρ_ X).inv) h₂

instance subobjects : (support W).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ h := by
    obtain ⟨h₁,h₂⟩ := (support_iff W Y).mp h
    apply (support_iff W X).mpr
    exact ⟨(cancel_mono f).mp (by simpa [h₁] using left_natural W f),
      (cancel_mono f).mp (by simpa [h₂] using right_natural W f)⟩

instance quotients : (support W).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h := by
    obtain ⟨h₁,h₂⟩ := (support_iff W X).mp h
    apply (support_iff W Y).mpr
    exact ⟨(cancel_epi f).mp (by simpa [h₁] using (left_natural W f).symm),
      (cancel_epi f).mp (by simpa [h₂] using (right_natural W f).symm)⟩

instance containsZero : (support W).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, (support_iff W 0).mpr
    ⟨(isZero_zero _).eq_of_src _ _, (isZero_zero _).eq_of_src _ _⟩⟩

/-- A limit of objects in the even corner still has both support projections equal to the identity. -/
instance limitsOfShape {K : Type} [Category K] : (support W).IsClosedUnderLimitsOfShape K where
  limitsOfShape_le X := by
    rintro ⟨h⟩
    apply (support_iff W X).mpr
    constructor
    · apply h.isLimit.hom_ext
      intro i
      have hi := ((support_iff W _).mp (h.prop_diag_obj i)).1
      simpa [hi] using left_natural W (h.π.app i)
    · apply h.isLimit.hom_ext
      intro i
      have hi := ((support_iff W _).mp (h.prop_diag_obj i)).2
      simpa [hi] using right_natural W (h.π.app i)

instance finiteProducts : (support W).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ := inferInstance

instance abelian : Abelian (Corner W) := inferInstance

instance preservesMonomorphisms : (inclusion W).PreservesMonomorphisms :=
  (support W).preservesMonomorphisms_ι_of_isNormalEpiCategory

/-- A corner object is simple exactly when its underlying object is simple. -/
theorem simple_iff (X : Corner W) : Simple X ↔ Simple X.obj := by
  constructor
  · intro h
    refine ⟨fun {Y} f _ => ?_⟩
    let Y' : Corner W := ⟨Y, (support W).prop_of_mono f X.property⟩
    let f' : Y' ⟶ X := (support W).homMk f
    have : Mono f' := (inclusion W).mono_of_mono_map (show Mono f from inferInstance)
    rw [← show (inclusion W).map f' = f from rfl, isIso_iff_of_reflects_iso f' (inclusion W)]
    simpa only [ne_eq, (inclusion W).map_eq_zero_iff] using Simple.mono_isIso_iff_nonzero f'
  · intro h
    let : Simple ((inclusion W).obj X) := h
    exact (inclusion W).simple_of_simple_obj X

instance simpleRoot : Simple (unit W) :=
  (simple_iff W _).2 (W.simpleSeed true)

instance semisimple : IsFiniteSemisimpleCategory (Corner W) where
  exists_biproduct_simples X := by
    obtain ⟨K, _, A, _, _, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X.obj
    let B : K → Corner W := fun i =>
      ⟨A i, support_retract W (biproduct.ι A i ≫ e.inv) (e.hom ≫ biproduct.π A i)
        (by simp) X.property⟩
    have hB (i : K) : Simple (B i) := (simple_iff W _).2 (by change Simple (A i); infer_instance)
    have e' : X ≅ ⨁ B := (inclusion W).preimageIso (e ≪≫ ((inclusion W).mapBiproduct B).symm)
    exact ⟨K, inferInstance, B, hB, inferInstance, ⟨e'⟩⟩

instance finiteDimensionalHom (X Y : Corner W) : FiniteDimensional ℂ (X ⟶ Y) :=
  FiniteDimensional.of_injective ((inclusion W).homLinearEquiv ℂ X Y).toLinearMap
    ((inclusion W).homLinearEquiv ℂ X Y).injective

/-- The inclusion embeds simple isomorphism classes into those of the shaded category. -/
def simpleClasses : SimpleClasses (Corner W) ↪ SimpleClasses T.S.C where
  toFun x := by
    let _ := (simple_iff W x.repr).1 inferInstance
    exact SimpleClasses.classOf x.repr.obj
  inj' := by
    intro x y h
    let _ := (simple_iff W x.repr).1 inferInstance
    let _ := (simple_iff W y.repr).1 inferInstance
    obtain ⟨e⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso x.repr.obj y.repr.obj).mp h
    exact (SimpleClasses.eq_iff_nonempty_iso _ _).mpr ⟨(inclusion W).preimageIso e⟩

instance finiteSimpleClasses [Finite ι] : Finite (SimpleClasses (Corner W)) :=
  Finite.of_injective (T.S.label.symm ∘ simpleClasses W)
    (T.S.label.symm.injective.comp (simpleClasses W).injective)

instance fintypeSimpleClasses [Finite ι] : Fintype (SimpleClasses (Corner W)) :=
  Fintype.ofFinite _

@[simp] theorem simpleClasses_classOf (X : Corner W) [Simple X]
    [Simple X.obj] :
    simpleClasses W (SimpleClasses.classOf X) = SimpleClasses.classOf X.obj := by
  let x := SimpleClasses.classOf X
  let _ := (simple_iff W x.repr).1 inferInstance
  change SimpleClasses.classOf x.repr.obj = _
  exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
    ⟨(inclusion W).mapIso (SimpleClasses.classOfReprIso X)⟩

/-- The simple classes of the corner are precisely the ambient simple classes
supported on the even root on both sides. -/
theorem mem_range_simpleClasses (y : SimpleClasses T.S.C) :
    y ∈ Set.range (simpleClasses W) ↔ support W y.repr := by
  constructor
  · rintro ⟨x, rfl⟩
    let _ := (simple_iff W x.repr).1 inferInstance
    change support W (SimpleClasses.classOf x.repr.obj).repr
    exact support_iso W (SimpleClasses.classOfReprIso x.repr.obj).symm x.repr.property
  · intro hy
    let X : Corner W := ⟨y.repr, hy⟩
    let _ : Simple X := (simple_iff W X).2 (by change Simple y.repr; infer_instance)
    let _ : Simple X.obj := by change Simple y.repr; infer_instance
    exact ⟨SimpleClasses.classOf X, (simpleClasses_classOf W X).trans (SimpleClasses.classOf_repr _)⟩

/-- Forming the even corner leaves the multiplicity of every retained simple unchanged. -/
theorem multiplicity (X : Corner W) (x : SimpleClasses (Corner W)) :
    simpleMultiplicities X.obj (simpleClasses W x) = simpleMultiplicities X x := by
  let _ := (simple_iff W x.repr).1 inferInstance
  have h := ((inclusion W).homLinearEquiv ℂ x.repr X).finrank_eq
  change Module.finrank ℂ (x.repr ⟶ X) = Module.finrank ℂ (x.repr.obj ⟶ X.obj) at h
  rw [finrank_hom_simple_eq_simpleMultiplicities, finrank_hom_simple_eq_simpleMultiplicities,
    SimpleClasses.classOf_repr] at h
  exact h.symm

/-- A supported object cannot contain a simple outside the even corner. -/
theorem support_of_multiplicity_ne_zero (X : Corner W) (y : SimpleClasses T.S.C)
    (h : simpleMultiplicities X.obj y ≠ 0) : support W y.repr := by
  rw [← SimpleClasses.classOf_repr y] at h
  obtain ⟨f, hf⟩ := (simpleMultiplicities_apply_classOf_ne_zero_iff _ _).mp h
  have := isSplitMono_of_nonzero_from_simple hf
  exact (support W).prop_of_mono f X.property

/-- Transport the entire multiplicity function by extending it by zero
on simple classes outside the even corner. -/
theorem multiplicities (X : Corner W) :
    simpleMultiplicities X.obj = (simpleMultiplicities X).embDomain (simpleClasses W) := by
  ext y
  by_cases hy : y ∈ Set.range (simpleClasses W)
  · obtain ⟨x, rfl⟩ := hy
    rw [Finsupp.embDomain_apply_self, multiplicity W]
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ hy]
    exact not_ne_iff.mp (fun h =>
      hy ((mem_range_simpleClasses W _).mpr (support_of_multiplicity_ne_zero W X _ h)))

end SpectralBounds.Spectral.EvenCorner
