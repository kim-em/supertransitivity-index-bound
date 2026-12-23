module
public import SpectralBounds.EvenPart.EvenCornerMonoidal
public import SpectralBounds.EvenPart.EvenAbelian
public import SpectralBounds.EvenPart.SecondCorner

/-! Generation of the even corner by the nontrivial summand of the
strand pair. Shade support detects which half of an ambient word
can contain a given even simple. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.EvenCorner
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti
attribute [local instance] Abelian.hasFiniteBiproducts

variable {ι : Type} {T : Triangle.Cups ι} {u : ℝ} (W : ShadedTower T u)

private theorem left_excludes {X Y : T.S.C} {f : X ⟶ Y}
    (hX : W.shade true ▷ X = 𝟙 _) (hY : W.shade false ▷ Y = 𝟙 _) :
    f = 0 := by
  have h := congrArg (fun a => a ▷ X) W.partition
  have hz : W.shade false ▷ X = 0 := by
    simpa only [MonoidalPreadditive.add_whiskerRight, hX, id_whiskerRight, add_eq_left] using h
  have h' := whisker_exchange (W.shade false) f
  rw [hY, hz, Category.comp_id, Limits.zero_comp] at h'
  have h'' := congrArg (fun a => (λ_ X).inv ≫ a ≫ (λ_ Y).hom) h'
  simpa only [← Category.assoc, Category.assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc,
    Limits.zero_comp, Limits.comp_zero] using h''

private theorem right_excludes {X Y : T.S.C} {f : X ⟶ Y}
    (hX : X ◁ W.shade true = 𝟙 _) (hY : Y ◁ W.shade false = 𝟙 _) :
    f = 0 := by
  have h := congrArg (fun a => X ◁ a) W.partition
  have hz : X ◁ W.shade false = 0 := by
    simpa only [MonoidalPreadditive.whiskerLeft_add, hX, whiskerLeft_id, add_eq_left] using h
  have h' := whisker_exchange f (W.shade false)
  rw [hY, hz, Category.comp_id, Limits.zero_comp] at h'
  have h'' := congrArg (fun a => (ρ_ X).inv ≫ a ≫ (ρ_ Y).hom) h'.symm
  simpa only [← Category.assoc, Category.assoc, rightUnitor_naturality, Iso.inv_hom_id_assoc,
    Limits.zero_comp, Limits.comp_zero] using h''

theorem rooted_occurrence {x : SimpleClasses (Corner W)} {b : Bool} {n : ℕ}
    (h : simpleMultiplicities (FirstSplit.power T (W.seed b) n) (simpleClasses W x) ≠ 0) :
    b = true ∧ ∃ m, n = m+m := by
  let : Simple x.repr.obj := (simple_iff W x.repr).1 inferInstance
  change simpleMultiplicities _ (SimpleClasses.classOf x.repr.obj) ≠ 0 at h
  obtain ⟨f, hf⟩ := (simpleMultiplicities_apply_classOf_ne_zero_iff _ _).mp h
  have hb : b = true := by
    cases b with
    | true => rfl
    | false => exact (hf (left_excludes W x.repr.property.1 (left_power W false n))).elim
  subst b
  refine ⟨rfl, ?_⟩
  by_cases e : n = n / 2 + n / 2
  · exact ⟨_, e⟩
  · have eq : n = n / 2 + n / 2 + 1 := by omega
    have hr : FirstSplit.power T (W.seed true) n ◁ W.shade false = 𝟙 _ := by
      rw [eq]
      exact right_strand W _ (right_even_power W true (n / 2))
    exact (hf (right_excludes W x.repr.property.2 hr)).elim

def ambientPowerIso (n : ℕ) :
    tensorPow T.U n ≅ FirstSplit.power T (𝟙_ T.S.C) n := by
  induction n with
  | zero => exact Iso.refl _
  | succ n ih => exact (tensorPowSuccIso T.U n).symm ≪≫ (tensorRight T.U).mapIso ih

/-- At every length the ambient tensor power is the sum of the two rooted words. -/
def rootedPowerSplit (n : ℕ) :
    FirstSplit.power T (𝟙_ T.S.C) n ≅
      FirstSplit.power T (W.seed true) n ⊞ FirstSplit.power T (W.seed false) n := by
  induction n with
  | zero => exact W.roots
  | succ n ih =>
    let : PreservesBinaryBiproducts (tensorRight T.U) :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    exact (tensorRight T.U).mapIso ih ≪≫ (tensorRight T.U).mapBiprod _ _

theorem pair_generated
    (generated : ∀ y : SimpleClasses T.S.C,
      ∃ n, simpleMultiplicities (tensorPow T.U n) y ≠ 0)
    (x : SimpleClasses (Corner W)) :
    ∃ m, simpleMultiplicities (tensorPow (power W 1) m) x ≠ 0 := by
  obtain ⟨n, hn⟩ := generated (simpleClasses W x)
  rw [simpleMultiplicities_eq_of_iso (ambientPowerIso (T := T) n ≪≫ rootedPowerSplit W n),
    simpleMultiplicities_biprod, add_apply] at hn
  have h : simpleMultiplicities (FirstSplit.power T (W.seed true) n) (simpleClasses W x) ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hn
    exact Bool.false_ne_true (rooted_occurrence W hn).1
  obtain ⟨_,m,rfl⟩ := rooted_occurrence W h
  change simpleMultiplicities (power W m).obj (simpleClasses W x) ≠ 0 at h
  rw [← simpleMultiplicities_eq_of_iso (powerIso W m),
    multiplicity W] at h
  exact ⟨m,h⟩

theorem second_generated
    (generated : ∀ y : SimpleClasses T.S.C,
      ∃ n, simpleMultiplicities (tensorPow T.U n) y ≠ 0)
    (x : SimpleClasses (Corner W)) :
    ∃ m, simpleMultiplicities (tensorPow (SecondSimple.corner W) m) x ≠ 0 := by
  obtain ⟨n,h⟩ := pair_generated W generated x
  obtain ⟨m,_,hm⟩ := Spectral.occurs_in_power_of_occurs_in_biprod_power (SecondSimple.split_corner W) h
  exact ⟨m,hm⟩


end SpectralBounds.Spectral.EvenCorner
