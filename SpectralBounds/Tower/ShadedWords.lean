module
public import SpectralBounds.SubfactorTheorems
public import SpectralBounds.Tower.LoopValue
public import SpectralBounds.Tower.TensorGraph
public import SpectralBounds.Positivity.Reassociate
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.Linarith

/-! With simple roots of dimension one every simple has dimension at
least one. The cup detects a root inside x ⊗ xᘁ, and the trace of that
product is at most d(x)². No graph data enter this calculation. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti Finset Real
open scoped Classical
variable {ι : Type} {T : Triangle.Cups ι} {s : ℕ} {u : ℝ}

namespace RootPair
variable (W : RootPair T)

theorem detected (X : T.S.C) (f : 𝟙_ T.S.C ⟶ X) (hf : f ≠ 0) :
    ∃ b, W.inc b ≫ f ≠ 0 := by
  by_contra! h
  apply hf
  rw [← Category.id_comp f,← W.partition,Preadditive.add_comp]
  simp [shade,h]

theorem root_contribution (hs : ∀ b, Simple (W.seed b)) (X : T.S.C)
    (f : 𝟙_ T.S.C ⟶ X) (hf : f ≠ 0) :
    1 ≤ ∑ i ∈ T.S.support X, T.S.mult X i * T.S.d i := by
  obtain ⟨b,hb⟩ := W.detected X f hf
  let := hs b
  let i := T.S.label.symm (SimpleClasses.classOf (W.seed b))
  have eq : T.S.label i = SimpleClasses.classOf (W.seed b) := T.S.label.apply_symm_apply _
  have hi : T.S.mult X i ≠ 0 := by
    unfold Triangle.Words.mult
    rw [eq,simpleMultiplicities_apply_classOf_ne_zero_iff]
    exact ⟨_,hb⟩
  have di : T.S.d i = 1 := by
    apply Complex.ofReal_injective
    rw [← T.S.size,Complex.ofReal_one,← W.root b,leftTrace_id,leftTrace_id]
    unfold Triangle.Words.obj
    rw [eq,leftDim_congr (SimpleClasses.classOfReprIso _)]
  refine le_trans ?_ (single_le_sum (f := fun j => T.S.mult X j * T.S.d j)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (T.S.pos j).le) ((T.S.mem X i).mpr hi))
  rw [di,mul_one]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi

theorem lower (hs : ∀ b, Simple (W.seed b)) (x : ι) : 1 ≤ T.S.d x := by
  let X := T.S.obj x
  let Y := T.S.obj (T.dual x)
  have iso : Y ≅ Xᘁ := by
    have eq : T.S.label (T.dual x) = (T.S.label x).dual := T.S.label.apply_symm_apply _
    unfold Y X Triangle.Words.obj
    rw [eq]
    exact SimpleClasses.dualReprIso _
  let e := (tensorLeft X).mapIso iso
  have ht := W.root_contribution hs (X ⊗ Y) (η_ X Xᘁ ≫ e.inv) (by
    rw [Ne,← cancel_mono e.hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,Limits.zero_comp]
    exact coevaluation_ne_zero (Simple.not_isZero X))
  have scalar (b : Bool) (f : W.seed b ⟶ W.seed b) : ∃ c : ℂ, c • 𝟙 _ = f := by
    let := hs b
    exact endomorphism_simple_eq_smul_id ℂ f
  have h := Complex.ofReal_injective ((WordGraph.dimension_sum T (X ⊗ Y)).trans
    (W.product scalar x (T.dual x)))
  rw [h,T.dual_dim] at ht
  change 1 ≤ T.S.d x * T.S.d x * _ at ht
  split at ht <;> nlinarith [T.S.pos x]

end RootPair

namespace ShadedTower
variable (W : ShadedTower T u)

def First (s : ℕ) := (∀ j, j ≤ s → W.box j = catalan j) ∧ W.box (s+1) ≠ catalan (s+1)

include W in
theorem loop : rightDim T.U = (↑(2*cosh u : ℝ) : ℂ) • 𝟙 _ :=
  W.loop_value W.simpleSeed W.odd W.strand_dim

def graph := T.graph (W.lower W.simpleSeed) W.loop

end ShadedTower

structure ShadedWords (T : Triangle.Cups ι) (u : ℝ) (s : ℕ) extends ShadedTower T u where
  first : toShadedTower.First s

namespace ShadedWords
variable (W : ShadedWords T u s)

def words : WordGraph T W.graph s where
  toRootPair := W.toRootPair
  dim := rfl
  initial := W.first.1
  different := W.first.2
  odd := W.odd
  edge := T.edge_count

end ShadedWords
end SpectralBounds.Spectral
