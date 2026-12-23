module
public import SpectralBounds.Tower.FirstSplit
public import TauCeti.CategoryTheory.Semisimple.EndRing

/-! Reflect a map X ⊗ U → Y at its kernel. If its only endomorphisms
are scalars then the same is true after reflection. A nonzero source
therefore forces the reflected map to split onto X. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.KernelStep
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
variable {ι : Type} (T : Triangle.Cups ι) {X Y : T.S.C}

def Scalar (p : X ⊗ T.U ⟶ Y) : Prop :=
  ∀ (a : X ⟶ X) (b : Y ⟶ Y), a ▷ T.U ≫ p = p ≫ b →
    ∃ c : ℂ, a = c • 𝟙 X ∧ b = c • 𝟙 Y

theorem split {p : X ⊗ T.U ⟶ Y} (h : Scalar T p) (hx : ¬ IsZero X) :
    IsSplitEpi p := by
  obtain ⟨g,hg⟩ := IsVonNeumannRegularCategory.exists_comp_comp_eq_self p
  obtain ⟨c,hc,he⟩ := h (𝟙 X) (g ≫ p) (by simp [hg])
  have ne : 𝟙 X ≠ 0 := fun e => hx ((IsZero.iff_id_eq_zero _).mpr e)
  have one : c = 1 := (smul_left_injective ℂ ne) (hc.symm.trans (one_smul ℂ _).symm)
  exact IsSplitEpi.mk' ⟨g,by rw [he,one,one_smul]⟩

variable (p : X ⊗ T.U ⟶ Y)

def decomposition [IsSplitEpi p] : X ⊗ T.U ≅ kernel p ⊞ Y :=
  biprod.uniqueUpToIso _ _ (isBilimitBinaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel p))

def next : kernel p ⊗ T.U ⟶ X :=
  (tensorRightHomEquiv (kernel p) T.U T.Uᘁ X).symm (kernel.ι p ≫ X ◁ T.selfDual.inv)

theorem square (a : kernel p ⟶ kernel p) (b : X ⟶ X)
    (h : a ▷ T.U ≫ next T p = next T p ≫ b) :
    a ≫ kernel.ι p = kernel.ι p ≫ b ▷ T.U := by
  unfold next at h
  rw [← tensorRightHomEquiv_symm_naturality] at h
  apply_fun tensorRightHomEquiv (kernel p) T.U T.Uᘁ X at h
  rw [Equiv.apply_symm_apply,tensorRightHomEquiv_naturality,Equiv.apply_symm_apply,
    Category.assoc,whisker_exchange,← Category.assoc,← Category.assoc] at h
  exact (cancel_mono (X ◁ T.selfDual.inv)).mp h

theorem reflect [Epi p] (h : Scalar T p) : Scalar T (next T p) := by
  intro a b e
  have t := square T p a b e
  have z : kernel.ι p ≫ b ▷ T.U ≫ p = 0 := by
    rw [← Category.assoc,← t,Category.assoc,kernel.condition,comp_zero]
  obtain ⟨c,hb,_⟩ := h b (Abelian.epiDesc p _ z) (Abelian.comp_epiDesc p _ z).symm
  refine ⟨c,?_,hb⟩
  apply (cancel_mono (kernel.ι p)).mp
  rw [t,hb]
  simp

structure Stage where
  src : T.S.C
  dst : T.S.C
  map : src ⊗ T.U ⟶ dst

def stage (O : T.S.C) : ℕ → Stage T
  | 0 => ⟨O,0,0⟩
  | i+1 => ⟨kernel (stage O i).map,(stage O i).src,next T (stage O i).map⟩

def first (O : T.S.C) : O ⊗ T.U ≅ (stage T O 1).src :=
  (kernelZeroIsoSource (X := O ⊗ T.U) (Y := 0)).symm

variable (d : T.S.C → ℝ)
  (zero : ∀ Z, IsZero Z → d Z = 0)
  (grow : ∀ X Y Z, (X ⊗ T.U ≅ Z ⊞ Y) → 2 * d X ≤ d Z + d Y)
  (O : T.S.C) (base : d O = 1) (rank : FirstSplit.rank T O O = 1)

include zero grow base rank in
theorem stages (i : ℕ) : Scalar T (stage T O i).map ∧
    0 ≤ d (stage T O i).dst ∧ d (stage T O i).dst < d (stage T O i).src := by
  induction i with
  | zero =>
    change Scalar T (0 : O ⊗ T.U ⟶ 0) ∧ 0 ≤ d 0 ∧ d 0 < d O
    refine ⟨?_,by rw [zero _ (isZero_zero _)],by rw [zero _ (isZero_zero _),base]; norm_num⟩
    intro a b _
    have ne : 𝟙 O ≠ 0 := fun e =>
      zero_ne_one ((zero O ((IsZero.iff_id_eq_zero _).mpr e)).symm.trans base)
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ ne).mp rank a
    exact ⟨c,hc.symm,(isZero_zero _).eq_of_src _ _⟩
  | succ i ih =>
    obtain ⟨h,lo,hi⟩ := ih
    have pos := lo.trans_lt hi
    let _ : IsSplitEpi (stage T O i).map := split T h (fun hz => pos.ne' (zero _ hz))
    have g := grow _ _ _ (decomposition T (stage T O i).map)
    exact ⟨reflect T (stage T O i).map h,pos.le,show d (stage T O i).src < d (kernel (stage T O i).map) by linarith⟩

include zero grow base rank in
def fork (j : ℕ) (hj : 1 ≤ j) :
    (stage T O j).src ⊗ T.U ≅ (stage T O (j+1)).src ⊞ (stage T O (j-1)).src := by
  cases j with
  | zero => omega
  | succ i =>
    obtain ⟨h,lo,hi⟩ := stages T d zero grow O base rank (i+1)
    letI := split T h (fun hz => (lo.trans_lt hi).ne' (zero _ hz))
    exact decomposition T (stage T O (i+1)).map

end SpectralBounds.Spectral.KernelStep
