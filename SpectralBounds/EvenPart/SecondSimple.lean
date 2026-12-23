module
public import SpectralBounds.Diagrams.CupRelations
public import SpectralBounds.Tower.FiniteTower
public import SpectralBounds.Degree.KernelStep
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-! The cup splits off the root in the two-strand word.
When the box dimension is two, the complementary summand is simple. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.SecondSimple
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti Real
open SpectralBounds.Arithmetic Rotation

attribute [local instance] Abelian.hasFiniteBiproducts
variable {ι : Type} {T : Triangle.Cups ι} {u : ℝ} (W : ShadedTower T u)

/-- The complement of the root in the word of length two. -/
abbrev obj := kernel (remove T (W.seed true))

theorem remove_split : IsSplitEpi (remove T (W.seed true)) := by
  let δ : ℂ := (2*cosh u : ℝ)
  have hδ : δ ≠ 0 := by
    unfold δ
    exact_mod_cast (show (2*cosh u) ≠ 0 by positivity)
  refine IsSplitEpi.mk' ⟨δ⁻¹ • Rotation.insert T _,?_⟩
  rw [Linear.smul_comp,bubble T W.loop,inv_smul_smul₀ hδ]

/-- The two-strand word is the sum of the root and the kernel of the cap. -/
def split : FirstSplit.power T (W.seed true) 2 ≅ W.seed true ⊞ obj W :=
  letI := remove_split W
  KernelStep.decomposition T (remove T (W.seed true)) ≪≫ biprod.braiding _ _

theorem dimension : T.S.scalar (leftDim (obj W)) = (((2*cosh u)^2-1 : ℝ) : ℂ) := by
  have h := W.power_mass 2
  rw [leftTrace_id,leftDim_congr (split W),leftDim_biprod,map_add,← leftTrace_id,
    W.root,← Complex.ofReal_pow] at h
  rw [Complex.ofReal_sub,Complex.ofReal_one,← h]
  ring


/-- A supported object has dimension equal to its scalar dimension times the root projection. -/
theorem leftDim_of_support {X : T.S.C} (h : X ◁ W.shade true = 𝟙 _) :
    leftDim X = T.S.scalar (leftDim X) • W.shade true := by
  apply W.on_shade
  · intro b f
    let := W.simpleSeed b
    exact endomorphism_simple_eq_smul_id ℂ f
  · rw [← leftTrace_id,← leftTrace_comp_whiskerLeft_scalar,h]
    simp

theorem dimension_index {I : ℝ} (hi : 0 ≤ I) (h : 2*cosh u = √I) :
    T.S.scalar (leftDim (obj W)) = ((I-1 : ℝ) : ℂ) := by
  rw [dimension,h,sq_sqrt hi]

theorem nonzero : ¬ IsZero (obj W) := by
  intro h
  have e := dimension W
  rw [← leftTrace_id, (IsZero.iff_id_eq_zero _).mp h, leftTrace_zero, map_zero] at e
  have e' : 0 = (2*cosh u)^2-1 := by exact_mod_cast e
  nlinarith [one_le_cosh u, sq_nonneg (cosh u - 1)]

theorem rank {s : ℕ} (h : W.First s) (hs : 2 ≤ s) :
    Module.finrank ℂ (obj W ⟶ obj W) = 1 := by
  let := W.simpleSeed true
  have e := h.1 2 hs
  unfold ShadedTower.box FirstSplit.rank at e
  rw [(Linear.homCongr ℂ (split W) (split W)).finrank_eq,
    finrank_hom_biprod,finrank_homTo_biprod,finrank_homTo_biprod,
    finrank_endomorphism_simple_eq_one] at e
  have e₂ : catalan 2 = 2 := by norm_num [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
  have : Nontrivial (obj W ⟶ obj W) :=
    ⟨⟨𝟙 (obj W),0,fun h => nonzero W ((IsZero.iff_id_eq_zero _).mpr h)⟩⟩
  have p : 0 < Module.finrank ℂ (obj W ⟶ obj W) := Module.finrank_pos
  omega

theorem simple {s : ℕ} (h : W.First s) (hs : 2 ≤ s) : Simple (obj W) := by
  refine simple_of_idempotent_eq_zero_or_id (nonzero W) (fun e he => ?_) ?_
  · have hn : 𝟙 (obj W) ≠ 0 := fun h => nonzero W ((IsZero.iff_id_eq_zero _).mpr h)
    obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ hn).mp (rank W h hs) e
    rw [Linear.smul_comp,Linear.comp_smul,Category.id_comp,smul_smul] at he
    have hmul : c * c = c := smul_left_injective ℂ hn he
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by rw [mul_sub,hmul,mul_one,sub_self]) with h0 | h1
    · simp [h0]
    · simp [sub_eq_zero.mp h1]
  · intro Y f _
    let := SplitMonoCategory.isSplitMono_of_mono f
    exact ⟨retraction f, by simp⟩


end SpectralBounds.Spectral.SecondSimple


namespace SpectralBounds.Spectral
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti TauCeti.SplitK0
variable {C : Type} [SmallCategory C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts

omit [IsFiniteSemisimpleCategory C] in
private theorem class_pow (X : C) (n : ℕ) :
    (SplitK0.of (tensorPow X n) : SplitK0 C) = (SplitK0.of X)^n := by
  induction n with
  | zero => rw [pow_zero,one_def,tensorPow_zero]
  | succ n ih => rw [pow_succ',tensorPow_succ,← of_mul_of,ih]

/-- Deleting unit factors from words in the direct sum of the unit and a fixed object
gives the same set of simple summands as the powers of that object. -/
theorem occurs_in_power_of_occurs_in_biprod_power {X Y : C} (e : Y ≅ (𝟙_ C) ⊞ X)
    {p : SimpleClasses C} {n : ℕ} (h : simpleMultiplicities (tensorPow Y n) p ≠ 0) :
    ∃ j ≤ n, simpleMultiplicities (tensorPow X j) p ≠ 0 := by
  classical
  by_contra! H
  have he : (SplitK0.of Y : SplitK0 C) = 1 + SplitK0.of X := by
    rw [(SplitK0.of_eq_of_iff_nonempty_iso _ _).mpr ⟨e⟩,of_biprod,one_def]
  have hsum : (SplitK0.of (tensorPow Y n) : SplitK0 C) =
      ∑ j ∈ Finset.range (n+1), n.choose j • SplitK0.of (tensorPow X j) := by
    rw [class_pow,he,add_comm,(Commute.one_right (SplitK0.of X)).add_pow]
    simp only [one_pow,mul_one,← nsmul_eq_mul',class_pow]
  have z : (simpleBasis C).repr (SplitK0.of (tensorPow Y n)) p = 0 := by
    change FunLike.evalLinearMap ℤ (SimpleClasses C →₀ ℤ) p
      ((simpleBasis C).repr (SplitK0.of (tensorPow Y n))) = 0
    rw [hsum,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [FunLike.evalLinearMap_apply]
    rw [map_nsmul,smul_apply,simpleBasis_repr_of,Finsupp.mapRange_apply,
      H j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),Nat.cast_zero,smul_zero]
  rw [simpleBasis_repr_of,Finsupp.mapRange_apply,← Nat.cast_zero (R := ℤ),
    Int.natCast_inj] at z
  exact h z


end SpectralBounds.Spectral
