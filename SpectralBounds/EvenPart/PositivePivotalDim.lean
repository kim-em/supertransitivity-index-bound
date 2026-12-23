module
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusPerron

/-! In a complex fusion category with nonnegative real pivotal dimensions,
the pivotal dimension character is the Frobenius–Perron character. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti TauCeti.SplitK0
variable {C : Type} [SmallCategory C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Finite (SimpleClasses C)]

omit [MonoidalLinear ℂ C] in
theorem character_eq_frobeniusPerron (ψ : SplitK0 C →+* ℂ)
    (hr : ∀ x, (ψ (simpleBasis C x)).im = 0)
    (hp : ∀ x, 0 ≤ (ψ (simpleBasis C x)).re) (a : SplitK0 C) :
    ψ a = (SplitK0.frobeniusPerronChar ℂ C a : ℂ) := by
  classical
  let := Fintype.ofFinite (SimpleClasses C)
  have him (z : SplitK0 C) : (ψ z).im = 0 := by
    rw [← (simpleBasis C).sum_repr z, map_sum, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro x _
    rw [map_zsmul, Complex.im_zsmul, hr, smul_zero]
  let ψR : SplitK0 C →+* ℝ := {
    toFun z := (ψ z).re
    map_one' := by rw [map_one,Complex.one_re]
    map_mul' z w := by simp only [map_mul,Complex.mul_re,him,zero_mul,sub_zero]
    map_zero' := by rw [map_zero,Complex.zero_re]
    map_add' z w := by rw [map_add,Complex.add_re] }
  have hψ : ψR = SplitK0.frobeniusPerronChar ℂ C :=
    SplitK0.eq_frobeniusPerronChar ℂ hp
  apply Complex.ext
  · exact congrArg (fun f : SplitK0 C →+* ℝ => f a) hψ
  · simp only [him,Complex.ofReal_im]

variable [PivotalCategory C]

theorem leftDim_eq_frobeniusPerronDim
    (hl : ∀ x : SimpleClasses C, ∃ d : ℝ, 0 ≤ d ∧ leftDim x.repr = (d : ℂ) • 𝟙 _)
    (X : C) : leftDim X = (frobeniusPerronDim ℂ X : ℂ) • 𝟙 _ := by
  have H (x : SimpleClasses C) : ∃ d : ℝ, 0 ≤ d ∧
      leftDimChar ℂ C (simpleBasis C x) = (d : ℂ) := by
    obtain ⟨d,hd,h⟩ := hl x
    refine ⟨d,hd,?_⟩
    apply smul_left_injective ℂ (id_ne_zero (𝟙_ C))
    change leftDimChar ℂ C (simpleBasis C x) • 𝟙 (𝟙_ C) = _
    rwa [simpleBasis_apply,leftDimChar_of_smul_id]
  have hr (x : SimpleClasses C) : (leftDimChar ℂ C (simpleBasis C x)).im = 0 := by
    obtain ⟨d,_,h⟩ := H x
    rw [h,Complex.ofReal_im]
  have hp (x : SimpleClasses C) : 0 ≤ (leftDimChar ℂ C (simpleBasis C x)).re := by
    obtain ⟨d,hd,h⟩ := H x
    rwa [h,Complex.ofReal_re]
  rw [← SplitK0.frobeniusPerronChar_of,← character_eq_frobeniusPerron _ hr hp,
    leftDimChar_of_smul_id]


end SpectralBounds.Spectral
