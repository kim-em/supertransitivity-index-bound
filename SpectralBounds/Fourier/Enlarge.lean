module
public import SpectralBounds.Degree.GraphConjugates
public import SpectralBounds.Positivity.Reassociate
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The conductor of the field of the index and the twist exponent can
be given independently. Auxiliary divisibility is obtained by enlargement. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Real Spectral IntermediateField

def TwistData.enlarge {ι : Type} [Fintype ι] {m n k : ℕ} {d : ℝ}
    (D : TwistData ι m k d) (h : m ∣ n) : TwistData ι n k d where
  θ := D.θ
  root i := by obtain ⟨a,rfl⟩ := h; rw [pow_mul,D.root,one_pow]
  w := D.w
  pos := D.pos
  total := D.total
  first := D.first
  higher := D.higher

theorem FiniteDepth.of_twists {I u : ℝ} {k : ℕ}
    {J H : Type} [Fintype J] [Nonempty J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Triple J H} {B : Strands T k u} {G : DimensionGraph J (2*cosh u)}
    (M : Model B G) (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    (classification : 29 ≤ k → 21/4 ≤ I)
    {c m : ℕ} [NeZero c] [NeZero m]
    (K : IntermediateField ℚ ℂ) [IsCyclotomicExtension {c} ℚ K] (hi : (I : ℂ) ∈ K)
    {ι : Type} [Fintype ι] (D : TwistData ι m k (I-1))
    (field : ∀ i, (D.w i : ℂ) ∈ ℚ⟮(I : ℂ)⟯) : FiniteDepth I k := by
  let a := if I ≤ 60 then 2 * primorial 96 else primorial ⌈164/100*I⌉₊
  have ha : a ≠ 0 := by
    unfold a
    split
    · exact mul_ne_zero (by decide) (primorial_ne_zero _)
    · exact primorial_ne_zero _
  let n := c * m * a
  have hn : n ≠ 0 := mul_ne_zero (mul_ne_zero (NeZero.ne _) (NeZero.ne _)) ha
  let : NeZero n := ⟨hn⟩
  let L := ℚ⟮Complex.exp (2 * π * Complex.I / n)⟯
  have : IsCyclotomicExtension {n} ℚ L :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n ℚ ℂ L (Complex.isPrimitiveRoot_exp n hn)).mpr rfl
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finite_of_singleton n ℚ L
  have : NumberField L := {}
  have h : K ≤ L := IntermediateField.isCyclotomicExtension_le_of_dvd ℚ ℂ c n K L
    (dvd_mul_of_dvd_left (dvd_mul_right c m) a : c ∣ n)
  let x : L := ⟨I,h hi⟩
  have hm : m ∣ n := dvd_mul_of_dvd_left (dvd_mul_left m c) a
  refine FiniteDepth.of_model M hu eq classification (x := x) (D.enlarge hm)
    (dvd_mul_left a (c*m)) rfl ?_
  intro i
  have t : (D.w i : ℂ) ∈ lift ℚ⟮x⟯ := by
    rw [lift_adjoin_simple]
    exact field i
  exact t
