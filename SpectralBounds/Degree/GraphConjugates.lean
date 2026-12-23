module
public import SpectralBounds.Spectrum.GraphComparison
public import SpectralBounds.Index.FiniteDepth
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Linarith

/-! Conjugates of the index from the integer matrix of squared adjacency. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Polynomial Real

variable {ι H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : Triple ι H} {s : ℕ} {u : ℝ}
  {B : Strands T s u} {G : DimensionGraph ι (2*cosh u)}
  [Field L] [NumberField L] [Algebra L ℂ] {x : L}

theorem integral_matrix_conjugates {J : Type*} [Fintype J] [DecidableEq J] (M : Matrix J J ℤ)
    (hx : algebraMap L ℂ x ∈ spectrum ℂ (M.map (algebraMap ℤ ℂ))) :
    IsIntegral ℤ x ∧ ∀ τ : L ≃ₐ[ℚ] L,
      algebraMap L ℂ (τ x) ∈ spectrum ℂ (M.map (algebraMap ℤ ℂ)) := by
  have he (z : L) : algebraMap L ℂ z ∈ spectrum ℂ (M.map (algebraMap ℤ ℂ)) ↔
      aeval z M.charpoly = 0 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,IsRoot.def,Matrix.charpoly_map,
      eval_map_algebraMap,aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap L ℂ).injective]
  have hz := (he x).mp hx
  refine ⟨⟨M.charpoly,M.charpoly_monic,hz⟩,fun τ => (he _).mpr ?_⟩
  change aeval ((τ.restrictScalars ℤ) x) M.charpoly = 0
  rw [aeval_algHom_apply,hz,map_zero]

theorem Model.conjugates (M : Model B G) (hs : 1 ≤ s)
    (hu : 0 ≤ u) {I : ℝ} (hI : 0 < I) (hx : algebraMap L ℂ x = I)
    (eq : 2*cosh u = √I) (top : √I ∈ spectrum ℝ M.A)
    {J : Type*} [Fintype J] [DecidableEq J] (C : Matrix J J ℤ)
    (mat : spectrum ℂ (C.map (algebraMap ℤ ℂ)) = spectrum ℂ (M.A^2)) :
    IsIntegral ℤ x ∧ ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x → ∃ t : ℝ,
      algebraMap L ℂ (τ x) = (↑(t^2) : ℂ) ∧
      (2 < |t| → ∃ v, 0 ≤ v ∧ v < u ∧ |t| = 2*cosh v ∧ Nonempty (ProductState ι u v s)) := by
  rw [spectrum.map_pow,← M.ha.spectrumRestricts.algebraMap_image,Set.image_image] at mat
  have htop : algebraMap L ℂ x ∈ spectrum ℂ (C.map (algebraMap ℤ ℂ)) := by
    rw [mat,hx]
    exact ⟨√I,top,by simp [← Complex.ofReal_pow,sq_sqrt hI.le]⟩
  obtain ⟨hint,hconj⟩ := integral_matrix_conjugates C htop
  refine ⟨hint,fun τ hτ => ?_⟩
  have hz := hconj τ
  rw [mat] at hz
  obtain ⟨t,ht,he⟩ := hz
  have h : algebraMap L ℂ (τ x) = (↑(t^2) : ℂ) := by simpa using he.symm
  refine ⟨t,h,M.state hs hu t ht ?_⟩
  intro heq
  apply hτ
  apply (algebraMap L ℂ).injective
  rw [h,hx,← sq_abs,heq,eq,sq_sqrt hI.le]

variable [Fintype ι]

def coordinates (ι : Type*) [Fintype ι] : Space ι ℂ ≃ₗ[ℂ] (ι → ℂ) where
  toFun w := w
  invFun w := ⟨w, (memℓp_zero (Set.toFinite _)).of_exponent_ge zero_le⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Model.matrix [DecidableEq ι] (M : Model B G) :
    ∃ C : Matrix ι ι ℤ, spectrum ℂ (C.map (algebraMap ℤ ℂ)) = spectrum ℂ (M.A^2) := by
  let e := coordinates ι
  let := e.symm.finiteDimensional
  let E := ((Module.End.toContinuousLinearMap (𝕜 := ℂ) (Space ι ℂ)).symm.trans
    (e.conjAlgEquiv ℂ)).trans LinearMap.toMatrixAlgEquiv'
  let Z : Matrix ι ι ℤ := Matrix.of fun i j =>
    ∑ k, if G.target i k = j then (1 : ℤ) else 0
  have hZ : Z.map (algebraMap ℤ ℂ) = E M.A := by
    ext i j
    change algebraMap ℤ ℂ (∑ k, if G.target i k = j then (1 : ℤ) else 0) =
      M.A (e.symm (Pi.single j 1)) i
    rw [M.adj,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = (Pi.single j (1:ℂ) : ι → ℂ) (G.target i k)
    simp [Pi.single_apply]
  exact ⟨Z^2,by rw [Matrix.map_pow,hZ,← map_pow,AlgEquiv.spectrum_eq]⟩

theorem Model.top [Nonempty ι] (M : Model B G) : 2*cosh u ∈ spectrum ℝ M.A := by
  let w := (coordinates ι).symm (fun i => (G.d i : ℂ))
  have hw : w ≠ 0 := by
    intro e
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi : (G.d i : ℂ) = 0 := DFunLike.congr_fun e i
    have hz : G.d i = 0 := by exact_mod_cast hi
    linarith [G.lower i]
  have he : M.A w = (2*cosh u) • w := by
    apply lp.ext
    funext i
    rw [M.adj]
    change (∑ j, (G.d (G.target i j) : ℂ)) = (2*cosh u) • (G.d i : ℂ)
    rw [← Complex.ofReal_sum,G.dim,Complex.ofReal_mul,Complex.real_smul]
  rw [spectrum.mem_iff]
  rintro ⟨U,hU⟩
  have hu : (U.val : Space ι ℂ →L[ℂ] Space ι ℂ) w = 0 := by
    rw [hU,Algebra.algebraMap_eq_smul_one]
    change (2*cosh u) • w - M.A w = 0
    rw [he,sub_self]
  apply hw
  calc
    w = (U.inv * U.val) w := by rw [U.inv_val]; rfl
    _ = U.inv (U.val w) := rfl
    _ = 0 := by rw [hu,map_zero]

end SpectralBounds.Spectral

namespace SpectralBounds.Arithmetic
open Real Spectral IntermediateField

/-- A finite graph model plus the indicator and cyclotomic inputs supplies
all the data for both finite-depth index estimates. -/
theorem FiniteDepth.of_model {I u : ℝ} {k : ℕ}
    {J H : Type} [Fintype J] [Nonempty J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Triple J H} {B : Strands T k u} {G : DimensionGraph J (2*cosh u)}
    (M : Model B G) (hu : 0 ≤ u) (eq : 2*cosh u = √I)
    (classification : 29 ≤ k → 21/4 ≤ I)
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {N : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ L]
    {ι : Type} [Fintype ι] {x : L} (D : TwistData ι N k (I-1))
    (hd : (if I ≤ 60 then 2 * primorial 96 else primorial ⌈164/100*I⌉₊) ∣ N)
    (hI : algebraMap L ℂ x = I)
    (field : ∀ i, ∃ w : L, w ∈ ℚ⟮x⟯ ∧ algebraMap L ℂ w = (D.w i : ℂ)) :
    FiniteDepth I k where
  classification := classification
  data hk := by
    classical
    obtain ⟨C,hC⟩ := M.matrix
    obtain ⟨hx,hconj⟩ := M.conjugates (by omega) hu (by linarith [classification hk]) hI eq
      (eq ▸ M.top) C hC
    exact ⟨L,inferInstance,inferInstance,inferInstance,N,inferInstance,inferInstance,ι,J,
      inferInstance,u,x,D,hd,hx,hI,field,hu,eq,hconj⟩
