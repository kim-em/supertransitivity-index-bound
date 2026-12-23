module
public import SpectralBounds.Rotation.Rotation
public import TauCeti.Algebra.TemperleyLieb.Category.MarkovTrace
public import TauCeti.Algebra.TemperleyLieb.Category.Symmetry
import TauCeti.Algebra.TemperleyLieb.Category.Presentation
import TauCeti.Algebra.TemperleyLieb.PathModel.PathGraph

/-! Bend the actual endomorphism algebra of an alternating word.
The Markov trace and the Catalan dimension identify it with the
diagram algebra. Transport its canonical diagram basis to invariants. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Rotation
open CategoryTheory MonoidalCategory TauCeti TauCeti.TemperleyLieb Spectral Real
open scoped Classical
variable {ι : Type} {T : Triangle.Cups ι} {s : ℕ} {u I : ℝ}
  {Γ : DimensionGraph ι (2*cosh u)} {j : ℕ}

abbrev ambient (W : WordGraph T Γ s) (j : ℕ) :=
  FirstSplit.power T (W.strand true 0) j

abbrev diagrams (δ : ℝ) (j : ℕ) := (TLCat.of j : TLCat ℂ (δ : ℂ)) ⟶ TLCat.of j

def rotatePair {δ : ℝ} (x : diagrams δ j) :=
  (TLCat.rotateHom j j) ((TLCat.rotateHom j j) x)

structure Box (W : WordGraph T Γ s) (G : Generator I) (j : ℕ) where
  act : TLAlg ℂ (↑(2*cosh u : ℝ)) j →ₐ[ℂ] CategoryTheory.End (ambient W j)
  preserve : ∀ x, T.S.scalar (leftTrace (act x).asHom) = TLAlg.trace ℂ _ j x
  bend : CategoryTheory.End (ambient W j) ≃ₗ[ℂ] (𝟙_ G.V ⟶ tensorPow (pair G) (j-1+1))
  turn : ∀ x : diagrams (2*cosh u) j,
    frobeniusSchurRotate (pair G) (j-1) (bend (act (CategoryTheory.End.of x))) =
      bend (act (CategoryTheory.End.of (rotatePair x)))

namespace Box
variable {W : WordGraph T Γ s} {G : Generator I} (P : Box W G j)

theorem faithful : Function.Injective P.act := by
  let δ := 2*cosh u
  have hd : 2 ≤ δ := le_mul_of_one_le_right (by norm_num) (one_le_cosh _)
  let τ (k : ℕ) := (TLAlg.trace ℂ (δ : ℂ) k).comp (toTLAlg ℂ (δ : ℂ) k).toLinearMap
  have tr : IsMarkovTrace ℂ (δ : ℂ) τ := isMarkovTrace_trace_comp_toTLAlg
  intro x y h
  let e := presentedTLEquiv ℂ (δ : ℂ) j
  suffices t : e.symm (x-y) ∈ (τ j).traceRadical (tr.map_mul_comm j) by
    rw [tr.traceRadical_eq_bot_of_two_le hd j,Ideal.mem_bot] at t
    exact sub_eq_zero.mp (e.symm.injective (t.trans (map_zero _).symm))
  rw [LinearMap.mem_traceRadical]
  intro z
  change TLAlg.trace ℂ (δ : ℂ) j (toTLAlg ℂ (δ : ℂ) j (e.symm (x-y) * z)) = 0
  rw [← presentedTLEquiv_apply]
  change TLAlg.trace ℂ (δ : ℂ) j (e (e.symm (x-y) * z)) = 0
  rw [map_mul,e.apply_symm_apply,← P.preserve,map_mul,map_sub,h,sub_self,zero_mul]
  change T.S.scalar (leftTrace (0 : ambient W j ⟶ ambient W j)) = 0
  simp

def equivalence (hj : j ≤ s) :
    diagrams (2*cosh u) j ≃ₗ[ℂ] (𝟙_ G.V ⟶ tensorPow (pair G) (j-1+1)) := by
  letI : FiniteDimensional ℂ (CategoryTheory.End (ambient W j)) :=
    CategoryTheory.End.linearEquiv.symm.finiteDimensional
  let f := P.act.toLinearMap.comp CategoryTheory.End.linearEquiv.symm.toLinearMap
  have i : Function.Injective f := P.faithful.comp CategoryTheory.End.linearEquiv.symm.injective
  have d : Module.finrank ℂ (diagrams (2*cosh u) j) =
      Module.finrank ℂ (CategoryTheory.End (ambient W j)) := by
    rw [TLCat.finrank_hom_self,CategoryTheory.End.linearEquiv.finrank_eq]
    exact (W.initial j hj).symm
  exact (LinearEquiv.ofBijective f ⟨i,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp i⟩).trans P.bend

def matching (hj : j ≤ s) : Module.Basis (PlanarMatching (2*j)) ℂ
    (𝟙_ G.V ⟶ tensorPow (pair G) (j-1+1)) :=
  ((TLCat.diagBasis (TLCat.of j) (TLCat.of j)).map (P.equivalence hj)).reindex
    (PlanarMatching.cast (two_mul j)).symm

theorem permute (hj : j ≤ s) (x : PlanarMatching (2*j)) :
    frobeniusSchurEnd ℂ (pair G) (j-1) (P.matching hj x) = P.matching hj (shift j x) := by
  rw [congrFun (coe_frobeniusSchurEnd ℂ (pair G) (j-1)) _]
  simp only [matching,Module.Basis.reindex_apply,Equiv.symm_symm,Module.Basis.map_apply]
  refine (P.turn (TLCat.diagBasis _ _ (PlanarMatching.cast (two_mul j) x))).trans ?_
  unfold rotatePair shift
  rw [TLCat.rotateHom_diagBasis,TLCat.rotateHom_diagBasis,Equiv.trans_apply,
    PlanarMatching.cast_rotate,PlanarMatching.cast_rotate]
  rfl

def basis (hj : j ≤ s) : MatchingBasis G j where
  matching := P.matching hj
  rotate := by
    ext x y
    rw [LinearMap.toMatrix_apply,P.permute,Module.Basis.repr_self]
    simp [turnMatrix,Matrix.one_apply,Finsupp.single_apply]

end Box
end SpectralBounds.Arithmetic.Rotation
