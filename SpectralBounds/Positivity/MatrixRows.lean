module
public import SpectralBounds.Positivity.CyclicMatrix

/-! Construct the three strip rows directly from simple-block coordinates. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.Triangle
open CategoryTheory MonoidalCategory TauCeti Matrix Real
open scoped Classical
variable {ι : Type}
  (S : Strips ι)

namespace Strips

def oneIndex (p : ι) : Fin (S.mult (S.obj p) p) :=
  ⟨0,by simp [Words.mult,Words.obj,simpleMultiplicities_simple,SimpleClasses.classOf_repr]⟩

def projection (A : S.C) (p : ι) (i : Fin (S.mult A p)) : A ⟶ S.obj p :=
  S.mat.symm (singleBlock ⟨p,i,S.oneIndex p⟩)

theorem projection_comp (A B : S.C) (p : ι) (i : Fin (S.mult A p)) (j : Fin (S.mult B p)) :
    S.projection A p i ≫ dagger (S.projection B p j) =
      (S.mat (X := A) (Y := B)).symm (singleBlock ⟨p,i,j⟩) := by
  apply (S.mat (X := A) (Y := B)).injective
  rw [LinearEquiv.apply_symm_apply]
  ext z r t
  rw [S.comp,S.adjoint,projection,projection,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  by_cases hz : z = p
  · subst z
    simp [Matrix.mul_apply,singleBlock,ite_and]
    split_ifs <;> rfl
  · have ne {a b : ι → ℕ} (i : Fin (a z)) (j : Fin (b z))
        (u : Fin (a p)) (v : Fin (b p)) :
        (⟨z,i,j⟩ : UnitIndex a b) ≠ ⟨p,u,v⟩ := fun h => hz (congrArg Sigma.fst h)
    simp [Matrix.mul_apply,singleBlock,ne]

def scaled (A : S.C) (p : ι) (i : Fin (S.mult A p)) :=
  ((√(√(S.d p)) : ℂ)⁻¹) • S.projection A p i

theorem scaled_comp (A B : S.C) (p : ι) (i : Fin (S.mult A p)) (j : Fin (S.mult B p)) :
    S.scaled A p i ≫ dagger (S.scaled B p j) =
      (√(S.d p) : ℂ)⁻¹ • (S.mat (X := A) (Y := B)).symm (singleBlock ⟨p,i,j⟩) := by
  rw [scaled,scaled,dagger_smul,Linear.smul_comp,Linear.comp_smul,S.projection_comp,
    smul_smul,Complex.star_def,map_inv₀,Complex.conj_ofReal,← sq,inv_pow,
    ← Complex.ofReal_pow,sq_sqrt (sqrt_nonneg _)]

def rowOf {a b p : ι} (f : S.obj a ⊗ S.left b ⟶ S.obj p) : S.Row [p] a b :=
  rightBend _ _ (S.obj b) f

theorem crossing_row {a b x y p : ι} (f : S.obj a ⊗ S.left b ⟶ S.obj p)
    (g : S.obj x ⊗ S.left y ⟶ S.obj p) :
    S.crossing (S.rowOf f) (S.rowOf g) =
      turnRect (S.obj a) (S.left b) (S.obj x) (S.obj y) (g ≫ dagger f) := by
  rw [crossing,rowOf,rowOf,S.turn_one,turnRect_comp]
  rfl

def leg (a b : ι) : Leg S a b where
  row p i := S.rowOf (S.scaled _ p i)

def rotation (a b x y : ι) : (S.leg a b).Rotation (S.leg x y) where
  bend := turnRect (S.obj a) (S.left b) (S.obj x) (S.obj y)
  isometry f g := turnRect_trace S.scalar S.balance (S.cap (S.obj a)) (S.cup (S.obj y)) f g
  glue i := by
    unfold Leg.crossed
    simp only [leg,S.crossing_row,S.scaled_comp]

end Strips
end SpectralBounds.Spectral.Triangle
