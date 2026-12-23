module
public import SpectralBounds.Tower.WordGraph

/-! The edges out of x are individual copies of simples in x ⊗ U.
The dimension equation is a partial trace of the identity. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.Triangle.Cups
open CategoryTheory MonoidalCategory TauCeti Finset Real
open scoped Classical
variable {ι : Type} (T : Cups ι) {δ : ℝ}

abbrev Out (x : ι) :=
  Σ y : T.S.support (T.S.obj x ⊗ T.U), Fin (T.S.mult (T.S.obj x ⊗ T.U) y.val)

def endpoint (x : ι) (i : Fin (Fintype.card (T.Out x))) : ι :=
  ((Fintype.equivFin (T.Out x)).symm i).1.val

theorem sum_out {M : Type*} [AddCommMonoid M] (x : ι) (f : ι → M) :
    ∑ i, f (T.endpoint x i) =
    ∑ y ∈ T.S.support (T.S.obj x ⊗ T.U), T.S.mult (T.S.obj x ⊗ T.U) y • f y := by
  let X := T.S.obj x ⊗ T.U
  calc
    _ = ∑ i : T.Out x, f i.1.val :=
      Fintype.sum_equiv (Fintype.equivFin (T.Out x)).symm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [sum_const,card_univ,Fintype.card_fin]
      exact sum_attach (T.S.support X) (fun y => T.S.mult X y • f y)

theorem edge_count (x y : ι) :
    #{i | T.endpoint x i = y} = T.S.mult (T.S.obj x ⊗ T.U) y := by
  have h := T.sum_out x (fun z => if z = y then (1 : ℕ) else 0)
  simp only [sum_boole,smul_eq_mul] at h
  by_cases z : T.S.mult (T.S.obj x ⊗ T.U) y = 0 <;> simpa [T.S.mem,z] using h

theorem perron (loop : rightDim T.U = (δ : ℂ) • 𝟙 _) (x : ι) :
    ∑ i, T.S.d (T.endpoint x i) = δ * T.S.d x := by
  rw [T.sum_out]
  simp only [nsmul_eq_mul]
  apply Complex.ofReal_injective
  rw [WordGraph.dimension_sum T,T.S.balance,rightTrace_id,rightDim_tensor_eq_comp _ T.U,
    loop,Linear.comp_smul,Category.comp_id,map_smul,smul_eq_mul,← rightTrace_id,
    ← T.S.balance,T.S.size,Complex.ofReal_mul]
  simp only [loop,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight,whiskerLeft_id,Linear.smul_comp,Linear.comp_smul,Category.id_comp,Iso.inv_hom_id]

def graph (lower : ∀ x, 1 ≤ T.S.d x) (loop : rightDim T.U = (δ : ℂ) • 𝟙 _) :
    DimensionGraph ι δ where
  d := T.S.d
  lower := lower
  rank x := Fintype.card (T.Out x)
  target := T.endpoint
  dim := T.perron loop

end SpectralBounds.Spectral.Triangle.Cups
