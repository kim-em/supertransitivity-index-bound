module
public import SpectralBounds.Tower.Shading

/-! A single shaded strand dimension determines the entire loop.
The two unit summands see the same value since U is self-dual
and passes from one side to the other. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.RootPair
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti TauCeti.SplitK0
variable {ι : Type} {T : Triangle.Cups ι} (W : RootPair T)

theorem source_loop (b : Bool) :
    W.shade b ≫ rightDim T.U = rightDim (W.seed b ⊗ T.U) := by
  rw [← rightTrace_id,← rightTrace_scalar_whiskerRight_comp,Category.comp_id,
    rightTrace_comm,Category.assoc,Iso.hom_inv_id,Category.comp_id,shade,comp_whiskerRight,
    rightTrace_comm,← comp_whiskerRight,W.retract,id_whiskerRight,rightTrace_id]

theorem target_loop (b : Bool) :
    leftDim T.U ≫ W.shade b = leftDim (T.U ⊗ W.seed b) := by
  rw [← leftTrace_id,← leftTrace_comp_whiskerLeft_scalar,Category.id_comp,
    leftTrace_comm,Category.assoc,Iso.hom_inv_id,Category.comp_id,shade,whiskerLeft_comp,
    leftTrace_comm,← whiskerLeft_comp,W.retract,whiskerLeft_id,leftTrace_id]

theorem same_loop (odd : ∀ b, IsZero ((W.seed b ⊗ T.U) ⊗ W.seed b)) (b : Bool) :
    T.S.scalar (W.shade b ≫ rightDim T.U) =
      T.S.scalar (W.shade (!b) ≫ rightDim T.U) := by
  have e := W.cross_of_odd odd b
  rw [of_mul_of,of_mul_of] at e
  have eq : simpleMultiplicities (W.seed b ⊗ T.U) =
      simpleMultiplicities (T.U ⊗ W.seed (!b)) := by
    ext r
    have h := congrArg (fun a => (simpleBasis T.S.C).repr a r) e
    simpa only [simpleBasis_repr_of,Finsupp.mapRange_apply,Int.natCast_inj] using h
  rw [W.source_loop,← leftTrace_unit (W.shade (!b) ≫ rightDim T.U),leftTrace_comm,
    leftTrace_unit,← leftDim_rightDual T.U,leftDim_congr T.selfDual,W.target_loop,
    ← rightTrace_id,← T.S.balance,← leftTrace_id,← WordGraph.dimension_sum T,
    ← WordGraph.dimension_sum T]
  simp only [Triangle.Words.support,Triangle.Words.mult,eq]

theorem loop_value {c : ℂ} (hs : ∀ b, Simple (W.seed b))
    (odd : ∀ b, IsZero ((W.seed b ⊗ T.U) ⊗ W.seed b))
    (hc : T.S.scalar (leftTrace (𝟙 (W.seed true ⊗ T.U))) = c) :
    rightDim T.U = c • 𝟙 _ := by
  have one : T.S.scalar (W.shade true ≫ rightDim T.U) = c := by
    rw [W.source_loop,← rightTrace_id,← T.S.balance,hc]
  have both (b : Bool) : T.S.scalar (W.shade b ≫ rightDim T.U) = c := by
    cases b
    · exact (W.same_loop odd true).symm.trans one
    · exact one
  have scalar (b : Bool) (f : W.seed b ⟶ W.seed b) : ∃ c : ℂ, c • 𝟙 _ = f := by
    let := hs b
    exact endomorphism_simple_eq_smul_id ℂ f
  have part (b : Bool) : rightDim T.U ≫ W.shade b = c • W.shade b := by
    have eq : T.S.scalar (rightDim T.U ≫ W.shade b) = c := by
      rw [← leftTrace_unit (rightDim T.U ≫ W.shade b),leftTrace_comm,leftTrace_unit,both]
    exact (W.on_shade scalar (by rw [Category.assoc,W.idem] :
      (rightDim T.U ≫ W.shade b) ≫ W.shade b = _)).trans (by rw [eq])
  calc
    _ = rightDim T.U ≫ (W.shade true + W.shade false) := by rw [W.partition,Category.comp_id]
    _ = _ := by rw [Preadditive.comp_add,part,part,← smul_add,W.partition]

end SpectralBounds.Spectral.RootPair
