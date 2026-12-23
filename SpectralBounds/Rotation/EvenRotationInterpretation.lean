module
public import SpectralBounds.Rotation.EvenRotationPivotal
public import SpectralBounds.Rotation.EvenRotationProjection

/-! An interpretation of the ordinary diagram category extends to the
linear Temperley–Lieb category because a closed circle has value δ. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Arithmetic.Rotation.MonoidalInterpretation
open CategoryTheory MonoidalCategory TauCeti ExactPairing
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal
open Spectral EvenCorner Real

theorem add_circle {n m : ℕ} (x : PlanarMatching (n+m)) (c : ℕ) :
    (ρ_ (TLDiagCat.of n)).inv ≫ TLDiagCat.of n ◁ TLDiagCat.circle ≫
      (ρ_ (TLDiagCat.of n)).hom ≫ (TLDiagCat.Hom.mk ⟨x,c⟩ : TLDiagCat.of n ⟶ TLDiagCat.of m) =
      TLDiagCat.Hom.mk ⟨x,c+1⟩ := by
  rw [TLDiagCat.rightUnitor_inv,TLDiagCat.rightUnitor_hom]
  erw [Category.id_comp,Category.id_comp]
  have h : (TLDiagCat.of n ◁ TLDiagCat.circle) =
      (TLDiagCat.Hom.mk ⟨PlanarMatching.nested n,1⟩ : TLDiagCat.of n ⟶ TLDiagCat.of n) := by
    apply TLDiagCat.hom_ext
    rw [TLDiagCat.diagram_whiskerLeft,TLDiagCat.diagram_circle]
    apply TLDiagram.ext
    · rw [TLDiagram.matching_tensor_zero,TLDiagram.matching_id]
    · rw [TLDiagram.circles_tensor,TLDiagram.circles_id]
      rfl
  rw [h]
  apply TLDiagCat.hom_ext
  change ((⟨PlanarMatching.nested n,1⟩ : TLDiagram n n).comp ⟨x,c⟩) = ⟨x,c+1⟩
  have hi := TLDiagram.id_comp (⟨x,c⟩ : TLDiagram n m)
  apply TLDiagram.ext
  · simpa only [TLDiagram.matching_comp,TLDiagram.matching_id] using congrArg TLDiagram.matching hi
  · have hc := congrArg TLDiagram.circles hi
    rw [TLDiagram.circles_comp,TLDiagram.circles_id,Nat.zero_add,TLDiagram.matching_id] at hc
    change c + PlanarMatching.glueMiddleCircles n ((PlanarMatching.nested n).append x) = c at hc
    rw [TLDiagram.circles_comp]
    change 1 + c + PlanarMatching.glueMiddleCircles n ((PlanarMatching.nested n).append x) = c+1
    omega

variable {J : Type} (T : Triangle.Cups J)
variable (F : TLDiagCat ⥤ T.S.C) [F.Monoidal] (e : F.obj (TLDiagCat.of 1) ≅ T.U)
variable {d : ℂ}

theorem circle_scalar (hEval : letI := strandPairing T; SendsSelfDuality F T.U e)
    (loop : rightDim T.U = d • 𝟙 _) (hsym : (transposed T).inv = T.selfDual.hom) :
    ε F ≫ F.map TLDiagCat.circle ≫ η F = d • 𝟙 _ := by
  let := strandPairing T
  have h := hEval.coevaluation_comp_evaluation
  rw [TLDiagCat.coevaluation_one,TLDiagCat.evaluation_one,TLDiagCat.cup_comp_cap] at h
  exact h.trans (strand_loop T loop hsym)

theorem map_one_more_circle
    (value : ε F ≫ F.map TLDiagCat.circle ≫ η F = d • 𝟙 _)
    {n m : ℕ} (x : PlanarMatching (n+m)) (c : ℕ) :
    F.map (TLDiagCat.Hom.mk ⟨x,c+1⟩ : TLDiagCat.of n ⟶ TLDiagCat.of m) =
      d • F.map (TLDiagCat.Hom.mk ⟨x,c⟩ : TLDiagCat.of n ⟶ TLDiagCat.of m) := by
  rw [← add_circle,Functor.map_comp,Functor.map_comp,Functor.map_comp,
    map_rightUnitor_inv,map_whiskerLeft,map_rightUnitor]
  simp only [Category.assoc]
  let C₀ : TLDiagCat := TLDiagCat.of 0
  let X := F.obj (TLDiagCat.of n)
  let g := F.map (TLDiagCat.Hom.mk ⟨x,c⟩ : TLDiagCat.of n ⟶ TLDiagCat.of m)
  change (ρ_ X).inv ≫ X ◁ ε F ≫ μ F (TLDiagCat.of n) C₀ ≫ δ F (TLDiagCat.of n) C₀ ≫
    X ◁ F.map TLDiagCat.circle ≫ μ F (TLDiagCat.of n) C₀ ≫ δ F (TLDiagCat.of n) C₀ ≫
    X ◁ η F ≫ (ρ_ X).hom ≫ g = d • g
  simp only [μ_δ_assoc]
  rw [← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,Category.assoc,value,
    MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id,Linear.smul_comp,Linear.comp_smul,Category.id_comp,Iso.inv_hom_id_assoc]

def linearInterpretation (hEval : letI := strandPairing T; SendsSelfDuality F T.U e)
    (loop : rightDim T.U = d • 𝟙 _) (hsym : (transposed T).inv = T.selfDual.hom) :
    TLCat ℂ d ⥤ T.S.C :=
  TLCat.liftDiag F (fun x c => map_one_more_circle T F (circle_scalar T F e hEval loop hsym) x c)

instance (hEval : letI := strandPairing T; SendsSelfDuality F T.U e)
    (loop : rightDim T.U = d • 𝟙 _) (hsym : (transposed T).inv = T.selfDual.hom) :
    (linearInterpretation T F e hEval loop hsym).Monoidal :=
  TLCat.instMonoidalLiftDiag (R:=ℂ) (δ:=d) F
    (fun x c => map_one_more_circle T F (circle_scalar T F e hEval loop hsym) x c)

instance (hEval : letI := strandPairing T; SendsSelfDuality F T.U e)
    (loop : rightDim T.U = d • 𝟙 _) (hsym : (transposed T).inv = T.selfDual.hom) :
    (linearInterpretation T F e hEval loop hsym).Additive :=
  TLCat.instAdditiveLiftDiag (R:=ℂ) (δ:=d) F
    (fun x c => map_one_more_circle T F (circle_scalar T F e hEval loop hsym) x c)

instance (hEval : letI := strandPairing T; SendsSelfDuality F T.U e)
    (loop : rightDim T.U = d • 𝟙 _) (hsym : (transposed T).inv = T.selfDual.hom) :
    (linearInterpretation T F e hEval loop hsym).Linear ℂ :=
  TLCat.instLinearLiftDiag (R:=ℂ) (δ:=d) F
    (fun x c => map_one_more_circle T F (circle_scalar T F e hEval loop hsym) x c)

def linearInterpretation_obj (hEval : letI := strandPairing T; SendsSelfDuality F T.U e)
    (loop : rightDim T.U = d • 𝟙 _) (hsym : (transposed T).inv = T.selfDual.hom) :
    (linearInterpretation T F e hEval loop hsym).obj (TLCat.of 1) ≅ T.U := e

theorem linearInterpretation_pairing (hEval : letI := strandPairing T; SendsSelfDuality F T.U e)
    (loop : rightDim T.U = d • 𝟙 _) (hsym : (transposed T).inv = T.selfDual.hom) :
    letI := strandPairing T
    SendsSelfDuality (linearInterpretation T F e hEval loop hsym) T.U
      (linearInterpretation_obj T F e hEval loop hsym) := by
  let := strandPairing T
  let hF {n m : ℕ} (x : PlanarMatching (n+m)) (c : ℕ) :=
    map_one_more_circle T F (circle_scalar T F e hEval loop hsym) x c
  refine ⟨?_,?_⟩
  · change ε F ≫ (TLCat.liftDiag F hF).map (η_ (TLCat.of 1 : TLCat ℂ d) (TLCat.of 1)) =
      η_ T.U T.U ≫ (e.inv ⊗ₘ e.inv) ≫ μ F (TLDiagCat.of 1) (TLDiagCat.of 1)
    erw [← TLCat.linearize_map_coevaluation (R:=ℂ) (δ:=d) (TLDiagCat.of 1),TLCat.liftDiag_map_linearize_map]
    exact hEval.coevaluation
  · change (e.inv ⊗ₘ e.inv) ≫ μ F (TLDiagCat.of 1) (TLDiagCat.of 1) ≫
      (TLCat.liftDiag F hF).map (ε_ (TLCat.of 1 : TLCat ℂ d) (TLCat.of 1)) ≫ η F = ε_ T.U T.U
    erw [← TLCat.linearize_map_evaluation (R:=ℂ) (δ:=d) (TLDiagCat.of 1),TLCat.liftDiag_map_linearize_map]
    exact hEval.evaluation

section Matching
variable {u I : ℝ} {s : ℕ} [Finite J] (W : ShadedTower T u)
variable (initial : W.First s) (hs : 2 ≤ s) (hi : 0 ≤ I) (index : 2*cosh u = √I)
variable (generated : ∀ y : SimpleClasses T.S.C, ∃ n, simpleMultiplicities (tensorPow T.U n) y ≠ 0)

def interpretedMatching (hEval : letI := strandPairing T; SendsSelfDuality F T.U e)
    (hsym : (transposed T).inv = T.selfDual.hom)
    (n : ℕ) (hn : n+1 ≤ s) : MatchingBasis (generator W initial hs hi index generated) (n+1) := by
  let D := linearInterpretation T F e hEval W.loop hsym
  let eD := linearInterpretation_obj T F e hEval W.loop hsym
  have hδ : 2 ≤ 2*cosh u := le_mul_of_one_le_right (by norm_num) (one_le_cosh _)
  have hp := pairPivotal T D eD (linearInterpretation_pairing T F e hEval W.loop hsym) hsym
  exact generatorMatching W D initial hs hi index generated hn (evenProjection W D eD)
    (evenProjection_disk_injective W D eD hδ n) hp

end Matching

end SpectralBounds.Arithmetic.Rotation.MonoidalInterpretation
