module
public import SpectralBounds.Rotation.EvenRotationTL
public import SpectralBounds.Diagrams.BoxRotation
import TauCeti.Algebra.TemperleyLieb.PathModel.PathGraph
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! The Markov trace detects disk diagrams after closing against all caps. -/
@[expose] public section
noncomputable section

namespace SpectralBounds.Arithmetic.Rotation.Diagram
open CategoryTheory MonoidalCategory TauCeti TauCeti.TemperleyLieb TLCat ExactPairing

variable {R : Type} [CommRing R] (d : R)

theorem trace_scalar (n : ℕ) (x : TLAlg R d n) :
    rightTrace x.asHom = TLAlg.trace R d n x • 𝟙 (𝟙_ (TLCat R d)) := by
  induction n with
  | zero =>
    rw [rightTrace_unit,TLAlg.trace_zero_strands,TLCat.endZeroAlgEquiv_apply]
    exact end_zero_eq_smul_id _
  | succ n ih =>
    change rightTrace (X := (of n : TLCat R d) ⊗ (of 1)) x.asHom = _
    rw [rightTrace_tensorObj,← TLAlg.trace_condExp,← ih,TLAlg.asHom_condExp]
    rw [pivotalExactPairing_evaluation,pivotalIsoApp_hom,id_whiskerRight,Category.id_comp]
    rfl

variable {d : ℝ}

/-- Moving one boundary of a square box to the opposite side produces a disk. -/
def diskBend (n : ℕ) :
    ((of n : TLCat ℂ (d : ℂ)) ⟶ of n) ≃ₗ[ℂ] ((of 0 : TLCat ℂ (d : ℂ)) ⟶ of (n+n)) :=
  (Linear.homCongr ℂ (λ_ (of n : TLCat ℂ (d : ℂ))).symm (Iso.refl _)).trans
    (tensorRightHomLinearEquiv ℂ (of 0) (of n) (of n) (of n))

theorem diskBend_apply (n : ℕ) (f : (of n : TLCat ℂ (d : ℂ)) ⟶ of n) :
    diskBend n f = η_ (of n : TLCat ℂ (d : ℂ)) (of n) ≫ f ▷ of n := by
  simp only [diskBend,LinearEquiv.trans_apply,Linear.homCongr_apply,Iso.symm_inv,Iso.refl_hom,
    Category.comp_id]
  erw [tensorRightHomLinearEquiv_apply]
  simp only [tensorRightHomEquiv,Equiv.coe_fn_mk,comp_whiskerRight]
  monoidal

/-- Nondegeneracy of the closing pairing follows from that of the square-box
Markov trace. A disk which vanishes against every dual disk is zero. -/
theorem disk_faithful (hd : 2 ≤ d) (n : ℕ) (f : (of 0 : TLCat ℂ (d : ℂ)) ⟶ of (n+n))
    (closed : ∀ g : (of (n+n) : TLCat ℂ (d : ℂ)) ⟶ of 0, f ≫ g = 0) : f = 0 := by
  obtain ⟨z,rfl⟩ := (diskBend n).surjective f
  suffices hz : z = 0 by rw [hz,map_zero]
  let A := TLAlg ℂ (d : ℂ) n
  let e := presentedTLEquiv ℂ (d : ℂ) n
  let tr (k : ℕ) := (TLAlg.trace ℂ (d : ℂ) k).comp (toTLAlg ℂ (d : ℂ) k).toLinearMap
  have markov : IsMarkovTrace ℂ (d : ℂ) tr := isMarkovTrace_trace_comp_toTLAlg
  suffices h : e.symm (End.of z : A) ∈ (tr n).traceRadical (markov.map_mul_comm n) by
    rw [markov.traceRadical_eq_bot_of_two_le hd n,Ideal.mem_bot,← map_zero e.symm] at h
    exact congrArg End.asHom (e.symm.injective h)
  rw [LinearMap.mem_traceRadical]
  intro y
  change TLAlg.trace ℂ (d : ℂ) n (toTLAlg ℂ (d : ℂ) n (e.symm (End.of z) * y)) = 0
  rw [← presentedTLEquiv_apply,map_mul,e.apply_symm_apply]
  rw [TLAlg.trace_mul_comm]
  have c := closed ((e y).asHom ▷ of n ≫ ε_ (of n : TLCat ℂ (d : ℂ)) (of n))
  rw [diskBend_apply,Category.assoc,← comp_whiskerRight_assoc] at c
  have htr := trace_scalar (R:=ℂ) (d : ℂ) n (e y * (End.of z))
  have h0 : rightTrace (z ≫ (e y).asHom) = 0 := by
    rw [rightTrace_def,pivotalExactPairing_evaluation,pivotalIsoApp_hom,
      id_whiskerRight,Category.id_comp]
    exact c
  change rightTrace (z ≫ (e y).asHom) = _ at htr
  rw [h0,eq_comm,smul_eq_zero] at htr
  exact htr.resolve_right (by rw [TLCat.id_eq_diagBasis]; exact diagBasis_ne_zero _)

end SpectralBounds.Arithmetic.Rotation.Diagram
