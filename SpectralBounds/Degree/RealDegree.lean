module
public import SpectralBounds.Degree.LinearTest

/-! Counting the two extensions related by complex conjugation. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open IntermediateField Polynomial
open scoped ComplexConjugate

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L] [Algebra L ℂ]
  {B : ℕ} [NeZero B] {β x : L}

theorem degree_relative_real (hβ : IsPrimitiveRoot β B) (hb : 2 < B)
    {I : ℝ} (hx : algebraMap L ℂ x = I) :
    2 * Module.finrank ℚ ℚ⟮x⟯ ≤ relativeDegree β x * B.totient := by
  let e := Normal.algHomEquivAut ℚ ℂ L
  let c := (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp (IsScalarTower.toAlgHom ℚ L ℂ)
  let τ := e c
  have ht (y : L) : algebraMap L ℂ (τ y) = conj (algebraMap L ℂ y) :=
    DFunLike.congr_fun (e.symm_apply_apply c) y
  let H := fixingRoot x
  let G := fixingRoot β
  have hx' : τ ∈ H := by
    change τ x = x
    apply (algebraMap L ℂ).injective
    rw [ht, hx, Complex.conj_ofReal]
  have hβ' : τ ∉ G := by
    intro h
    have hn := Complex.norm_eq_one_of_pow_eq_one
      (show (algebraMap L ℂ β)^B = 1 by rw [← map_pow, hβ.pow_eq_one, map_one]) (NeZero.ne B)
    have he := ht β
    rw [show τ β = β from h, ← Complex.inv_eq_conj hn] at he
    have hs : β^2 = 1 := by
      apply (algebraMap L ℂ).injective
      rw [map_pow, map_one, sq]
      exact (congrArg (fun z => algebraMap L ℂ β * z) he).trans
        (mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)))
    exact (Nat.not_le.mpr hb) (Nat.le_of_dvd (by decide : 0 < 2) (hβ.dvd_of_pow_eq_one _ hs))
  have hi : 2 ≤ (H ⊓ G).relIndex H := by
    have hn : (H ⊓ G).relIndex H ≠ 1 := fun he =>
      hβ' ((Subgroup.relIndex_eq_one.mp he) hx').2
    have hp : 0 < (H ⊓ G).relIndex H := by
      have hpos : 0 < (H ⊓ G).index := Subgroup.index_pos
      rw [← Subgroup.relIndex_mul_index (show H ⊓ G ≤ H from inf_le_left)] at hpos
      exact Nat.pos_of_mul_pos_right hpos
    omega
  have h : G.index = B.totient := by
    unfold G
    rw [← fixing_simple, ← IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ β),
      ← hβ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (NeZero.pos B)),
      natDegree_cyclotomic]
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixing_simple, ← h]
  change 2 * H.index ≤ H.relIndex G * G.index
  rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index inf_le_right,
    ← Subgroup.relIndex_mul_index (show H ⊓ G ≤ H from inf_le_left)]
  exact Nat.mul_le_mul_right _ hi
