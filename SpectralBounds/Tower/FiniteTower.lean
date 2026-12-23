module
public import SpectralBounds.Tower.ShadedWords
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-! Finite depth forces a first discrepancy, even when the first
strand is reducible. This argument needs no even-part generator. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open CategoryTheory MonoidalCategory TauCeti Finset Real
open scoped Classical
variable {ι : Type} {T : Triangle.Cups ι} {u : ℝ}

namespace ShadedTower
variable (W : ShadedTower T u)

theorem power_mass (j : ℕ) :
    T.S.scalar (leftTrace (𝟙 (FirstSplit.power T (W.seed true) j))) =
      ((2*cosh u : ℝ) : ℂ)^j := by
  induction j with
  | zero => rw [pow_zero]; exact W.root true
  | succ j ih =>
    rw [FirstSplit.power,T.S.balance,rightTrace_id,rightDim_tensor_eq_comp _ T.U,
      W.loop,Linear.comp_smul,Category.comp_id,map_smul,smul_eq_mul,← rightTrace_id,
      ← T.S.balance,ih,pow_succ']
    simp only [W.loop,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight,whiskerLeft_id,Linear.smul_comp,Linear.comp_smul,Category.id_comp,Iso.inv_hom_id]

theorem zero : W.box 0 = catalan 0 := by
  let := W.simpleSeed true
  change Module.finrank ℂ (W.seed true ⟶ W.seed true) = _
  rw [finrank_endomorphism_simple_eq_one]
  simp

variable [Fintype ι]

theorem growth (j : ℕ) : ((2*cosh u)^2)^j ≤ (W.box j : ℝ) * ∑ i, T.S.d i ^ 2 := by
  let X := FirstSplit.power T (W.seed true) j
  have h := sum_mul_sq_le_sq_mul_sq (T.S.support X) (fun i => (T.S.mult X i : ℝ)) T.S.d
  have v : ∑ i ∈ T.S.support X, T.S.mult X i * T.S.d i = (2*cosh u)^j := by
    apply Complex.ofReal_injective
    rw [WordGraph.dimension_sum T,Complex.ofReal_pow]
    exact W.power_mass j
  have a : (W.box j : ℝ) = ∑ i ∈ T.S.support X, (T.S.mult X i : ℝ)^2 := by
    change (FirstSplit.rank T X X : ℝ) = _
    rw [WordGraph.rank_eq]
    push_cast
    rfl
  rw [v,← a,← pow_mul,Nat.mul_comm,pow_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity))

theorem departure (hd : 4 < (2*cosh u)^2) : ∃ j, W.box j ≠ catalan j := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (∑ i, T.S.d i ^ 2)
    (show 1 < (2*cosh u)^2/4 by linarith)
  refine ⟨j,?_⟩
  intro h
  have bound : (W.box j : ℝ) ≤ 4^j := by
    rw [h,catalan_eq_centralBinom_div]
    exact_mod_cast (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow j)
  rw [div_pow,lt_div_iff₀ (by positivity),mul_comm] at hj
  exact hj.not_ge ((W.growth j).trans (mul_le_mul_of_nonneg_right bound
    (sum_nonneg fun _ _ => sq_nonneg _)))

theorem first (hd : 4 < (2*cosh u)^2) : ∃ s, W.First s := by
  let n := Nat.find (W.departure hd)
  have h : W.box n ≠ catalan n := Nat.find_spec (W.departure hd)
  have hp : n ≠ 0 := fun e => h (e.symm ▸ W.zero)
  exact ⟨n-1,fun j hj => not_not.mp (Nat.find_min (W.departure hd) (show j < n by omega)),
    by rwa [Nat.sub_add_cancel (by omega)]⟩

end ShadedTower
end SpectralBounds.Spectral
