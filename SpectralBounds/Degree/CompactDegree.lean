module
public import SpectralBounds.Fourier.Atoms
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Real

theorem compact_small_degree {I E : ℝ} (hl : 21/4 ≤ I) (hi : I ≤ 60) (he : 1 ≤ E)
    (hu : E ≤ 40000 * I^2) :
    576 * E * (I-1)^2 * log (32 * E * (I-1))^2 + 1 < exp (6*I) := by
  have hp : 0 < I := by linarith
  have hd : 1 ≤ I - 1 := by linarith
  have ha : (2.7:ℝ)^30 ≤ exp 30 := by
    rw [show (30:ℝ) = (30:ℕ)* (1:ℝ) by norm_num, exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  have hb : 1 ≤ 32 * E * (I-1) := by
    calc
      _ ≤ 1 * 1 * (1:ℝ) := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have hc : log (32 * E * (I-1)) ≤ 30 := by
    apply (log_le_iff_le_exp (by linarith)).mpr
    refine le_trans ?_ ha
    calc
      _ ≤ 32 * (40000 * 60^2) * (60-1 : ℝ) := by
        have : E ≤ 40000 * 60^2 := hu.trans (by gcongr)
        gcongr
      _ ≤ _ := by norm_num
  have hd' : I/4 ≤ exp ((6*I-30)/4) := by linarith [add_one_le_exp ((6*I-30)/4)]
  have hf : 1 ≤ I^4 := one_le_pow₀ (by linarith)
  calc
    _ ≤ 576 * (40000 * I^2) * I^2 * 30^2 + I^4 := by
      have := log_nonneg hb
      gcongr; linarith
    _ < 2.7^30 * (I/4)^4 := by linarith
    _ ≤ exp 30 * exp ((6*I-30)/4)^4 := by gcongr
    _ = _ := by rw [← exp_natCast_mul, ← exp_add]; norm_num; ring_nf

/-- A counterexample to the index bound must be in the large-degree branch. -/
theorem TwistData.degree_lower {ι : Type*} [Fintype ι] {m k : ℕ} [NeZero m] {I : ℝ}
    (D : TwistData ι m k (I-1)) (L : Type) [Field L] [CharZero L] [Algebra L ℂ]
    [IsCyclotomicExtension {m} ℚ L] (K : IntermediateField ℚ L)
    (field : ∀ i, ∃ w : L, w ∈ K ∧ algebraMap L ℂ w = (D.w i : ℂ))
    (hl : 21/4 ≤ I) (hi : I ≤ 60) (hk : 0 < k) (long : exp (6*I) ≤ (k:ℝ)+1) :
    40000 * I^2 < (Module.finrank ℚ K : ℝ) := by
  have h := D.degree L K field (by linarith) hk
  have he : 1 ≤ Module.finrank ℚ K := by
    by_contra! hzero
    rw [show Module.finrank ℚ K = 0 by omega] at h
    simp [hk.ne'] at h
  by_contra! hu
  exact (compact_small_degree hl hi (by exact_mod_cast he) hu).not_ge
    (long.trans (add_le_add h le_rfl))
