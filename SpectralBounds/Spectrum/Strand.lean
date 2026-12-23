module
public import SpectralBounds.Graphs.Schur
import Mathlib.Tactic.Ring

/-! Passing approximate eigenvectors through the strand recurrence. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Filter Finset Real
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {R : H →L[ℝ] H} {w : ℕ → H} {t : ℝ}

def strand (R : H →L[ℝ] H) (x : H) : ℕ → H
  | 0 => x
  | 1 => R x
  | j+2 => R (strand R x (j+1)) - strand R x j

theorem strand_residual
    (he : Tendsto (fun n => R (w n) - t • w n) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => strand R (w n) j - p j t • w n) atTop (𝓝 0) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [strand,p,chain]
  | one => simpa [strand,p,chain] using he
  | more j ih ih' =>
    have h := (((R.continuous.tendsto 0).comp ih').add
      (he.const_smul (p (j+1) t))).sub ih
    rw [map_zero,smul_zero,add_zero,sub_zero] at h
    apply h.congr
    intro n
    simp only [Function.comp_apply,map_sub,map_smul,smul_sub,smul_smul,
      strand,recurrence,sub_smul,mul_comm t]
    abel

theorem strand_pair (he : Tendsto (fun n => R (w n) - t • w n) atTop (𝓝 0))
    (P : H →L[ℝ] H) (hp : ∀ x, ⟪x,P x⟫_ℝ = ‖P x‖^2)
    (hm : Tendsto (fun n => ‖P (w n)‖^2) atTop (𝓝 1)) (j : ℕ) :
    Tendsto (fun n => ⟪strand R (w n) j,P (w n)⟫_ℝ) atTop (𝓝 (p j t)) := by
  have hpn : Tendsto (fun n => ‖P (w n)‖) atTop (𝓝 1) := by simpa using hm.sqrt
  let e (n) := strand R (w n) j - p j t • w n
  have herr : Tendsto (fun n => ⟪e n,P (w n)⟫_ℝ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have lim : Tendsto (fun n => ‖e n‖ * ‖P (w n)‖) atTop (𝓝 0) := by
      simpa [e] using (strand_residual he j).norm.mul hpn
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => abs_real_inner_le_norm _ _) lim
  have h := herr.add (hm.const_mul (p j t))
  rw [mul_one,zero_add] at h
  apply h.congr
  intro n
  unfold e
  rw [inner_sub_left,real_inner_smul_left,hp,sub_add_cancel]

/-- The coefficient of each simple converges along the same filter. The
operator decomposition on a single shading gives the required linear moment. -/
theorem linear_moment {ι : Type*} (he : Tendsto (fun n => R (w n) - t • w n) atTop (𝓝 0))
    (P : H →L[ℝ] H) (hp : ∀ x, ⟪x,P x⟫_ℝ = ‖P x‖^2)
    (hm : Tendsto (fun n => ‖P (w n)‖^2) atTop (𝓝 1))
    (c : ℕ → ι → ℝ) (l : ι → ℝ)
    (hc : ∀ i, Tendsto (fun n => c n i) tails (𝓝 (l i)))
    (j : ℕ) (S : Finset ι) (m : ι → ℕ)
    (split : ∀ n, ∑ i ∈ S, m i * c n i = ⟪strand R (w n) j,P (w n)⟫_ℝ) :
    ∑ i ∈ S, m i * l i = p j t := by
  have h : Tendsto (fun n => ∑ i ∈ S, m i * c n i) tails (𝓝 (∑ i ∈ S, m i * l i)) :=
    tendsto_finsetSum _ fun i _ => (hc i).const_mul _
  exact tendsto_nhds_unique (h.congr split) ((strand_pair he P hp hm j).mono_left tails_le)
