module
public import SpectralBounds.Graphs.Colouring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Constructing bounded adjacency operators from dimension data and edge reversal. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.DimensionGraph
open Finset
open scoped InnerProductSpace
variable {V : Type*} {δ : ℝ} {G : DimensionGraph V δ}

abbrev Edge (G : DimensionGraph V δ) := Σ v, Fin (G.rank v)

def dst (G : DimensionGraph V δ) (e : G.Edge) := G.target e.1 e.2

structure Reversal (G : DimensionGraph V δ) where
  rev : G.Edge ≃ G.Edge
  src : ∀ e, (rev e).1 = G.dst e
  tgt : ∀ e, G.dst (rev e) = e.1

namespace Reversal
variable (J : Reversal G) {K : Type} [RCLike K]

theorem pos (G : DimensionGraph V δ) (v : V) : 0 < G.d v := lt_of_lt_of_le zero_lt_one (G.lower v)

def cost (G : DimensionGraph V δ) (w : Space V K) (e : G.Edge) :=
  δ * G.d e.1 * (‖w (G.dst e)‖^2 / G.d (G.dst e))

theorem norm_sq (w : Space V K) : HasSum (fun v => ‖w v‖^2) (‖w‖^2) := by
  simpa using lp.hasSum_norm (by simp) w

theorem cost_rev (w : Space V K) (v : V) :
    ∑ i, cost G w (J.rev ⟨v,i⟩) = δ^2 * ‖w v‖^2 := by
  simp only [cost,J.src,J.tgt]
  change ∑ i, δ * G.d (G.target v i) * (‖w v‖^2 / G.d v) = _
  rw [← sum_mul,← mul_sum,G.dim]
  have := pos G v
  field_simp

include J in
theorem edge_mass (hd : 0 < δ) (w : Space V K) :
    HasSum (cost G w) ((δ*‖w‖)^2) := by
  rw [← J.rev.hasSum_iff,mul_pow]
  have h : (fun v => ∑' i, cost G w (J.rev ⟨v,i⟩)) = fun v => δ^2 * ‖w v‖^2 := by
    funext v
    rw [tsum_fintype,J.cost_rev]
  have t := (norm_sq w).mul_left (δ^2)
  rw [← h] at t
  have hs : Summable (cost G w ∘ J.rev) := by
    refine (summable_sigma_of_nonneg ?_).mpr ⟨fun _ => (hasSum_fintype _).summable,t.summable⟩
    intro e
    exact mul_nonneg (mul_nonneg hd.le (pos _ _).le) (div_nonneg (sq_nonneg _) (pos _ _).le)
  rw [← t.tsum_eq]
  exact hs.tsum_sigma ▸ hs.hasSum

include J in
theorem mass (hd : 0 < δ) (w : Space V K) :
    HasSum (fun v => ∑ i, cost G w ⟨v,i⟩) ((δ*‖w‖)^2) :=
  (J.edge_mass hd w).sigma (fun _ => hasSum_fintype _)

theorem row (hd : 0 < δ) (G : DimensionGraph V δ) (w : Space V K) (v : V) :
    ‖∑ i, w (G.target v i)‖^2 ≤ ∑ i, cost G w ⟨v,i⟩ := by
  have h := sq_sum_div_le_sum_sq_div univ (fun i => ‖w (G.target v i)‖)
    (g := fun i => G.d (G.target v i)) (fun i _ => pos _ _)
  rw [G.dim,div_le_iff₀ (mul_pos hd (pos G v)),mul_comm] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (h.trans_eq (mul_sum _ _ _))

include J in
theorem mem (hd : 0 < δ) (w : Space V K) :
    Memℓp (fun v => ∑ i, w (G.target v i)) 2 := by
  apply (memℓp_gen_iff (by simp)).mpr
  simpa using Summable.of_nonneg_of_le (fun v => sq_nonneg _) (row hd G w) (J.mass hd w).summable

def adjacency (J : Reversal G) (hd : 0 < δ) : Space V K →L[K] Space V K :=
  let L : Space V K →ₗ[K] Space V K := {
    toFun := fun w => ⟨_,J.mem hd w⟩
    map_add' := fun a b => lp.ext (funext fun v => by
      change ∑ i, (a (G.target v i) + b (G.target v i)) =
        (∑ i, a (G.target v i)) + ∑ i, b (G.target v i)
      rw [sum_add_distrib])
    map_smul' := fun c a => lp.ext (funext fun v => by
      change ∑ i, c • a (G.target v i) = c • ∑ i, a (G.target v i)
      rw [Finset.smul_sum])
  }
  L.mkContinuous δ fun w => by
    apply lp.norm_le_of_tsum_le (by simp) (mul_nonneg hd.le (norm_nonneg _))
    have h := hasSum_le (row hd G w) (norm_sq (L w)) (J.mass hd w)
    rw [← lp.norm_rpow_eq_tsum (by simp)]
    simpa using h

theorem apply (hd : 0 < δ) (w : Space V K) (v : V) :
    J.adjacency hd w v = ∑ i, w (G.target v i) := rfl

theorem edge_pair (hd : 0 < δ) (w z : Space V K) :
    HasSum (fun e : G.Edge => ⟪w (G.dst e),z e.1⟫_K) ⟪J.adjacency hd w,z⟫_K := by
  have h := ((J.edge_mass hd w).summable.add
    (J.rev.summable_iff.mpr (J.edge_mass hd z).summable)).mul_left (1 / δ)
  have hs : Summable (fun e : G.Edge => ⟪w (G.dst e),z e.1⟫_K) := by
    refine Summable.of_norm_bounded h fun e => (norm_inner_le_norm _ _).trans ?_
    simp only [Function.comp_apply,cost,J.src,J.tgt]
    have hp := pos G e.1
    have hq := pos G (G.dst e)
    field_simp
    nlinarith [sq_nonneg (G.d e.1 * ‖w (G.dst e)‖ - G.d (G.dst e) * ‖z e.1‖),
      mul_nonneg (mul_nonneg hp.le hq.le) (mul_nonneg (norm_nonneg (w (G.dst e))) (norm_nonneg (z e.1)))]
  have hh := hs.hasSum
  rw [hs.tsum_sigma] at hh
  simpa only [tsum_fintype,lp.inner_eq_tsum,apply,sum_inner,dst] using hh

theorem symmetric (hd : 0 < δ) (w z : Space V K) :
    ⟪J.adjacency hd w,z⟫_K = ⟪w,J.adjacency hd z⟫_K := by
  have h := J.rev.hasSum_iff.mpr (J.edge_pair hd w z)
  change HasSum (fun e => ⟪w (G.dst (J.rev e)),z (J.rev e).1⟫_K) _ at h
  simp only [J.src,J.tgt] at h
  have t := h.sigma (fun _ => hasSum_fintype _)
  rw [← t.tsum_eq,lp.inner_eq_tsum]
  simp only [apply,inner_sum,dst]

theorem selfAdjoint (hd : 0 < δ) : IsSelfAdjoint (J.adjacency (K := K) hd) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (J.symmetric hd)

theorem norm_bound (hd : 0 < δ) : ‖J.adjacency (K := K) hd‖ ≤ δ :=
  ContinuousLinearMap.opNorm_le_bound _ hd.le fun w => by
    have h := hasSum_le (row hd G w) (norm_sq (J.adjacency hd w)) (J.mass hd w)
    exact le_of_sq_le_sq h (mul_nonneg hd.le (norm_nonneg _))
