module
public import SpectralBounds.Spectrum.GraphState
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.Linarith

/-! The spectral conclusions with input independent of the spectral value. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Real
open scoped InnerProductSpace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : Triple ι H} {s : ℕ} {u : ℝ}

/-- Multiplication and parity identities on the regular representation.
The graph may contain both source components. -/
structure Model (B : Strands T s u) (G : DimensionGraph ι (2*cosh u)) where
  A : Space ι ℂ →L[ℂ] Space ι ℂ
  R : Space ι ℝ →L[ℝ] Space ι ℝ
  ha : IsSelfAdjoint A
  bipartite : ∀ t ∈ spectrum ℝ A, |t| ∈ spectrum ℝ A
  adj : ∀ w x, A w x = ∑ i, w (G.target x i)
  realAdj : ∀ w x, R w x = ∑ i, w (G.target x i)
  hr : ∀ a b, ⟪R a,b⟫_ℝ = ⟪a,R b⟫_ℝ
  P : Bool → Space ι ℝ →L[ℝ] Space ι ℝ
  mask : Bool → ι → ℝ
  hp : ∀ b w i, (P b w i)^2 = (w i)^2 * mask b i
  split : ∀ z, P true z + P false z = z
  orth : ∀ z, ⟪P true z,P false z⟫_ℝ = 0
  flip : ∀ b z, R (P b z) = P (!b) (R z)
  schur : ∀ i, ∃ a b, Schur (T.N i) T.d (T.d i) (mask a) (mask b)
  decomp : ∀ (w : Space ι ℝ) (ξ : ι →₀ ℝ), (∀ i, ξ i = w i) → ∀ b j,
    ∑ i ∈ B.S b j, B.m b j i * pair ξ ξ (T.N i) = ⟪strand R w j,P b w⟫_ℝ

namespace Model
variable {B : Strands T s u} {G : DimensionGraph ι (2*cosh u)}
  (M : Model B G)

theorem state (hs : 1 ≤ s) (hu : 0 ≤ u) (t : ℝ) (ht : t ∈ spectrum ℝ M.A)
    (hne : |t| ≠ 2*cosh u) (h : 2 < |t|) :
    ∃ v, 0 ≤ v ∧ v < u ∧ |t| = 2*cosh v ∧ Nonempty (ProductState ι u v s) := by
  let v := arcosh (|t|/2)
  have h1 : 1 ≤ |t|/2 := by linarith
  have hv : 0 ≤ v := arcosh_nonneg h1
  have e : |t| = 2*cosh v := by unfold v; rw [cosh_arcosh h1]; ring
  have hm := M.bipartite t ht
  rw [e] at hm
  obtain ⟨a,hle⟩ := B.graph_state hs G M.ha hm M.adj M.realAdj M.hr M.P M.mask
    M.hp M.split M.orth M.flip M.schur M.decomp
  refine ⟨v,hv,?_,e,a⟩
  by_contra! hge
  exact hne (by linarith [cosh_strictMonoOn.monotoneOn hu hv hge])

theorem squared (hs : 29 ≤ s) (hq : 17/10 ≤ exp u) (t : ℝ)
    (ht : t ∈ spectrum ℝ M.A) (hne : |t| ≠ 2*cosh u) :
    t^2 ≤ 2 + 2*cosh ((1+28/(s:ℝ))*u) :=
  squared_bound hs hq (M.state (by omega) (one_le_exp_iff.mp (by linarith)) t ht hne)

theorem infinite {Γ : InfiniteGraph ι (2*cosh u)} (N : Model B Γ.toDimensionGraph)
    (hs : 29 ≤ s) (hq : 17/10 ≤ exp u) :
    ‖N.A‖ ≤ 2*cosh ((1+28/(s:ℝ))*u/2) ∧ 2*cosh ((1+28/(s:ℝ))*u/2) < 2*cosh u :=
  InfiniteGraph.spectral_bound Γ N.ha N.adj hs hq
    (N.state (by omega) (one_le_exp_iff.mp (by linarith)))
