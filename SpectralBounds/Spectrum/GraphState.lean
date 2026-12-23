module
public import SpectralBounds.Spectrum.Strand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Assemble the comparison state from the multiplication matrices and the
two decompositions of the strand. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Finset Real Filter
open scoped InnerProductSpace Topology

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : Triple ι H} {s : ℕ} {u v : ℝ}

/-- The decomposition data are independent of the spectral parameter. -/
structure Strands (T : Triple ι H) (s : ℕ) (u : ℝ) where
  dim : ∀ i, 0 < T.d i
  S : Bool → ℕ → Finset ι
  m : Bool → ℕ → ι → ℕ
  mem : ∀ b j i, i ∈ S b j ↔ 0 < m b j i
  mass : ∀ b j, ∑ i ∈ S b j, m b j i * T.d i = D u j
  simple : ∀ b j, j ≤ s → ∑ i ∈ S b j, m b j i ^ 2 = 1
  split : ∀ b, 2 ≤ ∑ i ∈ S b (s+1), m b (s+1) i ^ 2
  edge : ι → ι → ℕ
  symm : ∀ i r, edge i r = edge r i
  step : ∀ b j, 1 ≤ j → ∀ r, ∑ i ∈ S b j, m b j i * edge i r =
    m b (j+1) r + m b (j-1) r
  expand : ∀ f : ι → ℝ, ∀ k, ∑ z ∈ T.S k, T.A k z * f z =
    word (fun j => (∑ i ∈ S true j, m true j i * f i) +
      ∑ i ∈ S false j, m false j i * f i) k

namespace Strands
variable (B : Strands T s u)

def branch (l : ι → ℝ)
    (hl : ∀ b j, ∑ i ∈ B.S b j, B.m b j i * l i = D v j) (b : Bool) : Branch ι u v s where
  words j := {
    S := B.S b j
    w i := B.m b j i * T.d i
    x i := l i / T.d i
    nonneg i _ := mul_nonneg (by positivity) (B.dim i).le
    mass := B.mass b j
    linear := by
      rw [← hl b j]
      exact sum_congr rfl fun i _ => by
        have := B.dim i
        field_simp }
  m := B.m b
  mem := B.mem b
  d := T.d
  weight _ _ _ := rfl
  coeff i := l i / T.d i
  value _ _ _ := rfl
  A := B.edge
  symm := B.symm
  step := B.step b
  simple := B.simple b
  split := B.split b

theorem moment_word (l : ι → ℝ)
    (hl : ∀ b j, ∑ i ∈ B.S b j, B.m b j i * l i = D v j) :
    T.moment l = word (Branch.mean (B.branch l hl)) := by
  funext k
  rw [Triple.moment,B.expand (fun z => l z ^ 2 / (2*T.d z))]
  apply congrArg (fun a => word a k)
  funext j
  rw [Branch.mean,add_div]
  have e (b) : ∑ i ∈ B.S b j, B.m b j i * (l i ^ 2 / (2*T.d i)) =
      ((B.branch l hl b).words j).second / 2 := by
    rw [Word.second,sum_div]
    refine sum_congr rfl fun i _ => ?_
    change _ = B.m b j i * T.d i * (l i / T.d i)^2 / 2
    have := B.dim i
    field_simp
  rw [e,e]

theorem state (hs : 1 ≤ s) (l : ι → ℝ)
    (hl : ∀ b j, ∑ i ∈ B.S b j, B.m b j i * l i = D v j)
    (hb : ∀ i, |l i / T.d i| ≤ 1) (h : PositiveMoments (T.moment l)) :
    Nonempty (ProductState ι u v s) := by
  apply Branch.state (B.branch l hl) hs (fun _ i => hb i)
  rwa [← B.moment_word]

theorem coefficients (G : DimensionGraph ι (2*cosh u))
    {A : Space ι ℂ →L[ℂ] Space ι ℂ} {R : Space ι ℝ →L[ℝ] Space ι ℝ}
    (ha : IsSelfAdjoint A) (ht : 2*cosh v ∈ spectrum ℝ A)
    (adj : ∀ w x, A w x = ∑ i, w (G.target x i))
    (realAdj : ∀ w x, R w x = ∑ i, w (G.target x i))
    (hr : ∀ a b, ⟪R a,b⟫_ℝ = ⟪a,R b⟫_ℝ)
    (P : Bool → Space ι ℝ →L[ℝ] Space ι ℝ) (mask : Bool → ι → ℝ)
    (hp : ∀ b w i, (P b w i)^2 = (w i)^2 * mask b i)
    (split : ∀ z, P true z + P false z = z) (orth : ∀ z, ⟪P true z,P false z⟫_ℝ = 0)
    (flip : ∀ b z, R (P b z) = P (!b) (R z))
    (h : ∀ i, ∃ a b, Schur (T.N i) T.d (T.d i) (mask a) (mask b))
    (decomp : ∀ (w : Space ι ℝ) (ξ : ι →₀ ℝ), (∀ i, ξ i = w i) → ∀ b j,
      ∑ i ∈ B.S b j, B.m b j i * pair ξ ξ (T.N i) = ⟪strand R w j,P b w⟫_ℝ) :
    ∃ (ξ : ℕ → ι →₀ ℝ) (l : ι → ℝ),
      (∀ z, Tendsto (fun n => pair (ξ n) (ξ n) (T.N z)) tails (𝓝 (l z))) ∧
      (∀ i, |l i / T.d i| ≤ 1) ∧ (∀ b j, ∑ i ∈ B.S b j, B.m b j i * l i = D v j) := by
  obtain ⟨w,ξ,l,hw,he,hm,hc,hb,_⟩ := T.graph_limits B.dim G ha ht
    (by positivity) adj realAdj hr P mask hp split orth flip h
  have hlin : ∀ b j, ∑ i ∈ B.S b j, B.m b j i * l i = D v j := by
    intro b j
    have hP (z) : ⟪z,P b z⟫_ℝ = ‖P b z‖^2 := by
      conv_lhs => lhs; rw [← split z]
      rw [inner_add_left]
      cases b
      · rw [orth,zero_add,real_inner_self_eq_norm_sq]
      · rw [real_inner_comm (P true z) (P false z),orth,add_zero,real_inner_self_eq_norm_sq]
    exact linear_moment he (P b) hP (hm b) _ l hc j _ _ fun n =>
      decomp (w n) (ξ n) (hw n) b j
  exact ⟨ξ,l,hc,hb,hlin⟩

theorem graph_state (hs : 1 ≤ s) (G : DimensionGraph ι (2*cosh u))
    {A : Space ι ℂ →L[ℂ] Space ι ℂ} {R : Space ι ℝ →L[ℝ] Space ι ℝ}
    (ha : IsSelfAdjoint A) (ht : 2*cosh v ∈ spectrum ℝ A)
    (adj : ∀ w x, A w x = ∑ i, w (G.target x i))
    (realAdj : ∀ w x, R w x = ∑ i, w (G.target x i))
    (hr : ∀ a b, ⟪R a,b⟫_ℝ = ⟪a,R b⟫_ℝ)
    (P : Bool → Space ι ℝ →L[ℝ] Space ι ℝ) (mask : Bool → ι → ℝ)
    (hp : ∀ b w i, (P b w i)^2 = (w i)^2 * mask b i)
    (split : ∀ z, P true z + P false z = z) (orth : ∀ z, ⟪P true z,P false z⟫_ℝ = 0)
    (flip : ∀ b z, R (P b z) = P (!b) (R z))
    (h : ∀ i, ∃ a b, Schur (T.N i) T.d (T.d i) (mask a) (mask b))
    (decomp : ∀ (w : Space ι ℝ) (ξ : ι →₀ ℝ), (∀ i, ξ i = w i) → ∀ b j,
      ∑ i ∈ B.S b j, B.m b j i * pair ξ ξ (T.N i) = ⟪strand R w j,P b w⟫_ℝ) :
    Nonempty (ProductState ι u v s) ∧ 2*cosh v ≤ 2*cosh u := by
  obtain ⟨ξ,l,hc,hb,hlin⟩ := B.coefficients G ha ht adj realAdj hr P mask hp split orth flip h decomp
  have hpos := T.positive ξ l hc
  refine ⟨B.state hs l hlin hb hpos,?_⟩
  have hle : D v 1 ≤ D u 1 := by
    rw [← hlin true,← B.mass true]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi := (abs_le.mp (hb i)).2
    rwa [div_le_iff₀ (B.dim i),one_mul] at hi
  simpa [D,p,chain] using hle
