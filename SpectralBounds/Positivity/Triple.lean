module
public import SpectralBounds.Measure.PositiveMoments
import Mathlib.Tactic.Ring

/-! Contract the three-matrix kernel against two approximate vectors and
a word, then pass to the limit in every finite quadratic form. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Finset Filter
open scoped InnerProductSpace Topology

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pair (a b : ι →₀ ℝ) (K : ι → ι → ℝ) :=
  ∑ i ∈ a.support, ∑ j ∈ b.support, a i * b j * K i j

def combine (a : ι →₀ ℝ) (v : ι → H) := ∑ i ∈ a.support, a i • v i

theorem combine_inner (a b : ι →₀ ℝ) (v w : ι → H) (S : Finset ι)
    (N : ι → ι → ι → ℝ) (c : ι → ℝ)
    (h : ∀ i ∈ a.support, ∀ j ∈ b.support,
      ⟪v i,w j⟫_ℝ = ∑ z ∈ S, N z i j * c z) :
    ⟪combine a v,combine b w⟫_ℝ = ∑ z ∈ S, pair a b (N z) * c z := by
  unfold combine pair
  rw [sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,sum_mul]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun j hj => ?_
  rw [h i hi j hj,mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Q includes the normalization by 1/√2 for the average of both
shadings. A i records the expansion of the i-th power of the strand.
S k contains the simple summands of that power. -/
structure Triple (ι H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  N : ι → ι → ι → ℝ
  A : ℕ → ι →₀ ℝ
  S : ℕ → Finset ι
  d : ι → ℝ
  Q : ι → ι → ι → H
  gram : ∀ i j a, a ∈ (A i).support → ∀ a', a' ∈ (A j).support →
    ∀ b b' c c', ⟪Q a b c,Q a' b' c'⟫_ℝ =
      ∑ z ∈ S (i+j), N z a a' * N z b b' * N z c c' / (2*d z)
  reciprocity : ∀ i j z, z ∈ S (i+j) → pair (A i) (A j) (N z) = A (i+j) z

namespace Triple
variable (T : Triple ι H)

def vector (ξ : ι →₀ ℝ) (i : ℕ) :=
  combine (T.A i) fun a => combine ξ fun b => combine ξ (T.Q a b)

def moment (c : ι → ℝ) (k : ℕ) :=
  ∑ z ∈ T.S k, T.A k z * (c z ^ 2 / (2*T.d z))

theorem contract (ξ : ι →₀ ℝ) (i j : ℕ) :
    ⟪T.vector ξ i,T.vector ξ j⟫_ℝ =
      T.moment (fun z => pair ξ ξ (T.N z)) (i+j) := by
  let c (z) := pair ξ ξ (T.N z)
  unfold vector moment
  trans ∑ z ∈ T.S (i+j), pair (T.A i) (T.A j) (T.N z) * (c z ^ 2 / (2*T.d z))
  swap
  · exact sum_congr rfl fun z hz => by rw [T.reciprocity i j z hz]
  apply combine_inner (N := T.N)
  intro a ha a' ha'
  trans ∑ z ∈ T.S (i+j), c z * (T.N z a a' * c z / (2*T.d z))
  · apply combine_inner (N := T.N)
    intro b _ b' _
    trans ∑ z ∈ T.S (i+j), c z * (T.N z a a' * T.N z b b' / (2*T.d z))
    · apply combine_inner (N := T.N)
      intro x _ y _
      rw [T.gram i j a ha a' ha']
      exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => by dsimp [c]; ring

variable {F : Filter ℕ} [F.NeBot]

theorem positive (ξ : ℕ → ι →₀ ℝ) (c : ι → ℝ)
    (hc : ∀ z, Tendsto (fun n => pair (ξ n) (ξ n) (T.N z)) F (𝓝 (c z))) :
    PositiveMoments (T.moment c) := by
  let m (n : ℕ) := T.moment (fun z => pair (ξ n) (ξ n) (T.N z))
  have hm (k) : Tendsto (fun n => m n k) F (𝓝 (T.moment c k)) :=
    tendsto_finsetSum _ fun z _ => tendsto_const_nhds.mul (((hc z).pow 2).div_const _)
  intro f
  change 0 ≤ ∑ i ∈ f.support, ∑ j ∈ f.support, f i * f j * T.moment c (i+j)
  have ht : Tendsto (fun n => ∑ i ∈ f.support, ∑ j ∈ f.support, f i * f j * m n (i+j))
      F (𝓝 (∑ i ∈ f.support, ∑ j ∈ f.support, f i * f j * T.moment c (i+j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      tendsto_const_nhds.mul (hm (i+j))
  apply ge_of_tendsto' ht
  intro n
  have hn := real_inner_self_nonneg (x := combine f (T.vector (ξ n)))
  unfold combine at hn
  rw [sum_inner] at hn
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,T.contract,← mul_assoc] at hn
  simpa only [m,mul_comm] using hn

/-- The categorical input identifies the word expansion with the sum over
the two simple decompositions. Positivity and the return are derived. -/
theorem comparison {u v : ℝ} {s : ℕ} (b : Bool → Branch ι u v s)
    (hs : 29 ≤ s) (hq : 17/10 ≤ Real.exp u) (hlt : v < u)
    (hb : ∀ t i, |(b t).coeff i| ≤ 1)
    (ξ : ℕ → ι →₀ ℝ) (c : ι → ℝ)
    (hc : ∀ z, Tendsto (fun n => pair (ξ n) (ξ n) (T.N z)) F (𝓝 (c z)))
    (hm : T.moment c = word (Branch.mean b)) :
    2*v ≤ (1+28/(s:ℝ))*u := by
  apply Branch.comparison b hs hq hlt hb
  rw [← hm]
  exact T.positive ξ c hc
