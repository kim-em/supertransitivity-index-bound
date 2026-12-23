module
public import SpectralBounds.Spectrum.GraphComparison
public import SpectralBounds.Measure.Probability
import Mathlib.Tactic.FieldSimp

/-! Positivity on the full complex span of simple classes. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Finset Filter Real
open scoped InnerProductSpace Topology ComplexConjugate

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Triple
variable (T : Triple ι H)

/-- Pick a word containing each simple. By reciprocity, the product
of the dual of a with b is supported at length L a + L b. -/
structure Levels (T : Triple ι H) where
  L : ι → ℕ
  mem : ∀ a, a ∈ (T.A (L a)).support
  support : ∀ a b z, T.N z a b ≠ 0 → z ∈ T.S (L a + L b)

def phi (c : ι → ℝ) (z : ι) := c z ^ 2 / (2*T.d z)

variable {T} (D : T.Levels)

def Levels.entry (c : ι → ℝ) (a b : ι) :=
  ∑ z ∈ T.S (D.L a + D.L b), T.N z a b * T.phi c z

/-- Independence of the word lengths used to evaluate Φ on a product. -/
theorem Levels.product (c : ι → ℝ) (a b : ι) :
    D.entry c a b = ∑' z, T.N z a b * T.phi c z := by
  symm
  apply tsum_eq_sum
  intro z hz
  exact mul_eq_zero_of_left (by by_contra h; exact hz (D.support a b z h)) _

theorem Levels.gram (ξ : ι →₀ ℝ) (a b : ι) :
    ⟪combine ξ (fun i => combine ξ (T.Q a i)),combine ξ (fun i => combine ξ (T.Q b i))⟫_ℝ =
    D.entry (fun z => pair ξ ξ (T.N z)) a b := by
  let c z := pair ξ ξ (T.N z)
  trans ∑ z ∈ T.S (D.L a + D.L b), c z * (T.N z a b * c z / (2*T.d z))
  · apply combine_inner (N := T.N)
    intro i _ j _
    trans ∑ z ∈ T.S (D.L a + D.L b), c z * (T.N z a b * T.N z i j / (2*T.d z))
    · apply combine_inner (N := T.N)
      intro x _ y _
      rw [T.gram _ _ a (D.mem a) b (D.mem b)]
      exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => by unfold phi; dsimp [c]; ring

variable {F : Filter ℕ} [F.NeBot]

omit [F.NeBot] in
theorem Levels.limit (ξ : ℕ → ι →₀ ℝ) (c : ι → ℝ)
    (hc : ∀ z, Tendsto (fun n => pair (ξ n) (ξ n) (T.N z)) F (𝓝 (c z))) (a b : ι) :
    Tendsto (fun n => D.entry (fun z => pair (ξ n) (ξ n) (T.N z)) a b) F
      (𝓝 (D.entry c a b)) :=
  tendsto_finsetSum _ fun z _ => tendsto_const_nhds.mul (((hc z).pow 2).div_const _)

theorem Levels.real_positive (ξ : ℕ → ι →₀ ℝ) (c : ι → ℝ)
    (hc : ∀ z, Tendsto (fun n => pair (ξ n) (ξ n) (T.N z)) F (𝓝 (c z)))
    (S : Finset ι) (f : ι → ℝ) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S, f a * f b * D.entry c a b := by
  apply ge_of_tendsto (tendsto_finsetSum S fun a _ => tendsto_finsetSum S fun b _ =>
    (D.limit ξ c hc a b).const_mul (f a * f b))
  filter_upwards with n
  let v a := combine (ξ n) (fun i => combine (ξ n) (T.Q a i))
  have h := real_inner_self_nonneg (x := ∑ a ∈ S, f a • v a)
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    v,D.gram] at h
  rw [sum_comm] at h
  simpa only [mul_comm] using h

/-- The complex scalar Φ(A* A) is a nonnegative real for arbitrary
finitely supported complex coefficients. -/
theorem Levels.positive (ξ : ℕ → ι →₀ ℝ) (c : ι → ℝ)
    (hc : ∀ z, Tendsto (fun n => pair (ξ n) (ξ n) (T.N z)) F (𝓝 (c z)))
    (f : ι →₀ ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∑ a ∈ f.support, ∑ b ∈ f.support, conj (f a) * f b * (D.entry c a b : ℂ) = r := by
  have symm (a b) : D.entry c a b = D.entry c b a := by
    apply tendsto_nhds_unique (D.limit ξ c hc a b)
    apply (D.limit ξ c hc b a).congr
    intro n
    rw [← D.gram,← D.gram,real_inner_comm]
  refine ⟨_,add_nonneg (D.real_positive ξ c hc f.support (fun a => (f a).re))
    (D.real_positive ξ c hc f.support (fun a => (f a).im)),?_⟩
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,neg_mul,sub_neg_eq_add,
      add_mul,sum_add_distrib]
  · simp only [Complex.im_sum,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,neg_mul,← sub_eq_add_neg,
      sub_mul,sum_sub_distrib]
    rw [sub_eq_zero,sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [symm b a]; ring

end Triple

open MeasureTheory Set
variable {T : Triple ι H} {u v : ℝ} {s : ℕ} {B : Strands T s u}
  {G : DimensionGraph ι (2*cosh u)}

/-- Positivity for every complex linear combination, unit mass and a
single probability measure giving all the power moments of Φ. -/
theorem Model.class_state (M : Model B G) (D' : T.Levels)
    (ht : 2*cosh v ∈ spectrum ℝ M.A) :
    ∃ c : ι → ℝ, (∀ b j, ∑ i ∈ B.S b j, B.m b j i * c i = D v j) ∧
      (∀ f : ι →₀ ℂ, ∃ r : ℝ, 0 ≤ r ∧
        ∑ a ∈ f.support, ∑ b ∈ f.support, conj (f a) * f b * ((∑' z, T.N z a b * T.phi c z : ℝ) : ℂ) = r) ∧
      T.moment c 0 = 1 ∧
      ∃ μ : Measure (Icc (-(2*cosh u)) (2*cosh u)), IsProbabilityMeasure μ ∧
        ∀ j : ℕ, ∫ x, x.val ^ j ∂μ = T.moment c j := by
  obtain ⟨ξ,c,hc,hb,hl⟩ := B.coefficients G M.ha ht M.adj M.realAdj M.hr M.P M.mask
    M.hp M.split M.orth M.flip M.schur M.decomp
  refine ⟨c,hl,?_,?_⟩
  · simpa only [D'.product] using D'.positive ξ c hc
  let b := B.branch c hl
  have h0 (t) : ((b t).words 0).second = 1 := by
    obtain ⟨_,hr,_⟩ := (b t).singleton 0 (Nat.zero_le _)
    rw [((b t).words 0).simple hr]
    simp [D,p,chain]
  have ha (j) : Branch.mean b j ≤ D u j := by
    have he (t) : ((b t).words j).second ≤ D u j := by
      apply Word.second_le
      intro i hi
      rw [(b t).value j i hi]
      exact hb i
    unfold Branch.mean
    linarith [he true,he false]
  have h := T.positive ξ c hc
  rw [B.moment_word c hl] at h ⊢
  have unit : word (Branch.mean b) 0 = 1 := by
    change (((b true).words 0).second + ((b false).words 0).second)/2 = 1
    rw [h0,h0]; norm_num
  obtain ⟨Y,_,_,z,hz,hw⟩ := h.hankel (by linarith [one_le_cosh u] : 1 ≤ 2*cosh u)
    (fun j => word_bound ha (j+j))
  obtain ⟨μ,_,hm,_⟩ := hz.measure hw
  refine ⟨unit,μ,⟨?_⟩,hm⟩
  rw [← ENNReal.toReal_eq_one_iff]
  simpa [Measure.real] using (hm 0).trans unit

end SpectralBounds.Spectral
