module
public import SpectralBounds.Graphs.Adjacency
public import SpectralBounds.Spectrum.GraphComparison
import Mathlib.Tactic.Ring

/-! From the local matrix recursion to the action on the regular representation. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Finset Real
open scoped Classical InnerProductSpace
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : Triple ι H} {s : ℕ} {u : ℝ} {B : Strands T s u}
  {G : DimensionGraph ι (2*cosh u)} {C : Colouring G}

def Strands.entry (B : Strands T s u) (b : Bool) (j : ℕ) (x y : ι) : ℝ :=
  ∑ i ∈ B.S b j, B.m b j i * T.N i x y

structure Regular (B : Strands T s u) (C : Colouring G) : Prop where
  schur : ∀ i, ∃ a b, Schur (T.N i) T.d (T.d i) (C.mask a) (C.mask b)
  zero : ∀ b x y, B.entry b 0 x y = C.mask b x * (if x = y then 1 else 0)
  one : ∀ b x y, B.entry b 1 x y =
    C.mask b x * ∑ i, if G.target x i = y then 1 else 0
  step : ∀ b j x y, B.entry b (j+2) x y + B.entry b j x y =
    ∑ i, B.entry (!b) (j+1) (G.target x i) y

namespace Regular
variable (E : Regular B C) {R : Space ι ℝ →L[ℝ] Space ι ℝ}
  (adj : ∀ w x, R w x = ∑ i, w (G.target x i))
  {w : Space ι ℝ} {ξ : ι →₀ ℝ} (hw : ∀ i, ξ i = w i)

include hw in
theorem delta (x : ι) : ∑ y ∈ ξ.support, ξ y * (if x = y then 1 else 0) = w x := by
  simp [← hw,mul_ite]
  exact Eq.symm

include E adj hw in
theorem action (j : ℕ) (b : Bool) (x : ι) :
    ∑ y ∈ ξ.support, ξ y * B.entry b j x y = C.mask b x * strand R w j x := by
  induction j using Nat.twoStepInduction generalizing b x with
  | zero =>
    simp only [E.zero,mul_left_comm (ξ _) (C.mask b x),← mul_sum,delta hw,strand]
  | one =>
    simp only [E.one,mul_left_comm (ξ _) (C.mask b x),← mul_sum,strand,adj]
    simp only [mul_sum]
    rw [sum_comm]
    simp only [← mul_sum,delta hw]
  | more j ih ik =>
    have h (i) : C.mask (!b) (G.target x i) = C.mask b x := by
      simp [Colouring.mask,C.edge]
    simp only [eq_sub_of_add_eq (E.step b j x _),mul_sub,sum_sub_distrib,ih]
    simp only [mul_sum]
    rw [sum_comm]
    simp only [ik,h,← mul_sum]
    change _ = C.mask b x * (R (strand R w (j+1)) x - strand R w j x)
    rw [adj,mul_sub]

include E adj hw in
theorem decomp (b : Bool) (j : ℕ) :
    ∑ i ∈ B.S b j, B.m b j i * pair ξ ξ (T.N i) = ⟪strand R w j,C.P b w⟫_ℝ := by
  rw [lp.inner_eq_tsum,tsum_eq_sum (s := ξ.support)]
  · unfold pair
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm,real_inner_comm,Real.inner_apply,C.apply,← hw x]
    have h := E.action adj hw j b x
    calc
      _ = ξ x * ∑ y ∈ ξ.support, ξ y * B.entry b j x y := by
        simp only [Strands.entry,mul_sum]
        refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => ?_
        ring
      _ = _ := by rw [h]; ring
  · intro x hx
    have e := Finsupp.notMem_support_iff.mp hx
    simp [C.apply,← hw x,e]

def model (E : Regular B C) (J : G.Reversal) : Model B G :=
  let hd : 0 < 2*cosh u := mul_pos (by norm_num) (cosh_pos _)
  { A := J.adjacency hd
    R := J.adjacency hd
    ha := J.selfAdjoint hd
    bipartite := C.absolute (J.apply hd)
    adj := J.apply hd
    realAdj := J.apply hd
    hr := J.symmetric hd
    P := C.P
    mask := C.mask
    hp := C.sq
    split := C.split
    orth := C.orth
    flip := C.flip (J.apply hd)
    schur := E.schur
    decomp := fun _ _ h => E.decomp (J.apply hd) h }

theorem infinite {Γ : InfiniteGraph ι (2*cosh u)}
    {c : Colouring Γ.toDimensionGraph} (e : Regular B c) (J : Γ.toDimensionGraph.Reversal)
    (hs : 29 ≤ s) (hq : 17/10 ≤ exp u) :
    ‖J.adjacency (K := ℂ) (mul_pos (by norm_num) (cosh_pos u))‖ ≤
      2*cosh ((1+28/(s:ℝ))*u/2) ∧ 2*cosh ((1+28/(s:ℝ))*u/2) < 2*cosh u :=
  Model.infinite (Γ := Γ) (e.model J) hs hq
