module
public import SpectralBounds.Tower.WordGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! At the first fork, either there are three edges besides the
predecessor or one of two outgoing edges continues. Two terminal
edges contradict the dimension equation when the norm exceeds two. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.DimensionGraph
open Finset Real
open scoped Classical

variable {V : Type} {δ : ℝ} (G : DimensionGraph V δ) (J : G.Reversal)

private theorem target_cast {x y : V} (h : x = y) (i : Fin (G.rank x)) :
    G.target y (Fin.cast (congrArg G.rank h) i) = G.target x i := by
  subst y
  rfl

include J in
theorem reverse_target (x : V) (i : Fin (G.rank x)) :
    ∃ k : Fin (G.rank (G.target x i)), G.target (G.target x i) k = x := by
  let e := J.rev ⟨x,i⟩
  let h : e.1 = G.target x i := J.src ⟨x,i⟩
  exact ⟨Fin.cast (congrArg G.rank h) e.2, (target_cast G h e.2).trans (J.tgt ⟨x,i⟩)⟩

include J in
theorem edge_floor (hd : 0 < δ) (x : V) (i : Fin (G.rank x)) :
    G.d x / δ ≤ G.d (G.target x i) := by
  obtain ⟨k,hk⟩ := G.reverse_target J x i
  rw [div_le_iff₀ hd, mul_comm, ← G.dim]
  simpa [hk] using
    (single_le_sum (s := univ) (f := fun j => G.d (G.target (G.target x i) j))
      (fun j _ => (Reversal.pos G _).le) (mem_univ k))

include J in
theorem sum_floor (hd : 0 < δ) (x : V) (S : Finset (Fin (G.rank x))) :
    (S.card : ℝ) * (G.d x / δ) ≤ ∑ i ∈ S, G.d (G.target x i) := by
  simpa [sum_const,nsmul_eq_mul] using sum_le_sum
    (s := S) (f := fun _ => G.d x / δ) (g := fun i => G.d (G.target x i))
    (fun i _ => G.edge_floor J hd x i)

include J in
theorem edge_continues (hd : 2 < δ) (x : V) (i : Fin (G.rank x))
    (hr : 2 ≤ G.rank (G.target x i)) :
    G.d x * (1 / (δ - 1/δ)) ≤ G.d (G.target x i) := by
  let y := G.target x i
  obtain ⟨k,hk⟩ := G.reverse_target J x i
  let S := (univ : Finset (Fin (G.rank y))).erase k
  have hS : 1 ≤ S.card := by
    simp [S, card_erase_of_mem]
    change 2 ≤ G.rank y at hr
    omega
  have hsum := G.sum_floor J (by linarith : 0 < δ) y S
  have hrow : (∑ j ∈ S, G.d (G.target y j)) + G.d x = δ * G.d y := by
    rw [← hk, sum_erase_add _ _ (mem_univ k), G.dim]
  have hlow : G.d y / δ ≤ (S.card : ℝ) * (G.d y / δ) :=
    le_mul_of_one_le_left (div_nonneg (Reversal.pos G y).le (by linarith))
      (by exact_mod_cast hS)
  have hd' : 0 < δ - 1/δ := by
    have e : 1 / δ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  rw [mul_one_div, div_le_iff₀ hd']
  change G.d x ≤ G.d y * (δ - 1/δ)
  rw [mul_sub, mul_comm (G.d y) δ, mul_one_div]
  linarith

include J in
theorem edge_terminal (hd : 0 < δ) (x : V) (i : Fin (G.rank x))
    (hr : G.rank (G.target x i) = 1) :
    G.d (G.target x i) = G.d x / δ := by
  obtain ⟨k,hk⟩ := G.reverse_target J x i
  have hrow := G.dim (G.target x i)
  have hS : (univ : Finset (Fin (G.rank (G.target x i)))) = {k} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    simpa using hr.le
  rw [hS,sum_singleton,hk] at hrow
  exact (eq_div_iff hd.ne').mpr (by linarith)

include J in
theorem fork_row (hd : 2 < δ) (x : V) (p : Fin (G.rank x))
    (hr : 3 ≤ G.rank x) (hp : G.d (G.target x p) ≤ G.d x) :
    G.d (G.target x p) / G.d x + 1/δ + 1 / (δ - 1/δ) ≤ δ := by
  have hd0 : 0 < δ := by linarith
  have hhalf : 1 / δ < 1 := (div_lt_one hd0).mpr (by linarith)
  have hd1 : 0 < δ - 1/δ := by linarith
  suffices h : G.d (G.target x p) + G.d x * (1/δ) + G.d x * (1 / (δ - 1/δ)) ≤
      δ * G.d x by
    have eq := div_le_div_of_nonneg_right h (Reversal.pos G x).le
    rw [add_div,add_div] at eq
    simpa only [mul_comm (G.d x), mul_div_cancel_right₀ _ (Reversal.pos G x).ne'] using eq
  let S := (univ : Finset (Fin (G.rank x))).erase p
  have hrow : (∑ i ∈ S, G.d (G.target x i)) + G.d (G.target x p) = δ * G.d x := by
    rw [sum_erase_add _ _ (mem_univ p), G.dim]
  have hS : S.card = G.rank x - 1 := by simp [S, card_erase_of_mem]
  by_cases hmore : 4 ≤ G.rank x
  · have hcard : 3 ≤ (S.card : ℝ) := by exact_mod_cast (show 3 ≤ S.card by omega)
    have h3 := mul_le_mul_of_nonneg_right hcard (div_nonneg (Reversal.pos G x).le hd0.le)
    have hh : 1 / (δ - 1/δ) ≤ 2 / δ := by
      rw [div_le_div_iff₀ hd1 hd0]
      suffices 2 / δ ≤ δ by linarith
      rw [div_le_iff₀ hd0]
      nlinarith
    have hh' := mul_le_mul_of_nonneg_left hh (Reversal.pos G x).le
    simp only [mul_one_div] at hh' ⊢
    rw [show G.d x * (2 / δ) = 2 * (G.d x / δ) by ring] at hh'
    linarith [G.sum_floor J hd0 x S]
  · have hs : S.card = 2 := by omega
    by_cases hcontinue : ∃ i ∈ S, 2 ≤ G.rank (G.target x i)
    · obtain ⟨j,hj,hjr⟩ := hcontinue
      have htail := G.sum_floor J hd0 x (S.erase j)
      rw [card_erase_of_mem hj, hs, show 2 - 1 = (1:ℕ) by decide, Nat.cast_one, one_mul] at htail
      have hsplit := sum_erase_add S (fun i => G.d (G.target x i)) hj
      have hh := G.edge_continues J hd x j hjr
      simp only [mul_one_div] at hh ⊢
      linarith
    · have hleaf (i : Fin (G.rank x)) (hi : i ∈ S) : G.d (G.target x i) = G.d x / δ := by
        obtain ⟨k,_⟩ := G.reverse_target J x i
        apply G.edge_terminal J hd0 x i
        have hpos := k.isLt
        have := not_le.mp (fun h => hcontinue ⟨i,hi,h⟩)
        omega
      rw [sum_congr rfl hleaf, sum_const, nsmul_eq_mul, hs] at hrow
      have aux : 2 * (G.d x / δ) < G.d x := by
        calc
          _ = (2/δ) * G.d x := by ring
          _ < 1 * G.d x :=
            mul_lt_mul_of_pos_right ((div_lt_one hd0).mpr hd) (Reversal.pos G x)
          _ = _ := one_mul _
      nlinarith [mul_pos (sub_pos.mpr hd) (Reversal.pos G x)]

end SpectralBounds.Spectral.DimensionGraph

namespace SpectralBounds.Spectral
open Real

/-- Ratio of successive dimensions of a finite path with endpoint
value one and dimension parameter `δ`. -/
private def chainRatio (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1 / (δ - chainRatio δ n)

private theorem chainRatio_le_one {δ : ℝ} (hδ : 2 ≤ δ) (n : ℕ) :
    chainRatio δ n ≤ 1 := by
  induction n with
  | zero => simp [chainRatio]
  | succ n ih =>
    rw [chainRatio]
    exact (div_le_one (by linarith)).mpr (by linarith)

private theorem chainRatio_mono {δ : ℝ} (hδ : 2 ≤ δ) : Monotone (chainRatio δ) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    simp only [chainRatio]
    exact one_div_nonneg.mpr (by linarith)
  | succ n ih =>
    change 1 / (δ - chainRatio δ n) ≤ 1 / (δ - chainRatio δ (n+1))
    exact one_div_le_one_div_of_le (by linarith [chainRatio_le_one hδ (n+1)]) (by linarith)

private theorem chainRatio_anti {δ δ' : ℝ} (hδ : 2 ≤ δ) (h : δ ≤ δ') (n : ℕ) :
    chainRatio δ' n ≤ chainRatio δ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [chainRatio]
    exact one_div_le_one_div_of_le (by linarith [chainRatio_le_one hδ n]) (by linarith)

private theorem chainRatio_eq {δ : ℝ} (hδ : 2 ≤ δ) (n : ℕ) :
    chainRatio δ (n+1) = p n δ / p (n+1) δ := by
  induction n with
  | zero => simp [chainRatio,p,chain,TauCeti.qInt_two]
  | succ n ih =>
    have hne : p (n+1) δ ≠ 0 := by linarith [(growing hδ (n+1)).1]
    have eq : δ - p n δ / p (n+1) δ = p (n+2) δ / p (n+1) δ := by
      rw [recurrence]
      field_simp
    rw [chainRatio,ih,eq,one_div,inv_div]

private theorem chainRatio_29 : 869/1000 ≤ chainRatio (929/460) 29 := by
  norm_num [chainRatio]

/-- The short-arm contribution and the first 29 steps of the long
arm force `δ > 929/460`. -/
theorem fork_delta_floor {δ : ℝ} {s : ℕ} (hδ : 2 < δ) (hs : 29 ≤ s)
    (hf : p (s-1) δ / p s δ + 1/δ + 1 / (δ - 1/δ) ≤ δ) :
    929/460 < δ := by
  by_contra! h
  have heq : chainRatio δ s = p (s-1) δ / p s δ := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    simpa using chainRatio_eq hδ.le n
  rw [← heq] at hf
  have hr := ((chainRatio_29.trans (chainRatio_anti hδ.le h 29)).trans
    (chainRatio_mono hδ.le hs))
  have h1 : 1 / (929/460 : ℝ) ≤ 1/δ :=
    one_div_le_one_div_of_le (by linarith) h
  have h2 : 1 / ((929/460 : ℝ) - 1/(929/460 : ℝ)) ≤ 1 / (δ - 1/δ) := by
    apply one_div_le_one_div_of_le
    · have e : 1 / δ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    · linarith
  have hsum := add_le_add (add_le_add hr h1) h2
  norm_num at hsum
  linarith

theorem exp_floor_of_delta_floor {u : ℝ} (hu : 0 < u) (hδ : 929/460 < 2*cosh u) :
    23/20 < exp u := by
  by_contra! hq
  have hq₁ : 1 < exp u := by simpa using exp_lt_exp.mpr hu
  have hd : 2*cosh u = exp u + 1/exp u := by
    rw [cosh_eq,exp_neg,one_div]
    ring
  have hprod : 0 ≤ ((23/20 : ℝ) - exp u) * (exp u - 20/23) :=
    mul_nonneg (sub_nonneg.mpr hq) (by linarith)
  have hh : exp u + 1/exp u ≤ (929/460 : ℝ) := by
    apply le_of_mul_le_mul_right _ (exp_pos u)
    rw [add_mul, div_mul_cancel₀ _ (exp_pos u).ne']
    nlinarith only [hprod]
  rw [hd] at hδ
  exact (not_lt_of_ge hh) hδ

namespace WordGraph
open Finset
open scoped Classical
variable {ι : Type} {T : Triangle.Cups ι} {u : ℝ} {s : ℕ}
  {G : DimensionGraph ι (2*cosh u)} (W : WordGraph T G s)

private theorem singleton_strand (b : Bool) (j : ℕ) (hj : j ≤ s) :
    ∃ r, W.S b j = {r} ∧ W.m b j r = 1 := by
  have h := W.simple b j hj
  have hc : (W.S b j).card ≤ 1 := by
    calc
      _ = ∑ _i ∈ W.S b j, (1:ℕ) := by simp
      _ ≤ ∑ i ∈ W.S b j, W.m b j i ^ 2 :=
        sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr
          (pow_ne_zero _ ((W.mem b j i).mp hi).ne')
      _ = 1 := h
  have hne : (W.S b j).Nonempty := by
    by_contra e
    simp [not_nonempty_iff_eq_empty.mp e] at h
  obtain ⟨r,hr⟩ := card_eq_one.mp (le_antisymm hc (card_pos.mpr hne))
  rw [hr,sum_singleton] at h
  exact ⟨r,hr,by nlinarith⟩

private theorem next_total (b : Bool) : 2 ≤ ∑ r ∈ W.S b (s+1), W.m b (s+1) r := by
  by_contra! h
  have eq (r : ι) (hr : r ∈ W.S b (s+1)) : W.m b (s+1) r ^ 2 = W.m b (s+1) r := by
    have hle : W.m b (s+1) r ≤ 1 :=
      (single_le_sum (fun _ _ => Nat.zero_le _) hr).trans (by omega)
    have hpos := (W.mem b (s+1) r).mp hr
    simp [show W.m b (s+1) r = 1 by omega]
  have hs := W.split b
  rw [sum_congr rfl eq] at hs
  exact (not_le_of_gt h) hs

include W in
theorem fork_at_discrepancy (hs : 1 ≤ s) (b : Bool) :
    ∃ (x : ι) (i : Fin (G.rank x)), 3 ≤ G.rank x ∧ G.d x = D u s ∧ G.d (G.target x i) = D u (s-1) := by
  obtain ⟨x,hx,hm⟩ := singleton_strand W b s le_rfl
  obtain ⟨y,hy,hn⟩ := singleton_strand W b (s-1) (by omega)
  have hD (j : ℕ) (r : ι) (hr : W.S b j = {r}) (hm : W.m b j r = 1) :
      G.d r = D u j := by
    simpa [eval,hr,hm] using W.dimension b j
  have hstep (r : ι) : G.multiplicity x r = W.m b (s+1) r + W.m b (s-1) r := by
    simpa [hx,hm] using W.step b s hs r
  have pred (r : ι) : W.m b (s-1) r = if r = y then 1 else 0 := by
    split_ifs with h
    · subst r; exact hn
    · exact Nat.eq_zero_of_not_pos (fun hr => h (by simpa [hy] using (W.mem b (s-1) r).mpr hr))
  have hpos : 0 < G.multiplicity x y := by rw [hstep,hn]; omega
  obtain ⟨i, hi⟩ := card_pos.mp hpos
  have hi' : G.target x i = y := (mem_filter.mp hi).2
  let U := insert y (W.S b (s+1))
  have hmap : (↑(univ : Finset (Fin (G.rank x))) : Set _).MapsTo (G.target x) U := by
    intro a ha
    by_contra hb
    have hz : W.m b (s+1) (G.target x a) = 0 := Nat.eq_zero_of_not_pos
      (fun hc => hb (mem_insert_of_mem ((W.mem b (s+1) _).mpr hc)))
    have hne : G.target x a ≠ y := fun hc => hb (hc ▸ mem_insert_self _ _)
    have t : 0 < G.multiplicity x (G.target x a) := card_pos.mpr ⟨a, by simp⟩
    simp [hstep,pred,hz,hne] at t
  have hr := card_eq_sum_card_fiberwise hmap
  change (univ : Finset (Fin (G.rank x))).card = ∑ r ∈ U, G.multiplicity x r at hr
  simp only [card_univ,Fintype.card_fin] at hr
  simp only [hstep,pred,sum_add_distrib] at hr
  have hsum : (∑ r ∈ U, if r = y then 1 else 0 : ℕ) = 1 := by simp [U]
  rw [hsum] at hr
  have hle : (∑ r ∈ W.S b (s+1), W.m b (s+1) r) ≤ ∑ r ∈ U, W.m b (s+1) r :=
    sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun _ _ _ => Nat.zero_le _)
  exact ⟨x,i,by have e := next_total W b; omega,hD s x hx hm,hi' ▸ hD (s-1) y hy hn⟩

include W in
/-- A sufficiently long initial string forces the spectral parameter
past 23/20 by the local graph structure at the first discrepancy. -/
theorem exp_floor (hu : 0 < u) (hs : 29 ≤ s) : 23/20 < exp u := by
  obtain ⟨x,i,hr,hx,hi⟩ := W.fork_at_discrepancy (by omega) true
  have hδ : 2 < 2*cosh u := by
    linarith [cosh_strictMonoOn (show 0 ∈ Set.Ici (0:ℝ) from le_rfl) hu.le hu, cosh_zero]
  have hle : G.d (G.target x i) ≤ G.d x := by
    rw [hx,hi]
    have e := (growing hδ.le (s-1)).2
    simpa only [D, show s - 1 + 1 = s by omega] using e
  have h := G.fork_row W.reversal hδ x i hr hle
  rw [hx,hi] at h
  exact exp_floor_of_delta_floor hu (fork_delta_floor hδ hs h)

end WordGraph
end SpectralBounds.Spectral
