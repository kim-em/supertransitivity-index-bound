module
public import TauCeti.Combinatorics.PlanarMatching.Basic

/-! The two noncrossing matchings fixed by rotation through one pair.
A single adjacent pair determines the matching by propagation. -/
@[expose] public section
noncomputable section
namespace TauCeti.PlanarMatching
open Finset
open scoped Classical
variable {j : ℕ} (P : PlanarMatching (2*j))

def clearCaps : Prop :=
  ∀ i, i.val % 2 = 0 → (P.val.val i).val ≠ i.val + 1

def turn (i : Fin (2*j)) : Fin (2*j) :=
  ⟨if i.val + 2 < 2*j then i.val + 2 else i.val + 2 - 2*j,by split <;> omega⟩

def fixed : Prop := ∀ i, P.val.val (turn i) = turn (P.val.val i)

/-- Pair each odd numbered point with the next even point, reading cyclically. -/
def partner (i : Fin (2*j)) : Fin (2*j) :=
  ⟨if i.val = 0 then 2*j-1 else if i.val % 2 = 0 then i.val-1
    else if i.val+1 = 2*j then 0 else i.val+1,by split_ifs <;> omega⟩

theorem partner_invol : Function.Involutive (partner (j := j)) := by
  intro i
  apply Fin.ext
  generalize h : partner i = k
  simp only [partner,Fin.ext_iff] at h ⊢
  split_ifs at * <;> omega

theorem partner_ne (i : Fin (2*j)) : partner i ≠ i := by
  intro h
  have t := congrArg Fin.val h
  simp only [partner] at t
  split_ifs at t <;> omega

def necklace (j : ℕ) : PlanarMatching (2*j) :=
  ⟨⟨partner_invol.toPerm, isPerfectMatching_iff.mpr ⟨partner_invol,partner_ne⟩⟩,
    Equiv.Perm.isNoncrossingMatching_iff.mpr (by
      intro i k hik hk
      change k < partner i at hk
      change ¬ partner i < partner k
      simp only [Fin.lt_def,partner] at *
      split_ifs at * <;> omega)⟩

theorem necklace_fixed (j : ℕ) : (necklace j).fixed := by
  intro i
  apply Fin.ext
  change (partner (turn i)).val = (turn (partner i)).val
  generalize ht : turn i = t
  generalize hp : partner i = p
  simp only [Fin.ext_iff,turn,partner] at ht hp ⊢
  split_ifs at * <;> omega

theorem necklace_clear (hj : 2 ≤ j) : (necklace j).clearCaps := by
  intro i he
  simp only [necklace,Function.Involutive.coe_toPerm,partner]
  split_ifs at * <;> omega

theorem propagate (Q : PlanarMatching (2*j)) (hf : P.fixed) (hg : Q.fixed)
    (i : Fin (2*j)) (eq : P.val.val i = Q.val.val i) (v : Fin (2*j))
    (hv : v.val % 2 = i.val % 2) : P.val.val v = Q.val.val v := by
  have forward (u : Fin (2*j)) (h : P.val.val u = Q.val.val u) (n : ℕ)
      (hn : u.val + 2*n < 2*j) : ∀ v : Fin (2*j), v.val = u.val + 2*n →
        P.val.val v = Q.val.val v := by
    induction n with
    | zero =>
      intro v hv
      rwa [show v = u by omega]
    | succ n ih =>
      intro v hv
      let w : Fin (2*j) := ⟨u.val+2*n,by omega⟩
      have e := ih (by omega) w rfl
      have he : v = turn w := by
        apply Fin.ext
        simp only [w,turn]
        split <;> omega
      rw [he,hf,hg,e]
  let l : Fin (2*j) := ⟨2*j-2+i.val%2,by omega⟩
  have hl := forward i eq (j-1-i.val/2) (by omega) l (by unfold l; simp; omega)
  have h1 : (turn l).val = i.val%2 := by simp only [turn,l]; split <;> omega
  have hs : P.val.val (turn l) = Q.val.val (turn l) := by rw [hf,hg,hl]
  exact forward (turn l) hs (v.val/2) (by omega) v (by omega)

theorem unique (hj : 1 ≤ j) (hc : P.clearCaps) (hf : P.fixed) : P = necklace j := by
  obtain ⟨i,hi⟩ := P.exists_val_apply_eq_val_add_one (by omega)
  have ho : i.val % 2 = 1 := by
    have := hc i
    omega
  have eq : P.val.val i = (necklace j).val.val i := by
    apply Fin.ext
    simp only [necklace,Function.Involutive.coe_toPerm,partner]
    split_ifs <;> omega
  have odd (v : Fin (2*j)) (hv : v.val % 2 = 1) : P.val.val v = (necklace j).val.val v :=
    P.propagate _ hf (necklace_fixed j) i eq v (hv.trans ho.symm)
  apply PlanarMatching.ext
  intro v
  by_cases h : v.val % 2 = 1
  · exact odd v h
  have e : ((necklace j).val.val v).val % 2 = 1 := by
    generalize ht : (necklace j).val.val v = t
    simp only [Fin.ext_iff,necklace,Function.Involutive.coe_toPerm,partner] at ht
    split_ifs at ht <;> omega
  apply P.val.val.injective
  rw [P.val.apply_apply,odd _ e,(necklace j).val.apply_apply]

theorem no_one (P : PlanarMatching (2*1)) : ¬P.clearCaps := by
  intro h
  obtain ⟨i,t⟩ := P.exists_val_apply_eq_val_add_one (by decide)
  exact h i (by omega) t

def adjacent (i : Fin (2*j)) : Fin (2*j) :=
  ⟨if i.val % 2 = 0 then i.val+1 else i.val-1,by split <;> omega⟩

theorem adjacent_invol : Function.Involutive (adjacent (j := j)) := by
  intro i
  apply Fin.ext
  generalize h : adjacent i = k
  simp only [adjacent,Fin.ext_iff] at h ⊢
  split_ifs at * <;> omega

theorem adjacent_ne (i : Fin (2*j)) : adjacent i ≠ i := by
  intro he
  simp only [adjacent,Fin.ext_iff] at he
  split at he <;> omega

def pairs (j : ℕ) : PlanarMatching (2*j) :=
  ⟨⟨adjacent_invol.toPerm,isPerfectMatching_iff.mpr ⟨adjacent_invol,adjacent_ne⟩⟩,
    Equiv.Perm.isNoncrossingMatching_iff.mpr (by
      intro i k hik hk
      change k < adjacent i at hk
      simp only [Fin.lt_def,adjacent] at hik hk
      split at hk <;> omega)⟩

theorem pairs_fixed (j : ℕ) : (pairs j).fixed := by
  intro i
  apply Fin.ext
  change (adjacent (turn i)).val = (turn (adjacent i)).val
  generalize ht : turn i = t
  generalize hp : adjacent i = p
  simp only [Fin.ext_iff,turn,adjacent] at ht hp ⊢
  split_ifs at * <;> omega

theorem pairs_cap (hj : 1 ≤ j) : ¬(pairs j).clearCaps := by
  intro hc
  exact hc ⟨0,by omega⟩ rfl rfl

theorem pairs_unique (hc : ¬P.clearCaps) (hf : P.fixed) :
    P = pairs j := by
  unfold clearCaps at hc
  push Not at hc
  obtain ⟨i,hi,he⟩ := hc
  have eq : P.val.val i = (pairs j).val.val i := by
    apply Fin.ext
    simpa [pairs,adjacent,hi] using he
  have even (v : Fin (2*j)) (hv : v.val % 2 = 0) : P.val.val v = (pairs j).val.val v :=
    P.propagate _ hf (pairs_fixed j) i eq v (hv.trans hi.symm)
  apply PlanarMatching.ext
  intro v
  by_cases h : v.val % 2 = 0
  · exact even v h
  have e : ((pairs j).val.val v).val % 2 = 0 := by
    change (adjacent v).val % 2 = 0
    simp only [adjacent]
    split <;> omega
  apply P.val.val.injective
  rw [P.val.apply_apply,even _ e,(pairs j).val.apply_apply]

def pairRotate := PlanarMatching.rotate _ (PlanarMatching.rotate _ P)

theorem turn_eq (i : Fin (2*j)) : turn i = finRotate _ (finRotate _ i) := by
  have h (x : Fin (2*j)) : (finRotate _ x).val =
      if x.val+1 < 2*j then x.val+1 else 0 := by
    generalize 2*j = n at x ⊢
    cases n with
    | zero => exact Fin.elim0 x
    | succ n =>
      simp only [finRotate_apply,Fin.val_add_one,Fin.ext_iff,Fin.val_last]
      split_ifs <;> omega
  apply Fin.ext
  simp only [turn,h]
  split_ifs <;> omega

theorem moves (i : Fin (2*j)) : P.pairRotate.val.val (turn i) = turn (P.val.val i) := by
  rw [turn_eq,turn_eq]
  exact (PlanarMatching.rotate_apply_val_apply (PlanarMatching.rotate _ P)
    (finRotate _ i)).trans (congrArg (finRotate _) (PlanarMatching.rotate_apply_val_apply
      P i))

end TauCeti.PlanarMatching
