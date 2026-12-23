module
public import SpectralBounds.Tower.ShadedWords

/-! A finite forward-closed family gives a finite family of products
xᘁ ⊗ y containing both unit summands and closed under the strand. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open CategoryTheory MonoidalCategory TauCeti TauCeti.SplitK0 Finset Real
open scoped Classical
local instance {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] :
    InnerProductSpace ℝ Y := InnerProductSpace.complexToReal

variable {ι : Type} {T : Triangle.Cups ι} {s : ℕ} {u : ℝ}
  {G : DimensionGraph ι (2*cosh u)}

def Triangle.Cups.unbounded (T : Triangle.Cups ι) : Prop :=
  Set.Infinite {i : ι | ∃ j, T.S.mult (tensorPow T.U j) i ≠ 0}

namespace WordGraph
variable (W : WordGraph T G s)

theorem root_support (x i : ι) (hi : i ∈ W.S (W.target x) 0) : i ∈ T.support x x := by
  let b := W.target x
  have hc : (W.S b 0).card ≤ 1 := by
    rw [← W.simple b 0 (Nat.zero_le _)]
    calc
      _ = ∑ _i ∈ W.S b 0, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun r hr => Nat.one_le_iff_ne_zero.mpr
        (pow_ne_zero _ ((W.mem b 0 r).mp hr).ne')
  have h := W.zero_entry b x x
  rw [Strands.entry,show W.strands.S b 0 = {i} from
    eq_singleton_iff_unique_mem.mpr ⟨hi,fun j hj => card_le_one.mp hc j hj i hi⟩,sum_singleton] at h
  by_contra hn
  simp [T.off x x i hn,Colouring.mask,colouring,b] at h

include W in
theorem move {x y z : ι} (hz : z ∈ T.support x y) (k : Fin (G.rank z)) :
    ∃ j, G.target z k ∈ T.support x (G.target y j) := by
  let i := G.target z k
  have pos : 0 < T.triple.N z x y := by
    obtain ⟨a,ha,eq⟩ := mem_map.mp hz
    change T.S.label.symm a = z at eq
    subst z
    change 0 < (simpleMultiplicities (T.S.left x ⊗ T.S.obj y) (T.S.label (T.S.label.symm a)) : ℝ)
    rw [Equiv.apply_symm_apply,Nat.cast_pos]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
  have edge : 0 < W.strands.edge i z := by
    rw [W.strands.symm]
    change 0 < G.multiplicity z i
    exact card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have h : 0 < ∑ j, T.triple.N i x (G.target y j) := by
    rw [W.assoc]
    exact sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (T.positive _ _ _))
      ⟨z,hz,mul_pos (Nat.cast_pos.mpr edge) pos⟩
  by_contra! hn
  exact h.ne' (sum_eq_zero fun j _ => T.off _ _ _ (hn j))

include W in
theorem powers (D : Finset ι) (roots : ∀ b, W.S b 0 ⊆ D)
    (closed : ∀ z ∈ D, ∀ k, G.target z k ∈ D) (n : ℕ) (i : ι) (hi : i ∉ D) :
    T.S.mult (tensorPow T.U n) i = 0 := by
  induction n generalizing i with
  | zero =>
    rw [add_mult W.unit]
    exact add_eq_zero.mpr ⟨not_ne_iff.mp (mt (T.S.mem _ _).mpr (fun h => hi (roots true h))),
      not_ne_iff.mp (mt (T.S.mem _ _).mpr (fun h => hi (roots false h)))⟩
  | succ n ih =>
    have h := W.tensor (tensorPow T.U n) i
    have step : of (tensorPow T.U n ⊗ T.U) = of (tensorPow T.U (n+1)) := by
      rw [← of_mul_of,← T.power,← pow_succ,T.power]
    have eq : simpleMultiplicities (tensorPow T.U n ⊗ T.U) =
        simpleMultiplicities (tensorPow T.U (n+1)) := by
      ext r
      have e := congrArg (fun a => (simpleBasis T.S.C).repr a r) step
      simpa only [simpleBasis_repr_of,Finsupp.mapRange_apply,Int.natCast_inj] using e
    unfold Triangle.Words.mult at h
    rw [eq] at h
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_zero]
    refine h.symm.trans (sum_eq_zero fun a ha => ?_)
    have mem : T.S.label.symm a ∈ D := by
      by_contra hn
      have e := ih _ hn
      unfold Triangle.Words.mult at e
      rw [Equiv.apply_symm_apply] at e
      exact Finsupp.mem_support_iff.mp ha e
    have z : G.multiplicity (T.S.label.symm a) i = 0 := by
      apply card_eq_zero.mpr
      exact filter_eq_empty_iff.mpr fun k _ e => hi (e ▸ closed _ mem k)
    rw [z,Nat.cast_zero,mul_zero]

include W in
theorem close_roots (S : Set ι) (hf : S.Finite) (hn : S.Nonempty)
    (closed : ∀ x ∈ S, ∀ k, G.target x k ∈ S) :
    ∃ D : Finset ι, (∀ b, W.S b 0 ⊆ D) ∧ (∀ z ∈ D, ∀ k, G.target z k ∈ D) := by
  let D := hf.toFinset.biUnion fun x => hf.toFinset.biUnion fun y => T.support x y
  have mem (i : ι) : i ∈ D ↔ ∃ x ∈ S, ∃ y ∈ S, i ∈ T.support x y := by
    simp only [D,mem_biUnion,hf.mem_toFinset]
  have step (i) (hi : i ∈ D) (k : Fin (G.rank i)) : G.target i k ∈ D := by
    obtain ⟨x,hx,y,hy,h⟩ := (mem i).mp hi
    obtain ⟨j,hj⟩ := W.move h k
    exact (mem _).mpr ⟨x,hx,_,closed y hy j,hj⟩
  obtain ⟨x,hx⟩ := hn
  have hpos : 0 < G.rank x := by
    by_contra! hz
    have ht := G.dim x
    have h : G.rank x = 0 := Nat.eq_zero_of_le_zero hz
    have h' : IsEmpty (Fin (G.rank x)) := by rw [h]; infer_instance
    rw [sum_of_isEmpty] at ht
    exact (mul_pos (by positivity : 0 < 2*cosh u)
      (zero_lt_one.trans_le (G.lower x))).ne ht
  let k : Fin (G.rank x) := ⟨0,hpos⟩
  have roots (b) : W.S b 0 ⊆ D := by
    have ex : ∃ y ∈ S, W.target y = b := by
      by_cases e : W.target x = b
      · exact ⟨x,hx,e⟩
      · exact ⟨_,closed x hx k,(W.opposite x k).trans (by revert e; cases W.target x <;> cases b <;> simp)⟩
    obtain ⟨y,hy,rfl⟩ := ex
    exact fun i hi => (mem _).mpr ⟨y,hy,y,hy,W.root_support y i hi⟩
  exact ⟨D,roots,step⟩

include W in
theorem escape (hd : T.unbounded) (S : Set ι) (hf : S.Finite) (hn : S.Nonempty) :
    ∃ x ∈ S, ∃ k, G.target x k ∉ S := by
  by_contra! closed
  obtain ⟨D,roots,step⟩ := W.close_roots S hf hn closed
  apply hd
  refine D.finite_toSet.subset ?_
  rintro i ⟨n,h⟩
  exact by_contra fun hi => h (W.powers D roots step n i hi)

def infinite (h : T.unbounded) : InfiniteGraph ι (2*cosh u) where
  toDimensionGraph := G
  escape := W.escape h

theorem contains (x : ι) (D : Finset ι) (roots : ∀ b, W.S b 0 ⊆ D) :
    x ∈ D.biUnion (T.support (T.dual x)) := by
  let b := W.target x
  have h := W.zero_entry b x x
  have nz : W.strands.entry b 0 x x ≠ 0 := by
    rw [h]
    simp [Colouring.mask,colouring,b]
  by_contra hn
  apply nz
  refine sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
  have off := T.off (T.dual x) i x fun hx => hn (mem_biUnion.mpr ⟨i,roots b hi,hx⟩)
  have eq : T.S.label (T.dual x) = (T.S.label x).dual := T.S.label.apply_symm_apply _
  have val (a b c : ι) : T.triple.N c a b =
      (fusionCoeff ℂ (T.S.label a) (T.S.label c) (T.S.label b) : ℝ) := by
    rw [fusionCoeff_eq_simpleMultiplicities_rightDual_tensor]
    rfl
  rw [val,eq,fusionCoeff_dual_left,← val] at off
  exact off

include W in
/-- One infinite component rules out finite components, even if the
category contains simples outside the tensor powers of the strand. -/
theorem propagate (x : ι) (S : Set ι) (hf : S.Finite) (hn : S.Nonempty)
    (closed : ∀ y ∈ S, ∀ k, G.target y k ∈ S) :
    ∃ D : Finset ι, x ∈ D ∧ ∀ z ∈ D, ∀ k, G.target z k ∈ D := by
  obtain ⟨D,roots,step⟩ := W.close_roots S hf hn closed
  refine ⟨_,W.contains x D roots,?_⟩
  intro z hz k
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp hz
  obtain ⟨j,hj⟩ := W.move h k
  exact mem_biUnion.mpr ⟨_,step y hy j,hj⟩

end WordGraph
end SpectralBounds.Spectral
