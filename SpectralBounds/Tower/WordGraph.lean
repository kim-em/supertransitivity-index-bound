module
public import SpectralBounds.SubfactorTheorems
public import SpectralBounds.Degree.KernelStep
public import SpectralBounds.Tower.ShadeRank
public import SpectralBounds.Positivity.Strip
public import SpectralBounds.Spectrum.Regular
public import SpectralBounds.Positivity.Bending
import Mathlib.Tactic.Ring

/-! Path multiplicities, strand dimensions and the expansion of words. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open Finset Real
open scoped Classical InnerProductSpace
open CategoryTheory MonoidalCategory TauCeti TauCeti.SplitK0
local instance {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] :
    InnerProductSpace ℝ Y := InnerProductSpace.complexToReal

variable {ι : Type}
variable {T : Triangle.Cups ι} {s : ℕ} {u : ℝ}
  {G : DimensionGraph ι (2*cosh u)} {C : Colouring G}

namespace DimensionGraph
variable {δ : ℝ}

def multiplicity (G : DimensionGraph ι δ) (i r : ι) :=
  #{k | G.target i k = r}

def shift (G : DimensionGraph ι δ) (f : ι → ℝ) (i : ι) := ∑ k, f (G.target i k)

theorem transfer (G : DimensionGraph ι δ) (f : ι → ℝ) (S U : Finset ι)
    (m n : ι → ℝ)
    (step : ∀ r, ∑ i ∈ S, m i * G.multiplicity i r = n r)
    (off : ∀ r ∉ U, n r = 0) :
    ∑ i ∈ S, m i * G.shift f i = ∑ r ∈ U, n r * f r := by
  let W := U ∪ S.biUnion fun i => univ.image (G.target i)
  have h (i) (hi : i ∈ S) : G.shift f i = ∑ r ∈ W, G.multiplicity i r * f r := by
    have t : (↑(univ : Finset (Fin (G.rank i))) : Set _).MapsTo (G.target i) W :=
      fun k hk => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hk⟩)
    unfold shift
    rw [← sum_fiberwise_of_maps_to t]
    refine sum_congr rfl fun r _ => ?_
    calc
      _ = ∑ _k ∈ univ.filter (fun k => G.target i k = r), f r :=
        sum_congr rfl fun k hk => congrArg f (mem_filter.mp hk).2
      _ = _ := by simp [multiplicity]
  rw [sum_congr rfl (fun i hi => congrArg (m i * ·) (h i hi))]
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,step]
  exact (sum_subset (subset_union_left (s₂ := S.biUnion fun i => univ.image (G.target i)))
    (fun r _ hr => by rw [off r hr,zero_mul])).symm

def between (G : DimensionGraph ι δ) (x y : ι) :=
  { e : G.Edge // e.1 = x ∧ G.dst e = y }

theorem card_between (G : DimensionGraph ι δ) (x y : ι) :
    Nat.card (G.between x y) = G.multiplicity x y := by
  let f : {i // G.target x i = y} → G.between x y :=
    fun i => ⟨⟨x,i.val⟩,rfl,i.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,hi⟩ ⟨j,hj⟩ h
      have t : (⟨x,i⟩ : G.Edge) = ⟨x,j⟩ := congrArg Subtype.val h
      cases t
      rfl
    · rintro ⟨⟨z,i⟩,h,t⟩
      change z = x at h
      subst z
      exact ⟨⟨i,t⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

theorem Reversal.symm {G : DimensionGraph ι δ} (J : G.Reversal) (x y : ι) :
    G.multiplicity x y = G.multiplicity y x := by
  let f : G.between x y → G.between y x :=
    fun e => ⟨J.rev e.val,(J.src _).trans e.property.2,(J.tgt _).trans e.property.1⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => Subtype.ext (J.rev.injective (congrArg Subtype.val h))
    · rintro ⟨e,h,t⟩
      obtain ⟨d,rfl⟩ := J.rev.surjective e
      exact ⟨⟨d,(J.tgt _).symm.trans t,(J.src _).symm.trans h⟩,rfl⟩
  rw [← card_between,← card_between]
  exact Nat.card_congr (Equiv.ofBijective f hf)

def byEnds (G : DimensionGraph ι δ) : G.Edge ≃
    Σ p : ι × ι, {i // G.target p.1 i = p.2} where
  toFun e := ⟨(e.1,G.dst e),e.2,rfl⟩
  invFun e := ⟨e.1.1,e.2.val⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨x,y⟩,i,h⟩
    dsimp only at i h ⊢
    subst y
    rfl

def reverseOfSymm (G : DimensionGraph ι δ)
    (h : ∀ x y, G.multiplicity x y = G.multiplicity y x) : G.Reversal := by
  let swap (p : ι × ι) : {i // G.target p.1 i = p.2} ≃ {j // G.target p.2 j = p.1} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact h _ _)
  let e := Equiv.sigmaCongr (Equiv.prodComm ι ι) (β₁ := fun p => {i // G.target p.1 i = p.2})
    (β₂ := fun p => {i // G.target p.1 i = p.2}) swap
  exact {
    rev := (G.byEnds.trans e).trans G.byEnds.symm
    src _ := rfl
    tgt a := (swap (a.1,G.dst a) ⟨a.2,rfl⟩).property }

end DimensionGraph

open CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts

theorem RootPair.cross_of_odd (W : RootPair T)
    (odd : ∀ b, IsZero ((W.seed b ⊗ T.U) ⊗ W.seed b)) (b : Bool) :
    of (W.seed b) * of T.U = of T.U * of (W.seed (!b)) := by
  let r (c : Bool) := of (W.seed c)
  have total : r b + r (!b) = 1 := by
    have t : r true + r false = 1 := by
      rw [one_def,of_congr W.roots,of_biprod]
    cases b
    · exact (add_comm _ _).trans t
    · exact t
  have z (c) : r c * of T.U * r c = 0 := by
    unfold r
    rw [of_mul_of,of_mul_of,of_eq_zero_iff]
    exact odd c
  change r b * of T.U = of T.U * r (!b)
  calc
    _ = r b * of T.U * r (!b) := by
      have t := congrArg (r b * of T.U * ·) total
      rwa [mul_add,z,zero_add,mul_one,eq_comm] at t
    _ = _ := by
      have t := congrArg (fun x => x * of T.U * r (!b)) total
      rwa [add_mul,add_mul,z,add_zero,one_mul] at t

structure WordGraph (T : Triangle.Cups ι) (G : DimensionGraph ι (2*cosh u)) (s : ℕ) extends RootPair T where
  dim : T.triple.d = G.d
  initial : ∀ j, j ≤ s → FirstSplit.rank T (FirstSplit.power T (seed true) j)
    (FirstSplit.power T (seed true) j) = catalan j
  different : FirstSplit.rank T (FirstSplit.power T (seed true) (s+1))
    (FirstSplit.power T (seed true) (s+1)) ≠ catalan (s+1)
  odd : ∀ b, IsZero ((seed b ⊗ T.U) ⊗ seed b)
  edge : ∀ i r, G.multiplicity i r = T.S.mult (T.S.obj i ⊗ T.U) r

namespace WordGraph
variable (W : WordGraph T G s)

include W in
theorem symmetric (x y : ι) : G.multiplicity x y = G.multiplicity y x := by
  have h := (tensorRightHomLinearEquiv ℂ (T.S.obj x) T.U T.Uᘁ (T.S.obj y)).finrank_eq
  have e : simpleMultiplicities (T.S.obj y ⊗ T.Uᘁ) = simpleMultiplicities (T.S.obj y ⊗ T.U) :=
    simpleMultiplicities_eq_of_iso ((tensorLeft (T.S.obj y)).mapIso T.selfDual)
  rw [finrank_homTo_simple_eq_simpleMultiplicities,finrank_hom_simple_eq_simpleMultiplicities,e] at h
  simp only [Triangle.Words.obj,SimpleClasses.classOf_repr] at h
  rw [W.edge,W.edge]
  exact h

include W in
def reversal : G.Reversal := G.reverseOfSymm W.symmetric

include W in
theorem tensor (X : T.S.C) (r : ι) :
    (∑ a ∈ (simpleMultiplicities X).support, (simpleMultiplicities X a : ℝ) *
      G.multiplicity (T.S.label.symm a) r) = (T.S.mult (X ⊗ T.U) r : ℝ) := by
  have e : (of X : SplitK0 T.S.C) * of T.U = of (X ⊗ T.U) := of_mul_of _ _
  rw [of_eq_sum X,Finsupp.sum,Finset.sum_mul] at e
  have h := congrArg (fun x => (simpleBasis T.S.C).repr x (T.S.label r)) e
  simp only [smul_mul_assoc,of_mul_of,map_sum,map_nsmul,simpleBasis_repr_of,
    sum_apply,smul_apply,Finsupp.mapRange_apply] at h
  simp only [nsmul_eq_mul] at h
  simp only [W.edge,Triangle.Words.mult,Triangle.Words.obj,Equiv.apply_symm_apply]
  exact_mod_cast h

def strand (b : Bool) (j : ℕ) := (KernelStep.stage T (W.seed b) j).src

def firstIso (b : Bool) : W.strand b 0 ⊗ T.U ≅ W.strand b 1 :=
  KernelStep.first T (W.seed b)

theorem one (b : Bool) : of (W.strand b 0 ⊗ T.U) = of (W.strand b 1) :=
  of_congr (W.firstIso b)

theorem unit : of (tensorPow T.U 0) = of (W.strand true 0) + of (W.strand false 0) := by
  rw [tensorPow_zero,of_congr W.roots,of_biprod]
  rfl

abbrev S (b : Bool) (j : ℕ) := T.S.support (W.strand b j)
abbrev m (b : Bool) (j : ℕ) := T.S.mult (W.strand b j)

theorem mem (b : Bool) (j : ℕ) (i : ι) : i ∈ W.S b j ↔ 0 < W.m b j i :=
  (T.S.mem _ _).trans Nat.pos_iff_ne_zero.symm

theorem dimension_sum (T : Triangle.Cups ι) (X : T.S.C) :
    (↑(∑ i ∈ T.S.support X, T.S.mult X i * T.S.d i : ℝ) : ℂ) =
      T.S.scalar (leftTrace (𝟙 X)) := by
  have id (p : ι) : T.S.mat (𝟙 X) p = 1 := by
    ext i j
    change T.S.entries (T.S.orthonormal T.S.positive) (𝟙 X) p i j = _
    rw [Triangle.Words.entry,Category.comp_id,Module.Basis.repr_self,Finsupp.single_apply,
      Matrix.one_apply]
    simp only [@eq_comm _ j]
  have h := T.S.trace (𝟙 X)
  rw [Triangle.tr,tsum_eq_sum (s := T.S.support X)] at h
  · simpa only [id,Matrix.trace_one,Fintype.card_fin,mul_comm (T.S.d _ : ℂ),Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast] using h
  · intro i hi
    have z : T.S.mult X i = 0 := not_ne_iff.mp (mt (T.S.mem X i).mpr hi)
    simp [id,z]

theorem base (b : Bool) : ∑ i ∈ W.S b 0, W.m b 0 i * G.d i = 1 := by
  have h := (dimension_sum T (W.strand b 0)).trans (W.root b)
  rw [← W.dim]
  exact_mod_cast h

theorem add_mult {X Y Z : T.S.C} (e : of X = of Y + of Z) (r : ι) :
    T.S.mult X r = T.S.mult Y r + T.S.mult Z r := by
  have h := congrArg (fun x => (simpleBasis T.S.C).repr x (T.S.label r)) e
  simp only [map_add,add_apply,simpleBasis_repr_of,Finsupp.mapRange_apply] at h
  unfold Triangle.Words.mult
  exact_mod_cast h

theorem start (f : ι → ℝ) : ∑ i ∈ T.triple.S 0, T.A 0 i * f i =
    (∑ i ∈ W.S true 0, W.m true 0 i * f i) + ∑ i ∈ W.S false 0, W.m false 0 i * f i := by
  let U := T.triple.S 0 ∪ W.S true 0 ∪ W.S false 0
  have extendSum (b : Bool) (h : W.S b 0 ⊆ U) :
      ∑ i ∈ W.S b 0, W.m b 0 i * f i = ∑ i ∈ U, W.m b 0 i * f i :=
    sum_subset h fun i _ hi => by rw [Nat.eq_zero_of_not_pos (mt (W.mem b 0 i).mpr hi)]; simp
  have h : T.triple.S 0 ⊆ U := subset_union_left.trans subset_union_left
  rw [sum_subset h (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi,zero_mul]),
    extendSum true (subset_union_right.trans subset_union_left),extendSum false subset_union_right,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change (T.S.mult (tensorPow T.U 0) i : ℝ) * _ = _
  rw [add_mult W.unit,Nat.cast_add,add_mul]

theorem tensor_nat (b : Bool) (j : ℕ) (r : ι) :
    ∑ i ∈ W.S b j, W.m b j i * G.multiplicity i r = T.S.mult (W.strand b j ⊗ T.U) r := by
  have h := W.tensor (W.strand b j) r
  rw [S,Triangle.Words.support,sum_map]
  simp only [Equiv.toEmbedding_apply,m,Triangle.Words.mult,Equiv.apply_symm_apply]
  unfold Triangle.Words.mult at h
  exact_mod_cast h

theorem first (b : Bool) (r : ι) :
    ∑ i ∈ W.S b 0, W.m b 0 i * G.multiplicity i r = W.m b 1 r := by
  rw [W.tensor_nat]
  have t := congrArg (fun x => (simpleBasis T.S.C).repr x (T.S.label r)) (W.one b)
  simp only [simpleBasis_repr_of,Finsupp.mapRange_apply,Int.natCast_inj] at t
  exact t

def flatten (S : Triangle.Strips ι) (X : S.C) :
    Triangle.Mat (S.mult X) (S.mult X) ≃ₗ[ℂ]
      ((Σ p : ↥(S.support X), Fin (S.mult X p) × Fin (S.mult X p)) → ℂ) where
  toFun m p := m p.1 p.2.1 p.2.2
  invFun f p i j := f ⟨⟨p,(S.mem X p).mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩,i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_eq (T : Triangle.Cups ι) (X : T.S.C) :
    FirstSplit.rank T X X = ∑ i ∈ T.S.support X, T.S.mult X i ^ 2 := by
  unfold FirstSplit.rank
  rw [(T.S.mat.trans (flatten T.S X)).finrank_eq,Module.finrank_pi,Fintype.card_sigma]
  simp [pow_two]
  exact Finset.sum_attach (T.S.support X) (fun i => T.S.mult X i * T.S.mult X i)

theorem squares (b : Bool) (j : ℕ) :
    FirstSplit.rank T (W.strand b j) (W.strand b j) = ∑ i ∈ W.S b j, W.m b j i ^ 2 :=
  rank_eq T (W.strand b j)

theorem root_rank (b : Bool) : FirstSplit.rank T (W.strand b 0) (W.strand b 0) = 1 := by
  have lower (i : ι) : (W.m b 0 i : ℝ) ≤ W.m b 0 i * G.d i :=
    le_mul_of_one_le_right (by positivity) (G.lower _)
  have upper : ∑ i ∈ W.S b 0, W.m b 0 i ≤ 1 := by
    exact_mod_cast (sum_le_sum (s := W.S b 0) (fun i _ => lower i)).trans_eq (W.base b)
  obtain ⟨p,hp⟩ : (W.S b 0).Nonempty := by
    by_contra! h
    have t := W.base b
    rw [h,sum_empty] at t
    exact zero_ne_one t
  have pos := (W.mem b 0 p).mp hp
  have le (i) (hi : i ∈ W.S b 0) : W.m b 0 i ≤ 1 :=
    (single_le_sum (f := W.m b 0) (fun _ _ => Nat.zero_le _) hi).trans upper
  have e (i) (hi : i ∈ W.S b 0) : W.m b 0 i = 1 :=
    le_antisymm (le i hi) ((W.mem b 0 i).mp hi)
  rw [W.squares,sum_congr rfl (g := W.m b 0) (fun i hi => by simp [e i hi])]
  exact le_antisymm upper (pos.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hp))

def mass (T : Triangle.Cups ι) (G : DimensionGraph ι (2*cosh u)) (X : T.S.C) :=
  ∑ i ∈ T.S.support X, T.S.mult X i * G.d i

theorem mass_zero (X : T.S.C) (h : IsZero X) : mass T G X = 0 := by
  simp [mass,Triangle.Words.mult,(simpleMultiplicities_eq_zero_iff X).mpr h]

include W in
theorem growth (X Y Z : T.S.C) (e : X ⊗ T.U ≅ Z ⊞ Y) :
    2 * mass T G X ≤ mass T G Z + mass T G Y := by
  let U := T.S.support Z ∪ T.S.support Y
  have off (A : T.S.C) (i) (hi : i ∉ T.S.support A) : T.S.mult A i = 0 :=
    not_ne_iff.mp (mt (T.S.mem A i).mpr hi)
  have pad (A : T.S.C) (h : T.S.support A ⊆ U) :
      mass T G A = ∑ i ∈ U, T.S.mult A i * G.d i :=
    sum_subset h fun i _ hi => by rw [off A i hi,Nat.cast_zero,zero_mul]
  have bound (i) : 2 * G.d i ≤ G.shift G.d i := by
    rw [DimensionGraph.shift,G.dim]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.one_le_cosh u]) (by linarith [G.lower i])
  rw [pad _ subset_union_left,pad _ subset_union_right,← sum_add_distrib]
  simp only [← add_mul]
  trans ∑ i ∈ T.S.support X, (T.S.mult X i : ℝ) * G.shift G.d i
  · rw [mass,mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound i) (by positivity)
  apply le_of_eq
  apply G.transfer
  · intro r
    have t := W.tensor X r
    rw [add_mult ((of_congr e).trans (of_biprod _ _))] at t
    rw [Triangle.Words.support,sum_map]
    simpa only [Triangle.Words.mult,Equiv.toEmbedding_apply,Equiv.apply_symm_apply,Nat.cast_add] using t
  · intro i hi
    simp only [U,mem_union,not_or] at hi
    simp [off _ _ hi.1,off _ _ hi.2]

def fork (b : Bool) (j : ℕ) (hj : 1 ≤ j) :
    W.strand b j ⊗ T.U ≅ W.strand b (j+1) ⊞ W.strand b (j-1) :=
  KernelStep.fork T (mass T G) mass_zero W.growth (W.seed b) (W.base b) (W.root_rank b) j hj

theorem branch (b : Bool) (j : ℕ) (hj : 1 ≤ j) :
    of (W.strand b j ⊗ T.U) = of (W.strand b (j+1)) + of (W.strand b (j-1)) :=
  (of_congr (W.fork b j hj)).trans (of_biprod _ _)

theorem step (b : Bool) (j : ℕ) (hj : 1 ≤ j) (r : ι) :
    ∑ i ∈ W.S b j, W.m b j i * G.multiplicity i r =
      W.m b (j+1) r + W.m b (j-1) r := by
  rw [W.tensor_nat]
  exact add_mult (W.branch b j hj) r

theorem cross (b : Bool) :
    of (W.strand b 0) * of T.U = of T.U * of (W.strand (!b) 0) :=
  W.cross_of_odd W.odd b

abbrev boxDim (b : Bool) (j : ℕ) := FirstSplit.rank T (FirstSplit.power T (W.strand b 0) j)
  (FirstSplit.power T (W.strand b 0) j)

theorem both (b : Bool) (j : ℕ) : W.boxDim b j = W.boxDim true j := by
  cases b
  · cases j with
    | zero => simp [boxDim,FirstSplit.power,W.root_rank]
    | succ j => exact FirstSplit.change_source T _ _ (W.cross false) (W.cross true) j
  · rfl

theorem agree (b : Bool) (j : ℕ) (h : j ≤ s) : W.boxDim b j = catalan j :=
  (W.both b j).trans (W.initial j h)

theorem proper (b : Bool) : W.boxDim b (s+1) ≠ catalan (s+1) :=
  (W.both b (s+1)).trans_ne W.different

theorem simple (b : Bool) (j : ℕ) (h : j ≤ s) :
    ∑ i ∈ W.S b j, W.m b j i ^ 2 = 1 := by
  have t := FirstSplit.excess T (W.strand b) (W.firstIso b) (W.fork b) (W.agree b) j (by omega)
  rw [W.squares] at t
  change _ + _ = 1 + W.boxDim b j at t
  rw [W.agree b j h] at t
  exact Nat.add_right_cancel t

theorem split (b : Bool) : 2 ≤ ∑ i ∈ W.S b (s+1), W.m b (s+1) i ^ 2 := by
  rw [← W.squares]
  exact FirstSplit.split T (W.strand b) (W.firstIso b) (W.fork b) (W.agree b) (W.proper b)

def eval (b : Bool) (f : ι → ℝ) (j : ℕ) := ∑ i ∈ W.S b j, W.m b j i * f i

theorem shift (b : Bool) (f : ι → ℝ) :
    W.eval b (G.shift f) = extend (W.eval b f) := by
  funext j
  have z (l i) (hi : i ∉ W.S b l) : W.m b l i = 0 := by
    rwa [W.mem,not_lt,Nat.le_zero] at hi
  cases j with
  | zero =>
    rw [extend]
    exact G.transfer f _ _ _ _ (fun r => by exact_mod_cast W.first b r)
      (fun i hi => by simp [z 1 i hi])
  | succ j =>
    rw [extend]
    let U := W.S b (j+2) ∪ W.S b j
    have t (l) (hl : W.S b l ⊆ U) :
        W.eval b f l = ∑ i ∈ U, W.m b l i * f i :=
      sum_subset hl (fun i _ hi => by simp [z l i hi])
    rw [t _ subset_union_left,t _ subset_union_right,← sum_add_distrib]
    simp only [← add_mul]
    apply G.transfer
    · intro r
      exact_mod_cast W.step b (j+1) (by omega) r
    · intro i hi
      simp only [U,mem_union,not_or] at hi
      simp [z _ _ hi.1,z _ _ hi.2]

theorem dimension (b : Bool) (j : ℕ) : W.eval b G.d j = D u j := by
  have h (i) : extend (W.eval b G.d) i = 2*cosh u * W.eval b G.d i := by
    rw [← W.shift,eval,eval,mul_sum]
    exact sum_congr rfl fun r _ => by rw [DimensionGraph.shift,G.dim,mul_left_comm]
  induction j using Nat.twoStepInduction with
  | zero => simpa [eval,D,p,chain] using W.base b
  | one =>
    have h0 : W.eval b G.d 0 = 1 := W.base _
    simpa [extend,h0,D,p,chain] using h 0
  | more j ih ik =>
    have t := h (j+1)
    rw [extend,ih,ik] at t
    rw [D,recurrence]
    exact eq_sub_of_add_eq t

include W in
theorem paths (k : ℕ) (r : ι) : ∑ i ∈ T.triple.S k, T.A k i * G.multiplicity i r =
    T.A (k+1) r := by
  have h := W.tensor (tensorPow T.U k) r
  have e : (of (tensorPow T.U k ⊗ T.U) : SplitK0 T.S.C) = of (tensorPow T.U (k+1)) := by
    rw [← of_mul_of,← T.power,← T.power,pow_succ]
  have t := congrArg (fun x => (simpleBasis T.S.C).repr x (T.S.label r)) e
  simp only [simpleBasis_repr_of,Finsupp.mapRange_apply,Int.natCast_inj] at t
  unfold Triangle.Words.mult at h
  rw [t] at h
  rw [show T.triple.S k = (simpleMultiplicities (tensorPow T.U k)).support.map
    T.S.label.symm.toEmbedding from rfl,sum_map]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro a _
  change (simpleMultiplicities (tensorPow T.U k) (T.S.label (T.S.label.symm a)) : ℝ) * _ = _
  rw [Equiv.apply_symm_apply]
  rfl

include W in
theorem paths' (f : ι → ℝ) (k : ℕ) :
    ∑ i ∈ T.triple.S (k+1), T.A (k+1) i * f i =
      ∑ i ∈ T.triple.S k, T.A k i * G.shift f i :=
  (G.transfer f _ _ _ _ (W.paths k) (fun _ h => Finsupp.notMem_support_iff.mp h)).symm

theorem expansion (f : ι → ℝ) (k : ℕ) : ∑ i ∈ T.triple.S k, T.A k i * f i =
    word (fun j => W.eval true f j + W.eval false f j) k := by
  induction k generalizing f with
  | zero => exact W.start f
  | succ k ih =>
    rw [W.paths' f k,ih,W.shift,W.shift,word,word,Function.iterate_succ_apply]
    apply congrArg (fun a => (extend^[k] a) 0)
    funext j
    cases j <;> simp only [extend]
    ring

def strands (W : WordGraph T G s) : Strands T.triple s u where
  dim i := by rw [W.dim]; exact lt_of_lt_of_le zero_lt_one (G.lower i)
  S := W.S
  m := W.m
  mem := W.mem
  mass b j := by rw [W.dim]; exact W.dimension b j
  simple := W.simple
  split := W.split
  edge := G.multiplicity
  symm := W.reversal.symm
  step := W.step
  expand := W.expansion
