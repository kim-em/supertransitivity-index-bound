module
public import SpectralBounds.Tower.WordGraph

/-! The two root objects split the tensor unit. Closing a simple is
supported on its ending root, and the other action of the two roots
determines its starting side. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti Real
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
local instance {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] :
    InnerProductSpace ℝ Y := InnerProductSpace.complexToReal

variable {ι : Type}
  {T : Triangle.Cups ι} {s : ℕ} {u : ℝ} {G : DimensionGraph ι (2*cosh u)}

namespace RootPair
variable (W : RootPair T)

def inc : ∀ b, W.seed b ⟶ 𝟙_ T.S.C
  | true => biprod.inl ≫ W.roots.inv
  | false => biprod.inr ≫ W.roots.inv

def ret : ∀ b, 𝟙_ T.S.C ⟶ W.seed b
  | true => W.roots.hom ≫ biprod.fst
  | false => W.roots.hom ≫ biprod.snd

theorem retract (b : Bool) : W.inc b ≫ W.ret b = 𝟙 _ := by
  cases b <;> simp [inc,ret]

def shade (b : Bool) := W.ret b ≫ W.inc b

theorem partition : W.shade true + W.shade false = 𝟙 _ := by
  simp only [shade,inc,ret,Category.assoc,← Preadditive.comp_add]
  rw [← Category.assoc biprod.fst,← Category.assoc biprod.snd,← Preadditive.add_comp,
    biprod.total,Category.id_comp,Iso.hom_inv_id]

theorem idem (b : Bool) : W.shade b ≫ W.shade b = W.shade b := by
  rw [shade,Category.assoc,← Category.assoc (W.inc b),W.retract,Category.id_comp]

theorem normalized (b : Bool) : T.S.scalar (W.shade b) = 1 := by
  rw [← leftTrace_unit (W.shade b),shade,leftTrace_comm,W.retract,W.root]

theorem on_shade (scalar : ∀ (b : Bool) (f : W.seed b ⟶ W.seed b), ∃ c : ℂ, c • 𝟙 _ = f)
    {b : Bool} {d : 𝟙_ T.S.C ⟶ 𝟙_ T.S.C} (h : d ≫ W.shade b = d) :
    d = T.S.scalar d • W.shade b := by
  have h' : W.shade b ≫ d = d := by
    rw [← leftTrace_unit (W.shade b ≫ d),leftTrace_comm,leftTrace_unit,h]
  obtain ⟨c,hc⟩ := scalar b (W.inc b ≫ d ≫ W.ret b)
  have hc' : d = c • W.shade b := by
    calc
      d = W.shade b ≫ d ≫ W.shade b := by rw [h,h']
      _ = W.ret b ≫ (W.inc b ≫ d ≫ W.ret b) ≫ W.inc b := by simp [shade,Category.assoc]
      _ = _ := by rw [← hc,Linear.smul_comp,Linear.comp_smul,Category.id_comp,shade]
  have t := congrArg T.S.scalar hc'
  rw [map_smul,W.normalized,smul_eq_mul,mul_one] at t
  exact hc'.trans (by rw [t])

theorem close (scalar : ∀ (b : Bool) (f : W.seed b ⟶ W.seed b), ∃ c : ℂ, c • 𝟙 _ = f)
    {x : ι} {b : Bool} (he : T.S.obj x ◁ W.shade b = 𝟙 _) :
    leftDim (T.S.obj x) = (T.S.d x : ℂ) • W.shade b := by
  let d := leftDim (T.S.obj x)
  have h : d ≫ W.shade b = d := by
    unfold d
    rw [← leftTrace_id,← leftTrace_comp_whiskerLeft_scalar,he]
    simp
  have v : T.S.scalar d = (T.S.d x : ℂ) := by rw [← T.S.size,leftTrace_id]
  exact (W.on_shade scalar h).trans (by rw [v])

theorem binary (X : T.S.C) [Simple X] (f : X ⟶ X) (h : f ≫ f = f) :
    f = 0 ∨ f = 𝟙 _ := by
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ f
  symm at hc
  rw [hc,Linear.smul_comp,Linear.comp_smul,Category.id_comp,smul_smul] at h
  have e := smul_left_injective ℂ (id_ne_zero X) h
  have t : c * (c-1) = 0 := by rw [mul_sub,mul_one,e,sub_self]
  rcases mul_eq_zero.mp t with h0|h1
  · left; rw [hc,h0,zero_smul]
  · right; rw [hc,sub_eq_zero.mp h1,one_smul]

def source (i : ι) := decide (W.shade true ▷ T.S.obj i = 𝟙 _)

theorem colour (b : Bool) (i : ι) :
    W.shade b ▷ T.S.obj i = if b = W.source i then 𝟙 _ else 0 := by
  have h := congrArg (fun a => a ▷ T.S.obj i) W.partition
  simp only [MonoidalPreadditive.add_whiskerRight,id_whiskerRight] at h
  let := Simple.of_iso (λ_ (T.S.obj i))
  have e := binary (T := T) (𝟙_ T.S.C ⊗ T.S.obj i) (W.shade true ▷ T.S.obj i)
    (by rw [← comp_whiskerRight,W.idem])
  rcases e with e|e
  · rw [e,zero_add] at h
    cases b <;> simp [source,e,h,Ne.symm (id_ne_zero (𝟙_ T.S.C ⊗ T.S.obj i))]
  · rw [e,add_eq_left] at h
    cases b <;> simp [source,e,h]

def target (i : ι) := decide (T.S.obj i ◁ W.shade true = 𝟙 _)

theorem end_colour (b : Bool) (i : ι) :
    T.S.obj i ◁ W.shade b = if W.target i = b then 𝟙 _ else 0 := by
  have h := congrArg (fun a => T.S.obj i ◁ a) W.partition
  simp only [MonoidalPreadditive.whiskerLeft_add,whiskerLeft_id] at h
  let := Simple.of_iso (ρ_ (T.S.obj i))
  have e := binary (T := T) (T.S.obj i ⊗ 𝟙_ T.S.C) (T.S.obj i ◁ W.shade true)
    (by rw [← whiskerLeft_comp,W.idem])
  rcases e with e|e
  · rw [e,zero_add] at h
    cases b <;> simp [target,e,h,Ne.symm (id_ne_zero (T.S.obj i ⊗ 𝟙_ T.S.C))]
  · rw [e,add_eq_left] at h
    cases b <;> simp [target,e,h]

end RootPair

namespace WordGraph
variable (W : WordGraph T G s)

theorem root_scalar (b : Bool) (f : W.seed b ⟶ W.seed b) :
    ∃ c : ℂ, c • 𝟙 _ = f := by
  have h : Module.finrank ℂ (W.seed b ⟶ W.seed b) = 1 :=
    (W.squares b 0).trans (W.simple b 0 (by omega))
  refine exists_smul_eq_of_finrank_eq_one h ?_ f
  intro hz
  have ht := W.root b
  simp [hz] at ht

open TauCeti.SplitK0
theorem root_action (x : ι) (b : Bool) : of (T.S.obj x ⊗ W.strand b 0) =
    if W.target x = b then of (T.S.obj x) else 0 := by
  change of (T.S.obj x ⊗ W.seed b) = _
  let X := T.S.obj x
  let i := X ◁ W.inc b ≫ (ρ_ X).hom
  let r := (ρ_ X).inv ≫ X ◁ W.ret b
  have h : i ≫ r = 𝟙 _ := by
    simp only [i,r,Category.assoc,Iso.hom_inv_id_assoc,← whiskerLeft_comp,W.retract,
      whiskerLeft_id]
  have k : r ≫ i = (ρ_ X).inv ≫ (X ◁ W.shade b) ≫ (ρ_ X).hom := by
    rw [RootPair.shade,whiskerLeft_comp]
    simp only [i,r,Category.assoc]
  have e : X ◁ W.shade b = _ := W.end_colour b x
  rw [e] at k
  split_ifs at k ⊢ with hx
  · apply of_congr
    exact ⟨i,r,h,by simpa [X] using k⟩
  · rw [of_eq_zero_iff,CategoryTheory.Limits.IsZero.iff_id_eq_zero]
    have kk : r ≫ i = 0 := by simpa [X] using k
    rw [← h,← Category.id_comp i,← h,Category.assoc,Category.assoc,← Category.assoc r,kk]
    simp

include W in
theorem edges (x : ι) : (of (T.S.obj x) : SplitK0 T.S.C) * of T.U =
    ∑ k, of (T.S.obj (G.target x k)) := by
  apply (simpleBasis T.S.C).repr.injective
  ext a
  obtain ⟨r,rfl⟩ := T.S.label.surjective a
  rw [of_mul_of,simpleBasis_repr_of,Finsupp.mapRange_apply]
  change (T.S.mult (T.S.obj x ⊗ T.U) r : ℤ) = _
  rw [← W.edge,map_sum,sum_apply]
  simp [-simpleBasis_apply,of_eq_simpleBasis,Triangle.Words.obj,DimensionGraph.multiplicity,
    Finsupp.single_apply,eq_comm,Finset.sum_boole]

theorem opposite (x : ι) (k : Fin (G.rank x)) : W.target (G.target x k) = !(W.target x) := by
  suffices W.target (G.target x k) ≠ W.target x by
    cases h : W.target x <;> cases g : W.target (G.target x k) <;> simp_all
  intro same
  let b := W.target x
  have hz : of (W.strand b 0) * of T.U * of (W.strand b 0) = 0 := by
    rw [of_mul_of,of_mul_of,of_eq_zero_iff]
    exact W.odd b
  have h := congrArg (fun a => (of (T.S.obj x) : SplitK0 T.S.C) * a) hz
  simp only [← mul_assoc,mul_zero] at h
  rw [of_mul_of,W.root_action,ite_eq_left (show W.target x = b from rfl),W.edges,Finset.sum_mul] at h
  have t := congrArg (fun a => (simpleBasis T.S.C).repr a (T.S.label (G.target x k))) h
  simp only [of_mul_of,W.root_action,map_sum,sum_apply,map_zero,zero_apply] at t
  have pos (i) : 0 ≤ ((simpleBasis T.S.C).repr
      (if W.target (G.target x i) = b then of (T.S.obj (G.target x i)) else 0))
        (T.S.label (G.target x k)) := by
    split <;> simp [simpleBasis_repr_of,Finsupp.single_apply]
    split <;> norm_num
  have v := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp t k (Finset.mem_univ _)
  rw [ite_eq_left same] at v
  simp [simpleBasis_repr_of,Triangle.Words.obj] at v

def colouring : Colouring G := ⟨W.target,W.opposite⟩

end WordGraph
end SpectralBounds.Spectral
