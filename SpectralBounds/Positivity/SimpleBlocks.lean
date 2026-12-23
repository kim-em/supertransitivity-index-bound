module
public import SpectralBounds.SubfactorTheorems
public import TauCeti.CategoryTheory.Semisimple.Finrank
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import SpectralBounds.Positivity.TraceBend
public import SpectralBounds.Positivity.Triangle
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor
public import TauCeti.CategoryTheory.Semisimple.Multiplicity
public import TauCeti.CategoryTheory.Semisimple.DualBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Reading a planar diagram from left to right. Opening a strip
at a vertical cut leaves the word ā p b, where p is the ordered list
of exposed legs. All matrices use ordinary simple multiplicity spaces. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.Triangle
open Matrix Finset
open scoped InnerProductSpace Classical
variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Mat (a b : ι → ℕ) := ∀ z, Matrix (Fin (a z)) (Fin (b z)) ℂ

def tr {a : ι → ℕ} (d : ι → ℝ) (x : Mat a a) := ∑' z, (d z : ℂ) * (x z).trace

open CategoryTheory MonoidalCategory TauCeti

namespace Words
variable (S : Words ι)
abbrev left (a : ι) := (S.obj a)ᘁ
/-- The exposed legs, bracketed to the right. A single leg carries no
redundant unit factor. -/
def bundle : List ι → S.C
  | [] => 𝟙_ S.C
  | [x] => S.obj x
  | x :: y :: r => S.obj x ⊗ bundle (y :: r)

def appendIso : ∀ p q, S.bundle p ⊗ S.bundle q ≅ S.bundle (p ++ q)
  | [], q => λ_ (S.bundle q)
  | [x], [] => ρ_ (S.obj x)
  | [_x], _y :: _r => Iso.refl _
  | x :: y :: r, q => (α_ (S.obj x) (S.bundle (y :: r)) (S.bundle q)) ≪≫
      (tensorLeft (S.obj x)).mapIso (appendIso (y :: r) q)

abbrev word (p : List ι) := tensorLeft (S.bundle p)

def join (p q : List ι) : S.word q ⋙ S.word p ≅ S.word (p++q) :=
  (tensorLeftTensor _ _).symm ≪≫ (curriedTensor S.C).mapIso (S.appendIso p q)

abbrev Row (p : List ι) (a b : ι) := S.obj a ⟶ (S.word p).obj (S.obj b)
variable {p q : List ι} {a b c : ι}
def stack (u : S.Row p a b) (v : S.Row q b c) : S.Row (p++q) a c :=
  u ≫ (S.word p).map v ≫ (S.join p q).hom.app (S.obj c)

open CategoryTheory.Limits SimpleClasses
variable {X Y Z : S.C}

def support (X : S.C) := (simpleMultiplicities X).support.map S.label.symm.toEmbedding

theorem mem (X : S.C) (p : ι) : p ∈ S.support X ↔ S.mult X p ≠ 0 := by
  simp [support,Finsupp.mem_support_iff,mult]

abbrev Bases := ∀ (X : S.C) (p : ι), Module.Basis (Fin (S.mult X p)) ℂ (S.obj p ⟶ X)

variable (b : S.Bases)

def entries : (X ⟶ Y) →ₗ[ℂ] Mat (S.mult X) (S.mult Y) where
  toFun f p i j := (b Y p).repr (b X p i ≫ f) j
  map_add' f g := by ext; simp [Preadditive.comp_add]; rfl
  map_smul' c f := by ext; simp [Linear.comp_smul]; rfl

theorem entry (f : X ⟶ Y) (p : ι) (i : Fin (S.mult X p)) (j : Fin (S.mult Y p)) :
    S.entries b f p i j = (b Y p).repr (b X p i ≫ f) j := rfl

theorem different {p t : ι} (h : t ≠ p) (u : S.obj p ⟶ S.obj t) : u = 0 := by
  by_contra hu
  have e := classOf_eq_iff_exists_ne_zero.2 ⟨u,hu⟩
  simp only [obj,classOf_repr] at e
  exact h (S.label.injective e.symm)

theorem resolve (X : S.C) :
    ∑ p ∈ S.support X, ∑ i, (b X p).homDual i ≫ b X p i = 𝟙 X := by
  refine (𝟭 S.C).hom_ext_of_simple fun T _ t => ?_
  simp only [Functor.id_map]
  obtain ⟨p,hp⟩ := S.label.surjective (classOf T)
  obtain ⟨e⟩ := (classOf_eq_iff_nonempty_iso (S.obj p) T).mp (by simpa [obj] using hp)
  suffices H : ∀ s : S.obj p ⟶ X,
      s ≫ ∑ z ∈ S.support X, ∑ i, (b X z).homDual i ≫ b X z i = s by
    simpa using congrArg (e.inv ≫ ·) (H (e.hom ≫ t))
  intro s
  simp only [Preadditive.comp_sum]
  rw [sum_eq_single p]
  · simp only [← Category.assoc,Module.Basis.comp_homDual,Linear.smul_comp,
      Category.id_comp,Module.Basis.sum_repr]
  · intro z _ hz
    refine sum_eq_zero fun i _ => ?_
    rw [← Category.assoc,S.different hz (s ≫ (b X z).homDual i),zero_comp]
  · intro hp
    have : IsEmpty (Fin (S.mult X p)) := by
      rw [not_ne_iff.mp (mt (S.mem X p).mpr hp)]
      infer_instance
    simp

theorem injective : Function.Injective (S.entries (X := X) (Y := Y) b) := by
  intro f g h
  have eq (p : ι) (i : Fin (S.mult X p)) : b X p i ≫ f = b X p i ≫ g := by
    apply (b Y p).repr.injective
    ext j
    exact congrArg (fun m => m p i j) h
  rw [← Category.id_comp f,← Category.id_comp g,← S.resolve b X]
  simp only [Preadditive.sum_comp,Category.assoc,eq]

theorem onto : Function.Surjective (S.entries (X := X) (Y := Y) b) := by
  intro m
  let r (p : ι) (i : Fin (S.mult X p)) := ∑ j, m p i j • b Y p j
  refine ⟨∑ p ∈ S.support X, ∑ i, (b X p).homDual i ≫ r p i,?_⟩
  ext p i j
  rw [entry,Preadditive.comp_sum,sum_eq_single p]
  · simp only [Preadditive.comp_sum,← Category.assoc,Module.Basis.apply_comp_homDual]
    simp [ite_comp,r,Module.Basis.repr_self,Finsupp.single_apply]
  · intro z _ hz
    rw [Preadditive.comp_sum]
    refine sum_eq_zero fun k _ => ?_
    rw [← Category.assoc,S.different hz (b X p i ≫ (b X z).homDual k),zero_comp]
  · exact fun hp => (hp ((S.mem X p).mpr (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)))).elim

def blocks : (X ⟶ Y) ≃ₗ[ℂ] Mat (S.mult X) (S.mult Y) :=
  LinearEquiv.ofBijective (S.entries b) ⟨S.injective b,S.onto b⟩

theorem block_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p : ι) :
    S.blocks b (f ≫ g) p = S.blocks b f p * S.blocks b g p := by
  ext i j
  change S.entries b _ _ _ _ = (S.entries b f p * S.entries b g p) i j
  simp only [Matrix.mul_apply,entry]
  conv_lhs => rw [← Category.assoc,← (b Y p).sum_repr (b X p i ≫ f),Preadditive.sum_comp]
  simp only [Linear.smul_comp,map_sum,map_smul]
  simp

theorem block_trace (size : ∀ p, S.scalar (leftTrace (𝟙 (S.obj p))) = (S.d p : ℂ))
    (f : X ⟶ X) : tr S.d (S.blocks b f) = S.scalar (leftTrace f) := by
  rw [tr,tsum_eq_sum (s := S.support X)]
  · have h : f = ∑ p ∈ S.support X, ∑ i, (b X p).homDual i ≫ b X p i ≫ f := by
      simp only [← Category.assoc,← Preadditive.sum_comp,S.resolve b X,Category.id_comp]
    conv_rhs => rw [h,leftTrace_sum,map_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [Matrix.trace,mul_sum,leftTrace_sum,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [leftTrace_comm,Module.Basis.comp_homDual,leftTrace_smul,map_smul,size,
      smul_eq_mul,mul_comm]
    rfl
  · intro p hp
    have : IsEmpty (Fin (S.mult X p)) := by
      rw [not_ne_iff.mp (mt (S.mem X p).mpr hp)]
      infer_instance
    simp [Matrix.trace]

theorem block_adjoint [DaggerCategory S.C] [DaggerLinear ℂ S.C]
    (orth : ∀ X p i, dagger (b X p i) = (b X p).homDual i)
    (f : X ⟶ Y) (p : ι) :
    S.blocks b (dagger f) p = (S.blocks b f p)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  change S.entries b (dagger f) p i j = star (S.entries b f p j i)
  rw [entry,entry]
  apply smul_left_injective ℂ (show 𝟙 (S.obj p) ≠ 0 from id_ne_zero _)
  dsimp only
  rw [← Module.Basis.comp_homDual,← dagger_id (S.obj p),← dagger_smul,
    ← Module.Basis.comp_homDual,dagger_comp,dagger_comp,← orth,← orth,dagger_dagger,
    Category.assoc]

variable [DaggerCategory S.C] [DaggerPreadditive S.C] [DaggerLinear ℂ S.C]

@[instance_reducible] def core (h : S.Positive) (X : S.C) (p : ι) :
    InnerProductSpace.Core ℂ (S.obj p ⟶ X) where
  inner f g := homPairing ℂ (S.obj p) X g (dagger f)
  conj_inner_symm f g := by
    symm
    rw [homPairing_eq_iff]
    have t := congrArg dagger (homPairing_smul_id (k := ℂ) f (dagger g))
    rw [dagger_smul,dagger_id,dagger_comp,dagger_dagger] at t
    exact t.symm
  re_inner_nonneg f := by
    by_cases hf : f = 0
    · simp [hf]
    exact (h X p f hf).le
  add_left f g u := by simp [dagger_add]
  smul_left f g r := by simp [dagger_smul]
  definite f hf := by
    by_contra hn
    have t := h X p f hn
    rw [hf] at t
    simp at t

def orthonormal (h : S.Positive) : S.Bases := fun X p => by
  let := S.core h X p
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := S.obj p ⟶ X)
  let : InnerProductSpace ℂ (S.obj p ⟶ X) := .ofCore _
  have n : Module.finrank ℂ (S.obj p ⟶ X) = S.mult X p := by
    simpa only [obj,classOf_repr,mult] using finrank_hom_simple_eq_simpleMultiplicities ℂ (S.obj p) X
  exact ((stdOrthonormalBasis ℂ (S.obj p ⟶ X)).reindex (finCongr n)).toBasis

theorem orthonormal_dual (h : S.Positive) (X : S.C) (p : ι) (j : Fin (S.mult X p)) :
    dagger (S.orthonormal h X p j) = (S.orthonormal h X p).homDual j := by
  let := S.core h X p
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := S.obj p ⟶ X)
  let : InnerProductSpace ℂ (S.obj p ⟶ X) := .ofCore _
  have n : Module.finrank ℂ (S.obj p ⟶ X) = S.mult X p := by
    simpa only [obj,classOf_repr,mult] using finrank_hom_simple_eq_simpleMultiplicities ℂ (S.obj p) X
  let B := (stdOrthonormalBasis ℂ (S.obj p ⟶ X)).reindex (finCongr n)
  rw [Module.Basis.eq_homDual_iff]
  intro i
  change B i ≫ dagger (B j) = _
  rw [← homPairing_smul_id (k := ℂ)]
  change ⟪B j,B i⟫_ℂ • 𝟙 _ = _
  rw [orthonormal_iff_ite.mp B.orthonormal]
  by_cases h : i = j
  · simp [h]
  · simp [h,Ne.symm h]

end Words
end SpectralBounds.Spectral.Triangle
