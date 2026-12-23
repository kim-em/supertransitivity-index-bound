module
public import SpectralBounds.Positivity.Strip
import Mathlib.Tactic.FieldSimp

/-! Convert the categorical trace to normalized coordinates on just
the simple blocks meeting the first object. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.Triangle
open Matrix Finset Real CategoryTheory MonoidalCategory TauCeti
open scoped Classical InnerProductSpace
variable {ι : Type}
  {S : Strips ι} {a b c : ι → ℕ}

abbrev part (a : ι → ℕ) (s : Finset ι) (z : ↥s) := a z

def coord (s : Finset ι) (d : ι → ℝ) (x : Mat a b) (i : UnitIndex (part a s) (part b s)) :=
  (√(d i.1) : ℂ) * x i.1 i.2.1 i.2.2

theorem cyclic (d : ι → ℝ) (hd : ∀ z, 0 < d z) (s : Finset ι)
    (cover : ∀ z ∉ s, a z = 0) {I J K : Type}
    (u : I → Mat a b) (v : J → Mat b c) (w : K → Mat c a) (i : I × J × K) :
    tr d (fun t => u i.1 t * v i.2.1 t * w i.2.2 t) =
    trace (fun z : ↥s => d z) (fun j => coord s d (u j))
      (fun j => coord s d (v j)) (fun j => coord s d (w j)) i := by
  unfold tr
  rw [tsum_eq_sum (s := s),sum_subtype s (fun z => Iff.rfl),trace,Fintype.sum_sigma]
  · refine sum_congr rfl fun z _ => ?_
    simp only [Matrix.mul_assoc,Matrix.trace]
    simp only [Fintype.sum_prod_type,Matrix.diag_apply,Matrix.mul_apply,mul_sum,coord,edges,
      Complex.ofReal_div,Complex.ofReal_pow]
    have h : (√(d z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (hd z)).ne'
    refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    field_simp
  · intro z hz
    have : IsEmpty (Fin (a z)) := by rw [cover z hz]; infer_instance
    simp [Matrix.trace]

/-- Multiplicity labels on one side of a triangle. The row is the
right bend of the coisometry, scaled by d_p^(-1/4). -/
structure Leg (S : Strips ι) (x y : ι) where
  row : ∀ p, Fin (S.mult (S.obj x ⊗ S.left y) p) → S.Row [p] x y

namespace Leg
variable {a b c x y z : ι} (L : Leg S a b) (M : Leg S x y)

abbrev pairObj (_ : Leg S a b) := S.obj a ⊗ S.left b
abbrev mult (_ : Leg S a b) := S.mult (S.obj a ⊗ S.left b)

abbrev Slot := Σ p, Fin (L.mult p)
abbrev Match := Σ p, Fin (L.mult p) × Fin (M.mult p)

def split (i : L.Match M) : L.Slot × M.Slot :=
  (⟨i.1,i.2.1⟩,⟨i.1,i.2.2⟩)

theorem injective : Function.Injective (L.split M) := by
  rintro ⟨p,i,j⟩ ⟨q,r,t⟩ h
  have e : p = q := congrArg (fun x => x.1.1) h
  subst q
  simp [split] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

instance slotFin : Fintype L.Slot := by
  let m := simpleMultiplicities L.pairObj
  let f : L.Slot → Σ p : ↥m.support, Fin (m p.val) :=
    fun i => ⟨⟨S.label i.1,Finsupp.mem_support_iff.mpr (Nat.ne_of_gt
      (lt_of_le_of_lt (Nat.zero_le _) i.2.isLt))⟩,i.2⟩
  apply Fintype.ofInjective f
  rintro ⟨p,i⟩ ⟨r,t⟩ h
  have e : S.label p = S.label r := congrArg (fun z => z.1.val) h
  obtain rfl := S.label.injective e
  simp [f] at h
  subst t
  rfl

instance matchFin : Fintype (L.Match M) := by
  let := Finite.of_injective _ (L.injective M)
  exact Fintype.ofFinite _

def matrix (i : L.Match M) :=
  S.bend (L.row i.1 i.2.1) (M.row i.1 i.2.2)

open CategoryTheory MonoidalCategory TauCeti
open scoped ComplexConjugate

def crossed (i : L.Match M) :=
  S.crossing (L.row i.1 i.2.1) (M.row i.1 i.2.2)

/-- The bent maps span their rectangular Hom space and are orthonormal
for the pivotal trace. No target matrix units are chosen. -/
structure Basis (L : Leg S a b) (M : Leg S x y) : Prop where
  span : ∀ f : S.left a ⊗ S.obj x ⟶ S.left b ⊗ S.obj y,
    ∃ c : L.Match M → ℂ, ∑ i, c i • L.crossed M i = f
  orth : ∀ i j, S.scalar (leftTrace (L.crossed M i ≫ dagger (L.crossed M j))) =
    if i = j then 1 else 0

end Leg

open CategoryTheory MonoidalCategory TauCeti
open scoped ComplexConjugate

def singleBlock (i : UnitIndex a b) : Mat a b :=
  fun z r t => if (⟨z,r,t⟩ : UnitIndex a b) = i then 1 else 0

theorem single_trace (i : UnitIndex a b) (d : ι → ℝ) (m : Mat a b) :
    tr d (fun t => singleBlock i t * (m t)ᴴ) =
      (d i.1 : ℂ) * conj (m i.1 i.2.1 i.2.2) := by
  obtain ⟨z,r,t⟩ := i
  rw [tr,tsum_eq_single z]
  · simp [Matrix.trace,Matrix.mul_apply,singleBlock,ite_and]
  · intro u hu
    have h (v : Fin (a u)) (w : Fin (b u)) :
        (⟨u,v,w⟩ : UnitIndex a b) ≠ ⟨z,r,t⟩ := fun e => hu (congrArg Sigma.fst e)
    simp [Matrix.trace,Matrix.mul_apply,singleBlock,h]

namespace Leg
variable {a b x y : ι} {L : Leg S a b} {M : Leg S x y}

/-- Rotate a rectangular morphism, preserving its pivotal pairing.
The two rows each contain a fourth-root normalization. -/
structure Rotation (L : Leg S a b) (M : Leg S x y) where
  bend : (M.pairObj ⟶ L.pairObj) ≃ₗ[ℂ] (S.left a ⊗ S.obj x ⟶ S.left b ⊗ S.obj y)
  isometry : ∀ f g, S.scalar (leftTrace (bend f ≫ dagger (bend g))) =
    S.scalar (leftTrace (f ≫ dagger g))
  glue : ∀ i : L.Match M, bend ((√(S.d i.1) : ℂ)⁻¹ •
    (S.mat (X := M.pairObj) (Y := L.pairObj)).symm
      (singleBlock ⟨i.1,i.2.2,i.2.1⟩)) = L.crossed M i

def flip (i : L.Match M) : M.Match L := ⟨i.1,i.2.2,i.2.1⟩

theorem flip_injective : Function.Injective (flip (L := L) (M := M)) :=
  Function.LeftInverse.injective (g := flip) (fun _ => rfl)

theorem Rotation.basis (R : L.Rotation M) : L.Basis M where
  span f := by
    let m := S.mat (R.bend.symm f)
    refine ⟨fun i => (√(S.d i.1) : ℂ) * m i.1 i.2.2 i.2.1,?_⟩
    simp_rw [← R.glue,← map_smul,← map_sum]
    rw [← R.bend.apply_symm_apply f]
    apply congrArg R.bend
    rw [LinearEquiv.symm_apply_eq]
    ext z r t
    simp only [Finset.sum_apply,Matrix.sum_apply,
      Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
    rw [sum_eq_single (⟨z,t,r⟩ : L.Match M)]
    · have hp := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (S.pos z)).ne'
      simp only [singleBlock,↓reduceIte,mul_one]
      change (√(S.d z) : ℂ) * m z r t * (√(S.d z) : ℂ)⁻¹ = m z r t
      field_simp
    · intro i _ hi
      have ne : (⟨z,r,t⟩ : M.Match L) ≠ flip i := fun e =>
        hi (flip_injective (show flip i = flip (⟨z,t,r⟩ : L.Match M) from e.symm))
      unfold flip at ne
      rw [singleBlock,ite_eq_right ne,mul_zero,mul_zero]
    · simp
  orth i j := by
    rw [← R.glue,← R.glue,R.isometry,← S.trace]
    simp only [show ∀ (f g : M.pairObj ⟶ L.pairObj), S.mat (f ≫ dagger g) =
        fun z => S.mat f z * (S.mat g z)ᴴ by
      intro f g; funext z; rw [S.comp,S.adjoint],
      map_smul,LinearEquiv.apply_symm_apply,Pi.smul_apply,Matrix.smul_mul,
      Matrix.conjTranspose_smul,Matrix.mul_smul]
    simp only [tr,Matrix.trace_smul,smul_eq_mul]
    have h := single_trace (flip i) S.d (singleBlock (flip j))
    unfold tr at h
    simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal]
    refine Eq.trans (b := (√(S.d i.1) : ℂ)⁻¹ * ((√(S.d j.1) : ℂ)⁻¹ *
      (∑' z, (S.d z : ℂ) * (singleBlock (flip i) z * (singleBlock (flip j) z)ᴴ).trace))) ?_ ?_
    · rw [← tsum_mul_left,← tsum_mul_left]
      apply tsum_congr
      intro z
      unfold flip
      ring
    rw [h]
    change _ * (_ * ((S.d i.1 : ℂ) * conj (if flip i = flip j then 1 else 0))) = _
    simp only [flip_injective.eq_iff]
    split
    · subst j
      have hsq : (√(S.d i.1) : ℂ)^2 = (S.d i.1 : ℂ) := by
        rw [← Complex.ofReal_pow,sq_sqrt (S.pos _).le]
      rw [map_one,mul_one,← mul_assoc,← sq,inv_pow,hsq,inv_mul_cancel₀
        (Complex.ofReal_ne_zero.mpr (S.pos _).ne')]
    · simp

theorem Basis.expand (B : L.Basis M) (i : UnitIndex (S.N a x) (S.N b y)) :
    ∑ k, ((S.d i.1 : ℂ) * conj (L.matrix M k i.1 i.2.1 i.2.2)) • L.matrix M k =
      singleBlock i := by
  let f := (S.mat (X := S.left a ⊗ S.obj x) (Y := S.left b ⊗ S.obj y)).symm (singleBlock i)
  have hf : S.mat f = singleBlock i := LinearEquiv.apply_symm_apply _ _
  obtain ⟨c,hc⟩ := B.span f
  have coeff (k : L.Match M) :
      (S.d i.1 : ℂ) * conj (L.matrix M k i.1 i.2.1 i.2.2) = c k := by
    rw [← single_trace]
    have t := S.trace (f ≫ dagger (L.crossed M k))
    simp only [show S.mat (f ≫ dagger (L.crossed M k)) =
        fun z => singleBlock i z * (L.matrix M k z)ᴴ by
      ext z r s
      rw [S.comp,S.adjoint,hf]
      rfl] at t
    rw [t,← hc,Preadditive.sum_comp,leftTrace_sum,map_sum]
    simp only [Linear.smul_comp,leftTrace_smul,map_smul,B.orth,smul_eq_mul]
    simp
  simp_rw [coeff]
  have t := congrArg S.mat hc
  rw [map_sum,hf] at t
  simp only [map_smul] at t
  exact t

end Leg
end SpectralBounds.Spectral.Triangle
