module
public import SpectralBounds.Subfactors.JonesGraph
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Comparison

/-! Minimal subprojections of the same minimal central projection are
Murray–von Neumann equivalent. Their compression dimensions give the
same edge multiplicity. -/
@[expose] public section
noncomputable section

namespace SpectralBounds
namespace Projection

section Ring
variable {A : Type*} [Ring A] [Algebra ℂ A]

def sandwich (u v : A) : A →ₗ[ℂ] A :=
  ((LinearMap.mul ℂ A).flip v).comp (LinearMap.mul ℂ A u)

abbrev Corner (p q : A) := LinearMap.range (sandwich p q)

theorem left_fixed {p q : A} (hp : IsIdempotentElem p) (x : Corner p q) : p*x.val = x.val := by
  obtain ⟨y,hy⟩ := x.property
  change p*y*q = x.val at hy
  rw [← hy,← mul_assoc p (p*y),← mul_assoc p p y,hp.eq]

theorem right_fixed {p q : A} (hq : IsIdempotentElem q) (x : Corner p q) : x.val*q = x.val := by
  obtain ⟨y,hy⟩ := x.property
  change p*y*q = x.val at hy
  rw [← hy,mul_assoc (p*y),hq.eq]

theorem mem_corner_of_fixed {p q x : A} (hl : p*x = x) (hr : x*q = x) : x ∈ Corner p q := by
  refine ⟨x,?_⟩
  change p*x*q = x
  rw [hl,hr]

def sandwichCorner {p q p' q' : A} (u v : A)
    (hu : p'*u = u) (hv : v*q' = v) : Corner p q →ₗ[ℂ] Corner p' q' :=
  ((sandwich u v).comp (Corner p q).subtype).codRestrict (Corner p' q') fun x => by
    change u*x.val*v ∈ Corner p' q'
    exact mem_corner_of_fixed (by rw [← mul_assoc,← mul_assoc,hu])
      (by rw [mul_assoc,hv])

variable [StarRing A]

theorem cornerRank_eq_of_partialIsometries {p p' q q' u v : A}
    (hu : IsStarPartialIsometry u) (hv : IsStarPartialIsometry v)
    (hu₀ : star u*u = p) (hu₁ : u*star u = p') (hv₀ : star v*v = q) (hv₁ : v*star v = q') :
    cornerRank p q = cornerRank p' q' := by
  have hpu : p'*u = u := by rw [← hu₁]; exact hu.mul_star_mul_self
  have hvq : v*q = v := by rw [← hv₀,← mul_assoc]; exact hv.mul_star_mul_self
  have hul : p*star u = star u := by rw [← hu₀]; simpa only [star_star] using hu.star.mul_star_mul_self
  have hvr₀ : star v*q' = star v := by rw [← hv₁,← mul_assoc]; simpa only [star_star] using hv.star.mul_star_mul_self
  let f := sandwichCorner (p:=p) (q:=q) u (star v) hpu hvr₀
  let g := sandwichCorner (p:=p') (q:=q') (star u) v hul hvq
  let e : Corner p q ≃ₗ[ℂ] Corner p' q' :=
    LinearEquiv.ofLinearMap (re₁₂ := RingHomInvPair.ids) (re₂₁ := RingHomInvPair.ids) f g (by
    ext x
    change u*(star u*x.val*v)*star v = x.val
    calc u*(star u*x.val*v)*star v = (u*star u)*x.val*(v*star v) := by simp only [mul_assoc]
      _ = x.val := by rw [hu₁,hv₁,left_fixed (hu₁ ▸ hu.isStarProjection_mul_star_self).isIdempotentElem,
                           right_fixed (hv₁ ▸ hv.isStarProjection_mul_star_self).isIdempotentElem])
    (by
      ext x
      change star u*(u*x.val*star v)*v = x.val
      calc star u*(u*x.val*star v)*v = (star u*u)*x.val*(star v*v) := by simp only [mul_assoc]
        _ = x.val := by rw [hu₀,hv₀,left_fixed (hu₀ ▸ hu.isStarProjection_star_mul_self).isIdempotentElem,
                             right_fixed (hv₀ ▸ hv.isStarProjection_star_mul_self).isIdempotentElem])
  exact e.finrank_eq

end Ring

section VonNeumann
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H)
abbrev Op := H →L[ℂ] H
abbrev Elements := M.toStarSubalgebra

theorem ambient_projection {p : Elements M} (hp : IsStarProjection p) : IsStarProjection (p.val) :=
  ⟨congrArg Subtype.val hp.isIdempotentElem.eq, congrArg Subtype.val hp.isSelfAdjoint.star_eq⟩

theorem subtype_projection {p : Op} (hp : IsStarProjection p) (hm : p ∈ M) :
    IsStarProjection (⟨p,hm⟩ : Elements M) :=
  ⟨Subtype.ext hp.isIdempotentElem.eq, Subtype.ext hp.isSelfAdjoint.star_eq⟩

theorem ambient_central {z : Elements M} (hz : IsStarProjection z) (hc : Central z) :
    M.IsCentralProjection z.val := by
  rw [VonNeumannAlgebra.isCentralProjection_iff_forall_commute]
  exact ⟨ambient_projection M hz,z.property,fun x hx => congrArg Subtype.val (hc ⟨x,hx⟩)⟩

theorem below_of_le {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p ≤ q) (hpM : p ∈ M) (hqM : q ∈ M) : Below (⟨p,hpM⟩ : Elements M) ⟨q,hqM⟩ :=
  ⟨Subtype.ext ((hp.le_iff_mul_eq_left hq).mp h),
    Subtype.ext ((hp.le_iff_mul_eq_right hq).mp h)⟩

theorem centralSupport_eq_of_below {p z : Elements M} (hp : p ≠ 0)
    (hz : MinimalCentral z) (hpz : Below p z) : M.centralSupport p.val = z.val := by
  let w : Elements M := ⟨M.centralSupport p.val, M.centralSupport_mem _⟩
  have hw := M.isCentralProjection_centralSupport p.val
  have hz' := ambient_central M hz.1 hz.2.2.1
  have hle := (VonNeumannAlgebra.centralSupport_le_iff hz').mpr (congrArg Subtype.val hpz.2)
  have hw0 : w ≠ 0 := by
    intro h
    have e := congrArg Subtype.val h
    change M.centralSupport p.val = 0 at e
    exact hp (Subtype.ext (VonNeumannAlgebra.centralSupport_eq_zero_iff.mp e))
  have e := hz.2.2.2 w (subtype_projection M hw.isStarProjection hw.mem) hw0
    (fun x => Subtype.ext (hw.commute x.property))
    (below_of_le M hw.isStarProjection hz'.isStarProjection hle hw.mem hz'.mem)
  exact congrArg Subtype.val e

theorem equivalent_of_minimal_below {p q z : Elements M} (hp : Minimal p) (hq : Minimal q)
    (hz : MinimalCentral z) (hpz : Below p z) (hqz : Below q z) :
    M.ProjectionEquivalent p.val q.val := by
  have t (r : Elements M) (hr : Minimal r) (v : Op) (hv : IsStarProjection v) (hvM : v ∈ M)
      (hv0 : v ≠ 0) (hvr : v ≤ r.val) : v = r.val := by
    exact congrArg Subtype.val (hr.2.2 ⟨v,hvM⟩ (subtype_projection M hv hvM)
      (fun e => hv0 (congrArg Subtype.val e))
      (below_of_le M hv (ambient_projection M hr.1) hvr hvM r.property))
  obtain ⟨e,f,he,hep,hfq,hef⟩ := VonNeumannAlgebra.exists_projectionEquivalent_of_centralSupport_mul_ne_zero
    (ambient_projection M hp.1) p.property (ambient_projection M hq.1) q.property (by
      rw [centralSupport_eq_of_below M hp.2.1 hz hpz,centralSupport_eq_of_below M hq.2.1 hz hqz,
        (ambient_projection M hz.1).isIdempotentElem.eq]
      exact fun h => hz.2.1 (Subtype.ext h))
  have h₁ := t p hp e hef.isStarProjection_left hef.mem_left he hep
  have h₂ := t q hq f hef.isStarProjection_right hef.mem_right
    (fun h => he (hef.eq_zero_iff.mpr h)) hfq
  exact h₁ ▸ h₂ ▸ hef

theorem cornerRank_eq_of_equivalent {p p' q q' : Elements M}
    (hp : M.ProjectionEquivalent p.val p'.val) (hq : M.ProjectionEquivalent q.val q'.val) :
    cornerRank p q = cornerRank p' q' := by
  obtain ⟨u,hu,hu₀,hu₁⟩ := hp.exists_mem
  obtain ⟨v,hv,hv₀,hv₁⟩ := hq.exists_mem
  let U : Elements M := ⟨u,hu⟩
  let V : Elements M := ⟨v,hv⟩
  have hU : IsStarPartialIsometry U := by
    have h := isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr
      (hu₀ ▸ hp.isStarProjection_left)
    exact isStarPartialIsometry_iff.mpr (Subtype.ext h.mul_star_mul_self)
  have hV : IsStarPartialIsometry V := by
    have h := isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr
      (hv₀ ▸ hq.isStarProjection_left)
    exact isStarPartialIsometry_iff.mpr (Subtype.ext h.mul_star_mul_self)
  exact cornerRank_eq_of_partialIsometries hU hV
    (Subtype.ext hu₀) (Subtype.ext hu₁) (Subtype.ext hv₀) (Subtype.ext hv₁)

end VonNeumann
end Projection

namespace JonesTower
open Projection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (A : JonesTower H)

/-- The multiplicity is independent of the minimal projections used to
read the matrix blocks. -/
theorem nextMultiplicity_eq {i n : ℕ} (z : A.LevelVertex i n) (w : A.LevelVertex i (n+1))
    (p : A.MinimalBelow z.val) (q : A.MinimalBelow w.val) :
    A.nextMultiplicity z w = cornerRank (A.includeStep i n p.val) q.val := by
  classical
  have h : Nonempty (A.MinimalBelow z.val × A.MinimalBelow w.val) := ⟨p,q⟩
  rw [nextMultiplicity,dite_eq_left h]
  let v := Classical.choice h
  have hp := (equivalent_of_minimal_below (A.relative i n) v.1.property.1 p.property.1
    z.property.1 v.1.property.2 p.property.2).mono (A.relative_step i n)
  have hq := equivalent_of_minimal_below (A.relative i (n+1)) v.2.property.1 q.property.1
    w.property.1 v.2.property.2 q.property.2
  exact cornerRank_eq_of_equivalent (A.relative i (n+1)) hp hq

end JonesTower
end SpectralBounds
