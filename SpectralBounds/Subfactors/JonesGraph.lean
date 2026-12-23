module
public import SpectralBounds.SubfactorTheorems
public import SpectralBounds.Subfactors.SubfactorInputs

/-! Projection dimension and symmetry facts for the principal graphs of a Jones tower. -/
@[expose] public section
noncomputable section

namespace SpectralBounds

namespace Projection
variable {R : Type*} [Ring R] [StarRing R]

omit [StarRing R] in
theorem Below.trans {p q r : R} (hp : Below p q) (hq : Below q r) : Below p r := by
  constructor
  · rw [← hp.1, mul_assoc, hq.1, hp.1]
  · rw [← hp.2, ← mul_assoc, hq.2, hp.2]

theorem below_self {p : R} (hp : IsStarProjection p) : Below p p :=
  ⟨hp.isIdempotentElem.eq, hp.isIdempotentElem.eq⟩

variable [Algebra ℂ R]

/-- The image of left multiplication by a projection is its right ideal. -/
def rightIdeal (p : R) : Submodule ℂ R := LinearMap.range (LinearMap.mul ℂ R p)

omit [StarRing R] in
theorem rightIdeal_le {p q : R} (h : Below p q) : rightIdeal p ≤ rightIdeal q := by
  rintro _ ⟨x, rfl⟩
  refine ⟨p*x, ?_⟩
  change q * (p * x) = p*x
  rw [← mul_assoc,h.2]

theorem rightIdeal_lt {p q : R} (h : Below p q) (hne : p ≠ q)
    (hp : IsStarProjection p) : rightIdeal p < rightIdeal q := by
  refine lt_of_le_not_ge (rightIdeal_le h) (fun hrev => hne ?_)
  have hmem : q ∈ rightIdeal q := ⟨1, mul_one q⟩
  obtain ⟨y, hy⟩ := hrev hmem
  change p*y = q at hy
  calc p = p*q := h.1.symm
       _ = p*(p*y) := congrArg (p * ·) hy.symm
       _ = q := by rw [← mul_assoc,hp.isIdempotentElem.eq,hy]

/-- Finite dimension gives a minimal nonzero projection below any nonzero
projection, by minimizing the dimension of its right ideal. -/
theorem exists_minimal_below [FiniteDimensional ℂ R] {z : R}
    (hz : IsStarProjection z) (hne : z ≠ 0) :
    ∃ p, Minimal p ∧ Below p z := by
  classical
  let pred (n : ℕ) := ∃ p : R, IsStarProjection p ∧ p ≠ 0 ∧ Below p z ∧
    Module.finrank ℂ (rightIdeal p) = n
  have exists_rank : ∃ n, pred n :=
    ⟨_, z, hz, hne, below_self hz, rfl⟩
  obtain ⟨p,hp,hp0,hpz,hrank⟩ := Nat.find_spec exists_rank
  refine ⟨p, ⟨hp,hp0,fun q hq hq0 hqp => ?_⟩, hpz⟩
  by_contra hne'
  have lt := Submodule.finrank_lt_finrank_of_lt (rightIdeal_lt hqp hne' hq)
  have le := Nat.find_min' exists_rank ⟨q,hq,hq0,hqp.trans hpz,rfl⟩
  omega

end Projection

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace JonesTower
variable (A : JonesTower H)

def scalar (i : ℕ) : ℂ ≃ₗ[ℂ] A.R i 0 :=
  LinearEquiv.ofBijective (Algebra.linearMap ℂ (A.R i 0)) (A.scalar_bijective i)

theorem box_zero : A.box 0 = 1 := by
  change Module.finrank ℂ (A.R 0 0) = 1
  rw [← (A.scalar 0).finrank_eq, Module.finrank_self]

theorem nonempty_minimalBelow {i n : ℕ} [FiniteDimensional ℂ (A.R i n)]
    (z : A.LevelVertex i n) : Nonempty (A.MinimalBelow z.val) := by
  obtain ⟨p,hp⟩ := Projection.exists_minimal_below z.property.1.1 z.property.1.2.1
  exact ⟨⟨p,hp⟩⟩

theorem nextMultiplicity_eq_cornerRank {i n : ℕ}
    [FiniteDimensional ℂ (A.R i n)] [FiniteDimensional ℂ (A.R i (n+1))]
    (z : A.LevelVertex i n) (w : A.LevelVertex i (n+1)) :
    ∃ p : A.MinimalBelow z.val, ∃ q : A.MinimalBelow w.val,
      A.nextMultiplicity z w = Projection.cornerRank (A.includeStep i n p.val) q.val := by
  classical
  have h : Nonempty (A.MinimalBelow z.val × A.MinimalBelow w.val) :=
    nonempty_prod.mpr ⟨A.nonempty_minimalBelow z,A.nonempty_minimalBelow w⟩
  let v := Classical.choice h
  refine ⟨v.1,v.2,?_⟩
  rw [nextMultiplicity,dite_eq_left h]

theorem edges_symm (b : Bool) (x y : A.Vertex b) : A.edges b x y = A.edges b y x := by
  unfold edges
  split_ifs <;> (first | rfl | omega)

/-- The index, box dimensions, and principal graphs of the given tower. -/
def data : SubfactorData where
  index := A.index
  box := A.box
  box_zero := A.box_zero
  Vertex := A.Vertex
  root := A.root
  edges := A.edges

end JonesTower
end SpectralBounds
