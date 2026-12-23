module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
public import TauCeti.Analysis.VonNeumannAlgebra.Factor
public import TauCeti.Analysis.VonNeumannAlgebra.Finite
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional
public import TauCeti.CategoryTheory.Dagger.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Semisimple.Multiplicity

/-! A highly supertransitive subfactor has large index.

This standalone comparator challenge imports only Mathlib and Tau Ceti.
The last two declarations are the theorems submitted for comparison.
The external hypotheses are stated immediately above them. -/
@[expose] public section
noncomputable section

/-! ## JonesTower -/
namespace SpectralBounds

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An infinite-dimensional factor with a faithful normal tracial state. -/
structure II₁Factor (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  alg : VonNeumannAlgebra H
  factor : alg.IsFactor
  infinite : ¬ FiniteDimensional ℂ alg.toStarSubalgebra
  trace : alg.toStarSubalgebra →ₗ[ℂ] ℂ
  state : alg.IsTracialState trace
  normal : alg.IsNormalFunctional trace
  faithful : ∀ x, trace (star x * x) = 0 → x = 0

/-- Compression by e lands in N e. The Markov identity determines the expectation. -/
structure BasicConstruction (N M P : II₁Factor H) (e : H →L[ℂ] H) : Prop where
  lower : N.alg ≤ M.alg
  upper : M.alg ≤ P.alg
  mem : e ∈ P.alg
  nonzero : e ≠ 0
  projection : IsStarProjection e
  commutes : e ∈ N.alg.commutant
  compression : ∀ x ∈ M.alg, ∃ y ∈ N.alg, e * x * e = y * e
  markov : ∀ x : M.alg.toStarSubalgebra,
    P.trace (⟨x.val, upper x.property⟩ * ⟨e,mem⟩) =
      M.trace x * P.trace ⟨e,mem⟩
  generated : P.alg = VonNeumannAlgebra.adjoin (insert e (M.alg : Set (H →L[ℂ] H)))

/-- The sequence of factors and Jones projections obtained by successive basic constructions. -/
structure JonesTower (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  level : ℕ → II₁Factor H
  e : ℕ → H →L[ℂ] H
  basic : ∀ i, BasicConstruction (level i) (level (i+1)) (level (i+2)) (e i)

namespace JonesTower
variable (A : JonesTower H)

/-- The reciprocal of the real part of the trace of the first Jones projection. -/
def index : ℝ := ((A.level 2).trace ⟨A.e 0,(A.basic 0).mem⟩).re⁻¹

/-- The relative commutant of level `i` inside level `i+n`. -/
def relative (i n : ℕ) : VonNeumannAlgebra H :=
  (A.level i).alg.commutant ⊓ (A.level (i+n)).alg

/-- The complex dimension of the positive box space at depth `n`. -/
def box (n : ℕ) : ℕ := Module.finrank ℂ (A.relative 0 n).toStarSubalgebra

end JonesTower
end SpectralBounds

/-! ## Inclusion -/
namespace SpectralBounds

open TauCeti Finset
open scoped ComplexOrder

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A concrete inclusion with a trace-preserving conditional expectation
and a finite Pimsner–Popa frame. -/
structure FiniteIndexSubfactor (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  N : II₁Factor H
  M : II₁Factor H
  le : N.alg ≤ M.alg
  E : CStarConditionalExpectation
    (StarSubalgebra.inclusion (show N.alg.toStarSubalgebra ≤ M.alg.toStarSubalgebra from le))
  preserve : ∀ x, N.trace (E x) = M.trace x
  rank : ℕ
  frame : Fin rank → M.alg.toStarSubalgebra
  reconstruct : ∀ x, (∑ i, frame i * StarSubalgebra.inclusion le (E (star (frame i) * x))) = x

namespace FiniteIndexSubfactor
variable (S : FiniteIndexSubfactor H)

/-- Jones index read from the trace of the Pimsner–Popa frame. -/
def index : ℝ := (∑ i, S.M.trace (star (S.frame i) * S.frame i)).re

end FiniteIndexSubfactor

namespace JonesTower
variable (A : JonesTower K) (S : FiniteIndexSubfactor H)

/-- Identify the given inclusion with the first two levels by a
trace-preserving star algebra equivalence. -/
def IsTowerOf : Prop :=
  ∃ f : S.M.alg.toStarSubalgebra ≃⋆ₐ[ℂ] (A.level 1).alg.toStarSubalgebra,
    (∀ x, (A.level 1).trace (f x) = S.M.trace x) ∧
    ∀ x, x.val ∈ S.N.alg ↔ (f x).val ∈ (A.level 0).alg

end JonesTower
end SpectralBounds

/-! ## JonesGraph -/
namespace SpectralBounds

namespace Projection
variable {R : Type*} [Ring R] [StarRing R]

/-- The algebraic order on two projections. -/
def Below (p q : R) : Prop := p * q = p ∧ q * p = p

/-- The element commutes with every element of the ring. -/
def Central (p : R) : Prop := ∀ x : R, p * x = x * p

/-- A nonzero projection with no proper nonzero subprojection. -/
def Minimal (p : R) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q, IsStarProjection q → q ≠ 0 → Below q p → q = p

/-- A nonzero central projection minimal among nonzero central projections. -/
def MinimalCentral (p : R) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧ Central p ∧
    ∀ q, IsStarProjection q → q ≠ 0 → Central q → Below q p → q = p

variable [Algebra ℂ R]

/-- The complex dimension of the compression (p R q). -/
def cornerRank (p q : R) : ℕ :=
  Module.finrank ℂ (LinearMap.range
    (((LinearMap.mul ℂ R).flip q).comp (LinearMap.mul ℂ R p)))

end Projection

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace JonesTower
variable (A : JonesTower H)

/-- The relative commutant viewed as a complex star subalgebra. -/
abbrev R (i n : ℕ) := (A.relative i n).toStarSubalgebra

/-- The relative commutants for a fixed starting level form an increasing sequence. -/
theorem relative_step (i n : ℕ) : A.relative i n ≤ A.relative i (n+1) :=
  inf_le_inf_left _ (A.basic (i+n)).lower

/-- The inclusion of consecutive relative commutants as complex star algebras. -/
def includeStep (i n : ℕ) : A.R i n →⋆ₐ[ℂ] A.R i (n+1) :=
  StarSubalgebra.inclusion (A.relative_step i n)

/-- At depth zero the relative commutant consists precisely of the scalars. -/
theorem scalar_bijective (i : ℕ) : Function.Bijective (algebraMap ℂ (A.R i 0)) := by
  constructor
  · intro c d h
    have e := congrArg Subtype.val h
    change c • (1 : H →L[ℂ] H) = d • 1 at e
    exact smul_left_injective ℂ (A.level i).factor.one_ne_zero e
  · intro x
    have hx := x.property
    change x.val ∈ A.relative i 0 at hx
    obtain ⟨hc,hm⟩ := VonNeumannAlgebra.mem_inf.mp hx
    obtain ⟨c,hc⟩ := (A.level i).factor.exists_eq_smul_one hm hc
    exact ⟨c,Subtype.ext hc.symm⟩

open Projection in
/-- The depth-zero relative commutant has one minimal central projection. -/
theorem minimalCentral_one (i : ℕ) : MinimalCentral (1 : A.R i 0) := by
  refine ⟨IsStarProjection.one _, ?_, fun x => by simp, ?_⟩
  · intro h
    exact (A.level i).factor.one_ne_zero (congrArg Subtype.val h)
  · intro q hq hq0 _ _
    obtain ⟨c,rfl⟩ := (A.scalar_bijective i).2 q
    have hc : c ≠ 0 := fun h => hq0 (by rw [h,map_zero])
    have hid : c*c = c := (A.scalar_bijective i).1
      ((map_mul (algebraMap ℂ (A.R i 0)) c c).trans hq.isIdempotentElem.eq)
    have h1 : c = 1 := mul_left_cancel₀ hc (hid.trans (mul_one c).symm)
    rw [h1,map_one]

/-- The root and the vertices at depth one are fresh. At later levels
a new summand is one on which the Jones projection vanishes. -/
def Fresh (i : ℕ) : (n : ℕ) → A.R i n → Prop
  | 0, _ => True
  | 1, _ => True
  | n+2, z => z.val * A.e (i+n) = 0

/-- A minimal central projection marking a new block at depth `n`. -/
def LevelVertex (i n : ℕ) := {z : A.R i n // Projection.MinimalCentral z ∧ A.Fresh i n z}

/-- The starting level for each graph, zero for the principal graph and one for the dual. -/
def shading : Bool → ℕ
  | true => 0
  | false => 1

/-- The vertices of a shaded principal graph, indexed by their depth. -/
def Vertex (b : Bool) := Σ n : ℕ, A.LevelVertex (shading b) n

/-- The vertex given by the unique block at depth zero. -/
def root (b : Bool) : A.Vertex b :=
  ⟨0, ⟨1,A.minimalCentral_one (shading b),trivial⟩⟩

/-- The minimal projections contained in the block cut out by `z`. -/
def MinimalBelow {i n : ℕ} (z : A.R i n) :=
  {p : A.R i n // Projection.Minimal p ∧ Projection.Below p z}

/-- Multiplicity between consecutive levels, computed by compressing the
larger algebra by one minimal projection in each central block. -/
def nextMultiplicity {i n : ℕ} (z : A.LevelVertex i n) (w : A.LevelVertex i (n+1)) : ℕ := by
  classical
  exact if h : Nonempty (A.MinimalBelow z.val × A.MinimalBelow w.val) then
    let p := Classical.choice h
    Projection.cornerRank (A.includeStep i n p.1.val) p.2.val
  else 0

/-- The undirected rooted multigraph obtained from the fresh blocks. -/
def edges (b : Bool) (x y : A.Vertex b) : ℕ :=
  if h : x.1+1 = y.1 then A.nextMultiplicity x.2 (h.symm ▸ y.2)
  else if h : y.1+1 = x.1 then A.nextMultiplicity y.2 (h.symm ▸ x.2)
  else 0

end JonesTower
end SpectralBounds

/-! ## ShadedCategory -/
namespace SpectralBounds.Spectral
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti Real

namespace Triangle
variable {ι : Type}

/-- A complex linear pivotal category with simple-class labels, positive
dimensions, and a scalar functional on endomorphisms of the unit. -/
structure Words (ι : Type) where
  C : Type
  [cat : SmallCategory C]
  [ab : Abelian C]
  [ss : IsFiniteSemisimpleCategory C]
  [lin : Linear ℂ C]
  [mon : MonoidalCategory C]
  [add : MonoidalPreadditive C]
  [ml : MonoidalLinear ℂ C]
  [rig : RigidCategory C]
  [piv : PivotalCategory C]
  [fd : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  label : ι ≃ SimpleClasses C
  d : ι → ℝ
  pos : ∀ z, 0 < d z
  scalar : (𝟙_ C ⟶ 𝟙_ C) →ₗ[ℂ] ℂ

namespace Words
attribute [instance] cat ab ss lin mon add ml rig piv fd
variable (S : Words ι)

/-- The chosen simple object representing a label. -/
abbrev obj (a : ι) := (S.label a).repr

/-- The multiplicity of the given simple label in an object. -/
abbrev mult (X : S.C) (z : ι) := simpleMultiplicities X (S.label z)

variable [DaggerCategory S.C] [DaggerPreadditive S.C] [DaggerLinear ℂ S.C]

/-- The dagger pairing of a nonzero map out of a simple object has positive real part. -/
def Positive : Prop := ∀ X p (f : S.obj p ⟶ X), f ≠ 0 →
    0 < (homPairing ℂ (S.obj p) X f (dagger f)).re

end Words

/-- The dagger and trace conditions on the pivotal category. -/
structure Strips (ι : Type)
    extends Words ι where
  [dag : DaggerCategory C]
  [dagMon : DaggerMonoidalCategory C]
  [dagLin : DaggerLinear ℂ C]
  balance : ∀ {Z : C} (u : Z ⟶ Z), scalar (leftTrace u) = scalar (rightTrace u)
  cap : ∀ A : C, dagger (ε_ A Aᘁ) = @ExactPairing.coevaluation C _ _ Aᘁ A (pivotalExactPairing A)
  [dagAdd : DaggerPreadditive C]
  positive : toWords.Positive
  size : ∀ p, scalar (leftTrace (𝟙 (toWords.obj p))) = (d p : ℂ)

attribute [instance] Strips.dag Strips.dagMon Strips.dagLin Strips.dagAdd

/-- A designated self-dual strand in the dagger pivotal category. -/
structure Cups (ι : Type) where
  S : Strips ι
  U : S.C
  selfDual : Uᘁ ≅ U

/-- Every simple occurs in a power of the generating strand. -/
def Cups.Generated {J : Type} (T : Triangle.Cups J) : Prop :=
  ∀ y : SimpleClasses T.S.C, ∃ n, simpleMultiplicities (tensorPow T.U n) y ≠ 0

end Triangle

variable {ι : Type}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A two-shading of the tensor unit, before forming any graph. -/
structure RootPair (T : Triangle.Cups ι) where
  seed : Bool → T.S.C
  root : ∀ b, T.S.scalar (leftTrace (𝟙 (seed b))) = 1
  roots : 𝟙_ T.S.C ≅ seed true ⊞ seed false

/-- A pair of simple roots and a shade-switching strand of prescribed dimension. -/
structure ShadedTower (T : Triangle.Cups ι) (u : ℝ) extends RootPair T where
  simpleSeed : ∀ b, Simple (seed b)
  strand_dim : T.S.scalar (leftTrace (𝟙 (seed true ⊗ T.U))) = (↑(2*cosh u : ℝ) : ℂ)
  odd : ∀ b, IsZero ((seed b ⊗ T.U) ⊗ seed b)

namespace FirstSplit
variable (T : Triangle.Cups ι)

/-- The complex dimension of the morphism space from `X` to `Y`. -/
def rank (X Y : T.S.C) := Module.finrank ℂ (X ⟶ Y)

/-- The word formed by successively tensoring `X` on the right with the strand. -/
def power (X : T.S.C) : ℕ → T.S.C
  | 0 => X
  | n+1 => power X n ⊗ T.U

end FirstSplit

namespace ShadedTower
variable {T : Triangle.Cups ι} {u : ℝ} (W : ShadedTower T u)

/-- The endomorphism dimension of the word of length `j` from the positive root. -/
def box (j : ℕ) := FirstSplit.rank T (FirstSplit.power T (W.seed true) j)
  (FirstSplit.power T (W.seed true) j)

end ShadedTower

end SpectralBounds.Spectral

/-! ## SubfactorTheorems -/
namespace SpectralBounds
open Spectral Real CategoryTheory MonoidalCategory

/- The underlying definitions are in the following files.
* JonesTower.lean defines II₁ factors and each basic construction.
* Definitions/Inclusion.lean defines N ≤ M, a finite right frame for the
  trace-preserving expectation, the frame index and IsTowerOf.
* JonesGraph.lean reads both rooted multigraphs from relative commutants.

The first two tower levels are N and M up to a trace-preserving star
algebra isomorphism of inclusions. The j-box dimension is the dimension
of the commutant of level 0 inside level j. -/

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- An actual Jones tower for the given inclusion, on any small Hilbert space. -/
structure TowerOf (S : FiniteIndexSubfactor H) where
  space : Type
  [norm : NormedAddCommGroup space]
  [inner : InnerProductSpace ℂ space]
  [complete : CompleteSpace space]
  tower : JonesTower space
  realizes : tower.IsTowerOf S

attribute [instance] TowerOf.norm TowerOf.inner TowerOf.complete

/-- Both rooted principal graphs have finitely many vertices. -/
def TowerOf.FiniteDepth {S : FiniteIndexSubfactor H} (P : TowerOf S) : Prop :=
  ∀ b, Finite (P.tower.Vertex b)

/-- The box dimensions agree with the Catalan numbers through `s` and differ at `s+1`. -/
def JonesTower.First (A : JonesTower K) (s : ℕ) : Prop :=
  (∀ j ≤ s, A.box j = catalan j) ∧ A.box (s+1) ≠ catalan (s+1)

/-- The classification through index 21/4, restricted to the assertion used here. -/
def SmallIndexClassification : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : FiniteIndexSubfactor H) (P : TowerOf S),
    4 < S.index → S.index ≤ 21/4 → ∀ s : ℕ, P.tower.First s → s ≤ 7

/-- Existence of the tower and identification of the standard invariant.
The identification applies to every Jones tower of the given inclusion. -/
structure StandardInvariantConstruction : Prop where
  exists_tower : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : FiniteIndexSubfactor H), Nonempty (TowerOf S)
  identify : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : FiniteIndexSubfactor H) (P : TowerOf S),
    P.tower.index = S.index ∧
    (∀ i n : ℕ, FiniteDimensional ℂ (P.tower.relative i n).toStarSubalgebra) ∧
    (∀ b, P.tower.box 1 = ∑ᶠ y, (P.tower.edges b (P.tower.root b) y)^2) ∧
    (4 < S.index → P.tower.box 1 = 1 →
      ∃ (u : ℝ) (J : Type) (T : Triangle.Cups J) (W : ShadedTower T u),
        0 ≤ u ∧ 2*cosh u = √S.index ∧ T.Generated ∧ P.tower.box = W.box ∧
        ∀ b, ∃ e : P.tower.Vertex b ≃
            {x : J // ∃ n, T.S.mult (FirstSplit.power T (W.seed b) n) x ≠ 0},
          T.S.mult (W.seed b) (e (P.tower.root b)).val ≠ 0 ∧
          ∀ x y, P.tower.edges b x y = T.S.mult (T.S.obj (e x).val ⊗ T.U) (e y).val)

end SpectralBounds

namespace SpectralBounds.Palomar

/-- A finite-depth subfactor of index I > 4 with first discrepancy at
level s+1 satisfies s+1 < exp(6I). -/
theorem index_bound
    (construction : StandardInvariantConstruction)
    (classification : SmallIndexClassification)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : FiniteIndexSubfactor H) (hi : 4 < S.index)
    (P : TowerOf S) (fin : P.FiniteDepth)
    (s : ℕ) (first : P.tower.First s) :
    (s : ℝ) + 1 < Real.exp (6 * S.index) := by
  sorry

/-- Above one index threshold depending on ε, every finite-depth inclusion
satisfies log(s+1) ≤ (1+ε)I at its first discrepancy. -/
theorem asymptotic_index_bound
    (construction : StandardInvariantConstruction) (ε : ℝ) (hε : 0 < ε) :
    ∃ I₀ : ℝ, 4 < I₀ ∧
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (S : FiniteIndexSubfactor H), I₀ ≤ S.index →
        ∀ (P : TowerOf S), P.FiniteDepth →
          ∀ s : ℕ, P.tower.First s → Real.log ((s : ℝ) + 1) ≤ (1 + ε) * S.index := by
  sorry

end SpectralBounds.Palomar
