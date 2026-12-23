module
public import SpectralBounds.Fourier.Average
public import SpectralBounds.Fourier.Extend
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open IsCyclotomicExtension Polynomial
open scoped Classical

variable {m k : ℕ} [NeZero m] {d : ℝ}

/-- The degree estimate for a twist measure whose masses belong to a
subfield of a cyclotomic field containing the support. -/
theorem cyclotomic_degree (μ : Indicator k d) (L : Type) [Field L] [CharZero L] [Algebra L ℂ]
    [IsCyclotomicExtension {m} ℚ L] (K : IntermediateField ℚ L)
    (sub : μ.S ⊆ rootsAt m)
    (mass : ∀ z ∈ μ.S, ∃ w : L, w ∈ K ∧ algebraMap L ℂ w = (μ.w z : ℂ))
    (hd : 3 ≤ d) (hk : 0 < k) :
    (k:ℝ) ≤ 576 * Module.finrank ℚ K * d^2 * Real.log (32 * Module.finrank ℚ K * d)^2 := by
  have := IsCyclotomicExtension.isGalois {m} ℚ L
  have hi := cyclotomic.irreducible_rat (NeZero.pos m)
  let e := (autEquivPow L hi).symm
  let H := K.fixingSubgroup.comap e.toMonoidHom
  have hE : Module.finrank ℚ K = H.index := by
    rw [K.finrank_eq_fixingSubgroup_index]
    exact (K.fixingSubgroup.index_comap_of_surjective e.surjective).symm
  choose σ hs using fun g : H => extend_complex L (e g.val).toRingEquiv
  have act (g : H) (z : ℂ) (hz : z ∈ rootsAt m) : σ g z = z ^ (g.val : ZMod m).val := by
    have hp := (mem_nthRootsFinset (NeZero.pos m) 1).mp hz
    have hζ := (zeta_spec m ℚ L).map_of_injective (algebraMap L ℂ).injective
    obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hp
    rw [map_pow, hs]
    change (algebraMap L ℂ (e g.val (zeta m ℚ L))) ^ i = _
    rw [autEquivPow_symm_apply_zeta, map_pow, pow_right_comm]
  have fix (g : H) (z : ℂ) (hz : z ∈ μ.S) : σ g (μ.w z : ℂ) = (μ.w z : ℂ) := by
    obtain ⟨w,hw,he⟩ := mass z hz
    have hg : e g.val ∈ K.fixingSubgroup := g.property
    rw [← he, hs]
    exact congrArg (algebraMap L ℂ) ((K.mem_fixingSubgroup_iff _).mp hg w hw)
  rw [hE]
  exact TwistAction.degree (μ := μ) (H := H) ⟨sub,σ,act,fix⟩ hd hk

end SpectralBounds.Arithmetic
