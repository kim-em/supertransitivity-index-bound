module
public import SpectralBounds.Index.Certificates
public import SpectralBounds.Index.TableTest
public import SpectralBounds.Degree.RealDegree
public import SpectralBounds.Degree.CompactDegree
public import SpectralBounds.Degree.CompactVariance
import Mathlib.Tactic.Linarith

/-! The exceptional-conjugate argument in the compact range. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Real Finset IntermediateField Table
open scoped Classical ComplexConjugate

variable {L : Type} [Field L] [NumberField L] {N : ℕ} [NeZero N]
  [IsCyclotomicExtension {N} ℚ L] {I : ℝ} {x : L}

theorem primitive_of_dvd (L : Type) [Field L] [NumberField L]
    [IsCyclotomicExtension {N} ℚ L] {B : ℕ} (hd : B ∣ N) :
    ∃ β : L, IsPrimitiveRoot β B := by
  obtain ⟨t,ht⟩ := hd
  have hnz : t ≠ 0 := by intro h; exact NeZero.ne N (by rw [ht,h,mul_zero])
  have h := (IsCyclotomicExtension.zeta_spec N ℚ L).pow_of_dvd hnz
    (show t ∣ N by rw [ht]; exact dvd_mul_left _ _)
  rw [show N / t = B by rw [ht, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hnz)]] at h
  exact ⟨_,h⟩

variable [Algebra L ℂ]

theorem Table.Valid.degree_bound {P r b : ℕ} {t : Test} (R : Valid I P r t b)
    (hd : 2 * primorial 96 ∣ N) (hl : 21/4 ≤ I)
    (hx : IsIntegral ℤ x) (hn : ∀ z : ℤ, x ≠ z) (hI : algebraMap L ℂ x = I)
    (hv : variance x ≤ cap I)
    (others : ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x →
      ∃ y : ℝ, y ∈ Set.Icc 0 (width I) ∧ algebraMap L ℂ (τ x) = y) :
    Module.finrank ℚ ℚ⟮x⟯ ≤ b * phi P := by
  have := IsCyclotomicExtension.isGalois {N} ℚ L
  have : NeZero (primorial P) := ⟨primorial_ne_zero P⟩
  have hp := R.range.1
  have hp' : 0 < P := by omega
  have hb : primorial P ∣ 2 * primorial P := dvd_mul_left _ _
  have hd' := (Nat.mul_dvd_mul_left 2 (primorial_dvd_primorial R.range.2)).trans hd
  obtain ⟨β,hβ⟩ := primitive_of_dvd L (hb.trans hd')
  obtain ⟨γ,hγ⟩ := primitive_of_dvd L hd'
  have hcut : 4 * (variance x + 1/4) ≤ P := by linarith [R.cutoff]
  obtain ⟨s⟩ := coset_expansion P hcut (hb.trans hd') hx hn hβ
  let σ := IsScalarTower.toAlgHom ℚ L ℂ
  have hr (τ : fixingRoot β) : conj (σ (τ.val x)) = σ (τ.val x) := by
    change conj (algebraMap L ℂ (τ.val x)) = algebraMap L ℂ (τ.val x)
    by_cases ht : τ.val x = x
    · rw [ht,hI,Complex.conj_ofReal]
    obtain ⟨y,_,e⟩ := others τ.val ht
    rw [e,Complex.conj_ofReal]
  have pairs := s.inverse_mem σ (dvd_refl _) (hb.trans hd') hp' hβ hcut hr
  let q : ℂ := ↑(2/width I)
  obtain ⟨A,hA,hne,hs⟩ := s.paired_support σ hβ.pow_eq_one hγ pairs q (-1)
  have hj := R.pairs (by linarith [s.size] :
    (Fintype.card s.ι:ℝ) ≤ 2*(cap I+1/4)-1)
    ((s.variance_bound (hb.trans hd') hp' hβ).trans hv) hA
  have eq (z : L) (y : ℝ) (e : algebraMap L ℂ z = y) :
      q * σ z + -1 = ↑(2*y/width I - 1) := by
    change (↑(2/width I):ℂ) * algebraMap L ℂ z + -1 = _
    rw [e, ← Complex.ofReal_mul, div_mul_eq_mul_div, Complex.ofReal_sub,Complex.ofReal_one,
      sub_eq_add_neg]
  have hrel := R.relative hb hd' hγ hne hj (fun z => q * σ z + -1) hs (eq x I hI) (by
    intro τ ht
    obtain ⟨y,⟨hy,hy'⟩,e⟩ := others τ.val ht
    refine ⟨2*y/width I-1,?_,eq _ y e⟩
    have hw : 0 < width I := by linarith [(width_bounds hl).1]
    rw [abs_le]
    constructor
    · linarith [show 0 ≤ 2*y/width I by positivity]
    · rw [sub_le_iff_le_add, div_le_iff₀ hw]; linarith)
  have hgt : 2 < 2 * primorial P := by
    have := primorial_mono hp
    rw [primorial_two] at this
    omega
  have h := (degree_relative_real hγ hgt hI).trans (Nat.mul_le_mul_right _ hrel)
  rw [doubled_totient hp, mul_left_comm] at h
  exact Nat.le_of_mul_le_mul_left h (by decide : 0 < 2)

theorem compact_index {k : ℕ} {ι : Type*} [Fintype ι] (D : TwistData ι N k (I-1))
    (hd : 2 * primorial 96 ∣ N) (hl : 21/4 ≤ I) (hi : I ≤ 60)
    (hx : IsIntegral ℤ x) (hI : algebraMap L ℂ x = I)
    (field : ∀ i, ∃ w : L, w ∈ ℚ⟮x⟯ ∧ algebraMap L ℂ w = (D.w i : ℂ))
    (others : exp (6*I) ≤ (k:ℝ)+1 → ∀ τ : L ≃ₐ[ℚ] L, τ x ≠ x →
      ∃ y : ℝ, y ∈ Set.Icc 0 (width I) ∧ algebraMap L ℂ (τ x) = y) :
    (k:ℝ)+1 < exp (6*I) := by
  have := IsCyclotomicExtension.isGalois {N} ℚ L
  by_contra! h
  have hk : 0 < k := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_add] at h
    exact (one_lt_exp_iff.mpr (by linarith : 0 < 6*I)).not_ge h
  have he := D.degree_lower L ℚ⟮x⟯ field hl hi hk h
  have hn (z : ℤ) : x ≠ z := by
    intro ez
    have ht : fixingRoot x = ⊤ := by
      apply top_unique
      intro τ _
      change τ x = x
      rw [ez, map_intCast]
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixing_simple, ht,
      Subgroup.index_top, Nat.cast_one] at he
    nlinarith
  obtain ⟨P,r,t,b,R⟩ := cover hl hi
  obtain ⟨hw,hw'⟩ := width_bounds hl
  have hv : variance x ≤ cap I :=
    (compact_variance hx hI hw hw' hl hi he (others h)).trans (add_le_add le_rfl (min_le_right _ _))
  have hdg := R.degree_bound hd hl hx hn hI hv (others h)
  have he' : (1:ℝ) ≤ Module.finrank ℚ ℚ⟮x⟯ := by nlinarith
  exact (R.degree _ he' (by exact_mod_cast hdg)).not_ge
    (h.trans (add_le_add (D.degree L ℚ⟮x⟯ field (by linarith) hk) le_rfl))
