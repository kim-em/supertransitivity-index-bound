module
public import SpectralBounds.Fourier.Expansion
public import SpectralBounds.Fourier.Signed

@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic
open Finset ZMod
open scoped Classical

variable {m a : ℕ} [NeZero m] [NeZero a]
variable (H : Subgroup (ZMod m)ˣ)

theorem unit_fiber (ha : a ∣ m) (y : (ZMod a)ˣ) :
    (univ.filter (fun x : (ZMod m)ˣ => unitsMap ha x = y)).card * a.totient = m.totient := by
  have h := push_sum (unitsMap ha) (unitsMap_surjective ha)
    (fun t => if t = y then (1 : ℂ) else 0)
  rw [show (∑ t : (ZMod a)ˣ, if t = y then (1 : ℂ) else 0) = 1 by simp] at h
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_units_eq_totient] at h
  rw [mul_comm]
  exact_mod_cast h

theorem signed_fiber (ha : a ∣ m) (u : (ZMod a)ˣ) (b : Bool × ℕ) :
    (univ.filter (fun x : H => signed (unitsMap ha x.val * u) = b)).card * a.totient ≤
      Fintype.card H * H.index := by
  have hi : Fintype.card H * H.index = m.totient := by
    rw [mul_comm]
    simpa [Nat.card_eq_fintype_card, card_units_eq_totient] using H.index_mul_card
  rw [hi]
  by_cases hb : ∃ y : (ZMod a)ˣ, signed (y*u) = b
  · obtain ⟨y, rfl⟩ := hb
    rw [← unit_fiber ha y]
    apply Nat.mul_le_mul_right
    refine card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, mul_right_cancel (signed_inj (mem_filter.mp hx).2)⟩
  · have he (x : H) : signed (unitsMap ha x.val * u) ≠ b :=
      fun e => hb ⟨_,e⟩
    simp [he]

theorem orbit_residues (ha : a ∣ m) (ha' : 1 < a) {z : ℂ} (hz : orderOf z = a) :
    Nonempty (Residues (fun x : H => z ^ (x.val : ZMod m).val) a H.index) := by
  have h : z ∈ primitiveRoots a ℂ :=
    (mem_primitiveRoots (NeZero.pos _)).mpr (IsPrimitiveRoot.iff_orderOf.mpr hz)
  rw [← units_image] at h
  obtain ⟨u, _, rfl⟩ := mem_image.mp h
  refine ⟨⟨NeZero.pos a, fun x => signed (unitsMap ha x.val * u),
    fun _ => signed_pos ha' _, fun _ => signed_prime _, ?_, ?_⟩⟩
  · intro x
    rw [← signed_dist, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Units.val_mul,
      unitsMap_val, natCast_val]
  · intro b
    exact_mod_cast signed_fiber H ha u b

variable {k : ℕ} {d : ℝ} {μ : Indicator k d}

theorem subgroup_degree (P : Permutations μ H) (hd : 3 ≤ d) (hk : 0 < k)
    (sub : μ.off ⊆ rootsAt m)
    (act : ∀ x : H, ∀ z ∈ rootsAt m, P.σ x z = z ^ (x.val : ZMod m).val) :
    (k:ℝ) ≤ 576*H.index*d^2*Real.log (32*H.index*d)^2 := by
  have hexp (z : ℂ) (hz : z ∈ rootsAt m) : P.A z = orbitMean H z := by
    unfold Permutations.A orbitMean
    simp_rw [fun x => act x z hz]
  let T : Columns P.A ↥(fixedChars H) :=
    characterTable P.A (fixedEmbedding H) (by
      intro z hz
      rw [hexp z hz]
      exact (orbitTable H).expansion z hz)
  have he : (1 : ℝ) ≤ H.index := by exact_mod_cast H.index_pos
  apply from_characters P hd he hk T _ sub
  · intro z hz
    have ha := mem_rootsAt.mp (sub hz)
    have : NeZero (orderOf z) := ⟨(Nat.pos_of_dvd_of_pos ha (NeZero.pos m)).ne'⟩
    have gt : 1 < orderOf z := by
      have hn : z ≠ 1 := (mem_filter.mp hz).2
      exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (orderOf z))) (Ne.symm (mt orderOf_eq_one_iff.mp hn))
    change Nonempty (Residues _ (orderOf z) _)
    simp_rw [fun x => act x z (sub hz)]
    exact orbit_residues H ha gt rfl
  · simp [Fintype.card_coe, fixed_card]

end SpectralBounds.Arithmetic
