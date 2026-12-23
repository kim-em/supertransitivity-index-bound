module
public import SpectralBounds.Graphs.Adjacency
public import SpectralBounds.Spectrum.RelativeWidth

/-! Spectral inclusion for any union of components of a dimension graph. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Spectral.DimensionGraph

variable {V W : Type*} {δ : ℝ} {F : DimensionGraph V δ} {G : DimensionGraph W δ}

structure Component (F : DimensionGraph V δ) (G : DimensionGraph W δ) where
  e : V ↪ W
  edges : ∀ x, Fin (F.rank x) ≃ Fin (G.rank (e x))
  dst : ∀ x i, G.target (e x) (edges x i) = e (F.target x i)

namespace Component
variable (C : Component F G)

def extend (v : Space V ℂ) : W → ℂ := Function.extend C.e v 0

theorem on_image (v : Space V ℂ) (x : V) : C.extend v (C.e x) = v x :=
  C.e.injective.extend_apply _ _ x

theorem outside (v : Space V ℂ) {z : W} (hz : z ∉ Set.range C.e) : C.extend v z = 0 :=
  Function.extend_apply' _ _ _ hz

theorem mass (v : Space V ℂ) : HasSum (fun z => ‖C.extend v z‖^2) (‖v‖^2) := by
  apply (C.e.injective.hasSum_iff (fun z hz => by rw [C.outside v hz]; simp)).mp
  simpa [Function.comp_def,on_image] using Reversal.norm_sq v

def lift (v : Space V ℂ) : Space W ℂ := ⟨C.extend v,by
  apply (memℓp_gen_iff (by simp)).mpr
  simpa using (C.mass v).summable⟩

theorem isometry (v : Space V ℂ) : ‖C.lift v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((Reversal.norm_sq (C.lift v)).unique (C.mass v))

theorem closed (J : Reversal G) {z : W} (hz : z ∉ Set.range C.e) (i : Fin (G.rank z)) :
    G.target z i ∉ Set.range C.e := by
  rintro ⟨x,hx⟩
  have h : ∃ j, G.target (C.e x) j = z := by
    rw [hx]
    have aux (p : G.Edge) : ∃ j, G.target (J.rev p).1 j = p.1 :=
      ⟨(J.rev p).2,J.tgt p⟩
    have a := aux ⟨z,i⟩
    rw [J.src] at a
    exact a
  obtain ⟨j,hj⟩ := h
  obtain ⟨k,rfl⟩ := (C.edges x).surjective j
  exact hz ⟨_,(C.dst x k).symm.trans hj⟩

theorem residual (J : Reversal G) {A : Space W ℂ →L[ℂ] Space W ℂ}
    (adj : ∀ w x, A w x = ∑ i, w (G.target x i)) {D : Space V ℂ →L[ℂ] Space V ℂ}
    (small : ∀ w x, D w x = ∑ i, w (F.target x i)) (t : ℝ) (v : Space V ℂ) :
    A (C.lift v) - t • C.lift v = C.lift (D v - t • v) := by
  apply lp.ext
  funext z
  change A (C.lift v) z - t • C.extend v z = C.extend _ z
  rw [adj]
  by_cases hz : z ∈ Set.range C.e
  · obtain ⟨x,rfl⟩ := hz
    rw [on_image,on_image,← Equiv.sum_comp (C.edges x)]
    change (∑ i, C.extend v _) - _ = D v x - t • v x
    simp only [dst,on_image,small]
  · rw [outside _ _ hz,outside _ _ hz]
    have h (i : Fin (G.rank z)) : C.lift v (G.target z i) = 0 :=
      C.outside v (C.closed J hz i)
    simp [h]

include C in
theorem spectrum_subset (J : Reversal G) {A : Space W ℂ →L[ℂ] Space W ℂ}
    (adj : ∀ w x, A w x = ∑ i, w (G.target x i)) {D : Space V ℂ →L[ℂ] Space V ℂ}
    (small : ∀ w x, D w x = ∑ i, w (F.target x i)) (hd : IsSelfAdjoint D) :
    spectrum ℝ D ⊆ spectrum ℝ A := by
  intro t ht
  rw [spectrum.mem_iff]
  rintro ⟨U,hU⟩
  obtain ⟨v,hv⟩ := approximate hd ht (show 0 < 1/(‖U.inv‖+1) by positivity)
  rw [one_div,lt_inv_mul_iff₀ (by positivity)] at hv
  have h : ‖v‖ ≤ ‖U.inv‖ * ‖D v - t • v‖ := by
    calc
      ‖v‖ = ‖(U.inv * U.val) (C.lift v)‖ := by rw [U.inv_val]; exact (C.isometry v).symm
      _ ≤ _ := by
        have hb := U.inv.le_opNorm (U.val (C.lift v))
        rw [hU,Algebra.algebraMap_eq_smul_one] at hb
        change ‖U.inv (t • C.lift v - A (C.lift v))‖ ≤ _ * ‖t • C.lift v - A (C.lift v)‖ at hb
        rw [norm_sub_rev,C.residual J adj small,C.isometry] at hb
        rw [hU,Algebra.algebraMap_eq_smul_one]
        exact hb
  linarith [norm_nonneg (D v - t • v)]

end Component
end SpectralBounds.Spectral.DimensionGraph
