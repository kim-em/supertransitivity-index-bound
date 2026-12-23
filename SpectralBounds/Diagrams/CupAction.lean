module
public import SpectralBounds.Diagrams.CupRelations
public import TauCeti.Algebra.TemperleyLieb.Category.Presentation
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-! The Temperley–Lieb action obtained from the local relations on cups and caps. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Rotation
open CategoryTheory MonoidalCategory TauCeti TauCeti.TemperleyLieb Spectral
variable {ι : Type} (T : Triangle.Cups ι) (X : T.S.C)

abbrev E (n : ℕ) := CategoryTheory.End (FirstSplit.power T X n)

def extendEnd (n : ℕ) : E T X n →ₐ[ℂ] E T X (n+1) :=
  (tensorRight T.U).mapEndAlgHom ℂ (FirstSplit.power T X n)

theorem extend_hom (n : ℕ) (x : E T X n) :
    (extendEnd T X n x).asHom = x.asHom ▷ T.U :=
  (tensorRight T.U).mapEndAlgHom_asHom ℂ (FirstSplit.power T X n) x

theorem extend_eq (n : ℕ) (x : E T X n) :
    extendEnd T X n x = CategoryTheory.End.of (x.asHom ▷ T.U) :=
  CategoryTheory.End.ext (extend_hom T X n x)

def gen : ∀ n : ℕ, Fin n → E T X (n+1)
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.lastCases (CategoryTheory.End.of (lastPair T (FirstSplit.power T X n)))
      (fun j => extendEnd T X (n+1) (gen n j)) i

theorem gen_last (n : ℕ) : gen T X (n+1) (Fin.last n) =
    CategoryTheory.End.of (lastPair T (FirstSplit.power T X n)) := by
  rw [gen,Fin.lastCases_last]
  rfl

theorem gen_cast {n : ℕ} (i : Fin n) :
    gen T X (n+1) i.castSucc = extendEnd T X (n+1) (gen T X n i) := by
  rw [gen,Fin.lastCases_castSucc]

theorem gen_square {δ : ℂ} (loop : rightDim T.U = δ • 𝟙 _) (n : ℕ) (i : Fin n) :
    gen T X n i * gen T X n i = δ • gen T X n i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [gen_last]
      apply CategoryTheory.End.ext
      exact square_last T loop _
    · rw [gen_cast,← map_mul,ih,map_smul]

theorem gen_neighbor (n : ℕ) (i j : Fin n) (h : i.val + 1 = j.val) :
    let a := gen T X n i
    let b := gen T X n j
    a*b*a = a ∧ b*a*b = b := by
  dsimp only
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases j using Fin.lastCases with
    | last =>
      cases n with
      | zero => simp at h
      | succ n =>
        have e : i = (Fin.last n).castSucc := by ext; simp at h ⊢; omega
        erw [e,gen_cast,gen_last,gen_last,extend_eq]
        constructor
        · apply CategoryTheory.End.ext
          exact adjacent₁ T (FirstSplit.power T X n)
        · apply CategoryTheory.End.ext
          exact adjacent₂ T (FirstSplit.power T X n)
    | cast j =>
      cases i using Fin.lastCases with
      | last => simp at h; omega
      | cast i =>
        obtain ⟨h₁,h₂⟩ := ih i j h
        rw [gen_cast,gen_cast,← map_mul,← map_mul,h₁,← map_mul,← map_mul,h₂]
        exact ⟨rfl,rfl⟩

theorem gen_far (n : ℕ) (i j : Fin n) (h : i.val + 2 ≤ j.val) :
    gen T X n i * gen T X n j = gen T X n j * gen T X n i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases j using Fin.lastCases with
    | last =>
      cases n with
      | zero => simp at h
      | succ n =>
        have e : i.val < n := by simp at h; omega
        let k : Fin n := ⟨i.val,e⟩
        have eq : i = k.castSucc.castSucc := rfl
        erw [eq,gen_cast,gen_cast,gen_last,extend_eq,extend_eq]
        apply CategoryTheory.End.ext
        exact distant_last T (gen T X n k).asHom
    | cast j =>
      cases i using Fin.lastCases with
      | last => simp at h; omega
      | cast i => rw [gen_cast,gen_cast,← map_mul,← map_mul,ih i j h]

def atLevel : ∀ n, Fin (n-1) → E T X n
  | 0, i => Fin.elim0 i
  | n+1, i => gen T X n i

variable {δ : ℂ} (loop : rightDim T.U = δ • 𝟙 _)

def represent (n : ℕ) (h : rightDim T.U = δ • 𝟙 _) : TLAlg ℂ δ n →ₐ[ℂ] E T X n :=
  (TemperleyLieb.lift (atLevel T X n)
    (by
      cases n with
      | zero => intro i; exact Fin.elim0 i
      | succ n => exact gen_square T X h n)
    (by
      intro i j hij
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        rcases hij with e | e
        · exact (gen_neighbor T X n i j e).1
        · exact (gen_neighbor T X n j i e).2)
    (by
      intro i j hij
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        rcases hij with e | e
        · exact gen_far T X n i j e
        · exact (gen_far T X n j i e).symm)).comp (presentedTLEquiv ℂ δ n).symm.toAlgHom

include loop in
theorem represent_e (n : ℕ) (i : Fin (n-1)) :
    represent T X n loop (TLAlg.e ℂ δ i) = atLevel T X n i := by
  simp only [represent,AlgHom.comp_apply,AlgEquiv.toAlgHom_apply,presentedTLEquiv_symm_e,lift_e]

include loop in
theorem represent_incl (n : ℕ) (x : TLAlg ℂ δ n) :
    represent T X (n+1) loop (TLAlg.incl ℂ δ n x) =
      extendEnd T X n (represent T X n loop x) := by
  have h : ((represent T X (n+1) loop).comp (TLAlg.incl ℂ δ n)).comp (toTLAlg ℂ δ n) =
      ((extendEnd T X n).comp (represent T X n loop)).comp (toTLAlg ℂ δ n) := by
    apply TemperleyLieb.hom_ext
    intro i
    simp only [AlgHom.comp_apply,toTLAlg_e,TLAlg.incl_e,represent_e]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => exact gen_cast T X i
  obtain ⟨y,rfl⟩ := toTLAlg_surjective ℂ δ n x
  exact DFunLike.congr_fun h y

def tower (h : rightDim T.U = δ • 𝟙 _) : Action T X δ where
  act n := represent T X n h
  extend n x := by rw [represent_incl,extend_hom]
  last n := by rw [represent_e]; exact congrArg CategoryTheory.End.asHom (gen_last T X n)

end SpectralBounds.Arithmetic.Rotation
