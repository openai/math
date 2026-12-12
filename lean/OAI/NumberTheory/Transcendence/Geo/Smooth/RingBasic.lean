module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingDefs
public import Mathlib.RingTheory.RingHom.Unramified

/-! # Smooth coordinates, formal algebra

Using infinitesimal lifting to reason about relative coordinate systems
at the level of rings. We also use `UnramCoord` for the uniqueness property.
A `FormalChart` asserts both `FormalCoord` and `UnramCoord`.

`FormalCoord.lift` works for any nilpotent thickening; `UnramCoord.ext`
gives uniqueness. Conversely `FormalCoord.of_lift`, `UnramCoord.of_ext`
require only square-zero extensions of the given ring itself.

`FormalCoord.comp` etc.: argument order follows `FormallySmooth.comp`
(first hypothesis for the first hom, then the second). Also
`FormalCoord.postcomp` (second factor just formally smooth),
`FormalCoord.precomp` (first factor just formally smooth),
`FormalCoord.of_comp` (first factor has uniqueness for some coordinates).
-/

@[expose] public section
noncomputable section

namespace RingHom

universe u v w

open Function

variable {R : Type u} {A : Type v} {B C : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {g : A →+* B}

lemma formallyEtale_iff :
    f.FormallyEtale ↔ f.FormallySmooth ∧ f.FormallyUnramified := by
  let := f.toAlgebra
  exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.trans and_comm

lemma FormallyEtale.formallySmooth (hf : f.FormallyEtale) : f.FormallySmooth :=
  (formallyEtale_iff.mp hf).1

lemma FormallyEtale.formallyUnramified (hf : f.FormallyEtale) : f.FormallyUnramified :=
  (formallyEtale_iff.mp hf).2

lemma FormallyEtale.of_bijective (hf : Bijective f) : f.FormallyEtale :=
  formallyEtale_iff.mpr ⟨.of_bijective hf, .of_surjective hf.2⟩

lemma FormallyEtale.id (R : Type*) [CommRing R] : (RingHom.id R).FormallyEtale :=
  .of_bijective bijective_id

lemma FormallyEtale.localization [Algebra R A] (M : Submonoid R) [IsLocalization M A] :
    (algebraMap R A).FormallyEtale :=
  formallyEtale_algebraMap.mpr (.of_isLocalization M)

lemma FormallySmooth.of_comp (hf : f.FormallyUnramified)
    (h : (g.comp f).FormallySmooth) : g.FormallySmooth := by
  algebraize [f, g, g.comp f]
  exact Algebra.FormallySmooth.of_restrictScalars R A B

lemma FormallySmooth.lift (hf : f.FormallySmooth)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r := by
  algebraize [f, r, p.comp r]
  let q : B →ₐ[R] C := ⟨p, fun _ ↦ rfl⟩
  let x : A →ₐ[R] C := ⟨a, RingHom.congr_fun h.symm⟩
  let y := Algebra.FormallySmooth.liftOfSurjective x q surj nilp
  exact ⟨y.toRingHom, congrArg AlgHom.toRingHom (Algebra.FormallySmooth.comp_liftOfSurjective
    x q surj nilp), RingHom.ext y.commutes⟩

lemma FormallyUnramified.ext (hf : f.FormallyUnramified) {p : B →+* C}
    (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f) : a = b := by
  algebraize [f, b.comp f]
  let x : A →ₐ[R] B := ⟨a, RingHom.congr_fun hh⟩
  let y : A →ₐ[R] B := ⟨b, fun _ ↦ rfl⟩
  exact congrArg AlgHom.toRingHom
    (Algebra.FormallyUnramified.lift_unique_of_ringHom p nilp x y h)

-- Self-thickening tests via the same universal square-zero extensions as Mathlib's
-- Algebra.FormallySmooth.of_comp_surjective,
-- Algebra.FormallyUnramified.iff_comp_injective_of_small.

lemma FormallySmooth.of_lift (h : ∀ ⦃D : Type max u v⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r) :
    f.FormallySmooth := by
  let := f.toAlgebra
  let P := Algebra.Generators.self R A
  let a := IsScalarTower.toAlgHom R P.Ring A
  let p := a.kerSquareLift
  have surj : Surjective p :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ P.algebraMap_surjective
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨b, h1, h2⟩ := h p.toRingHom surj sq _ p.comp_algebraMap
  exact Algebra.FormallySmooth.of_split a ⟨b, RingHom.congr_fun h2⟩
    (AlgHom.ext (RingHom.congr_fun h1))

lemma FormallyUnramified.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f → a = b) :
    f.FormallyUnramified := by
  let := f.toAlgebra
  let p := (Algebra.TensorProduct.lmul' R (S := A)).kerSquareLift
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  constructor
  by_contra! hn
  obtain ⟨a, b, ne⟩ := (KaehlerDifferential.endEquiv R A).injective.nontrivial
  exact ne (Subtype.ext (AlgHom.coe_ringHom_injective (h p.toRingHom sq _ _
    (congrArg AlgHom.toRingHom a.2) (congrArg AlgHom.toRingHom b.2)
    (a.1.comp_algebraMap.trans b.1.comp_algebraMap.symm))))

variable {ι : Type w} {κ : Type*} {z : ι → A} {t : κ → B}
open MvPolynomial

/-- Coordinates distinguishing infinitesimally close points. -/
def UnramCoord (f : R →+* A) (z : ι → A) : Prop :=
  (eval₂Hom f z).FormallyUnramified

lemma formalChart_iff : f.FormalChart z ↔ f.FormalCoord z ∧ f.UnramCoord z :=
  formallyEtale_iff

lemma FormalChart.formalCoord (h : f.FormalChart z) : f.FormalCoord z :=
  (formalChart_iff.mp h).1

lemma FormalChart.unramCoord (h : f.FormalChart z) : f.UnramCoord z :=
  (formalChart_iff.mp h).2

lemma FormalCoord.formallySmooth (h : f.FormalCoord z) : f.FormallySmooth := by
  have : (eval₂Hom f z).comp (algebraMap R _) = f := RingHom.ext (eval₂Hom_C _ _)
  rw [← this]
  exact .comp (formallySmooth_algebraMap.mpr inferInstance) h

lemma FormalChart.formallySmooth (h : f.FormalChart z) : f.FormallySmooth :=
  h.formalCoord.formallySmooth

lemma FormalCoord.lift (hf : f.FormalCoord z)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f)
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r ∧ ∀ i, b (z i) = v i := by
  obtain ⟨b, hp, hb⟩ := FormallySmooth.lift hf surj nilp
    (r := eval₂Hom r v) (a := a) (by rw [comp_eval₂Hom, comp_eval₂Hom, h, funext hv])
  refine ⟨b, hp, RingHom.ext fun x ↦ ?_, fun i ↦ ?_⟩
  · simpa using RingHom.congr_fun hb (MvPolynomial.C x)
  · simpa using RingHom.congr_fun hb (X i)

lemma UnramCoord.ext (hf : f.UnramCoord z)
    {p : B →+* C} (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  FormallyUnramified.ext hf nilp h (by rw [comp_eval₂Hom, comp_eval₂Hom, hh, funext hz])

lemma FormalCoord.of_lift (h : ∀ ⦃D : Type max u v w⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∀ v : ι → D, (∀ i, p (v i) = z i) →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r ∧ ∀ i, b (z i) = v i) :
    f.FormalCoord z := by
  refine FormallySmooth.of_lift fun D _ p surj sq r hr ↦ ?_
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq (r.comp MvPolynomial.C)
    (by rw [← RingHom.comp_assoc, hr]; exact RingHom.ext (eval₂Hom_C _ _))
    (fun i ↦ r (X i)) (fun i ↦ by simpa using RingHom.congr_fun hr (X i))
  refine ⟨b, hp, ringHom_ext (fun x ↦ ?_) (fun i ↦ ?_)⟩
  · rw [RingHom.comp_apply, eval₂Hom_C]
    exact RingHom.congr_fun hb x
  · simpa using hz i

lemma UnramCoord.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f →
    (∀ i, a (z i) = b (z i)) → a = b) :
    f.UnramCoord z :=
  FormallyUnramified.of_ext fun _ _ p sq a b ha hb hab ↦ h p sq a b ha hb
    (RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hab (MvPolynomial.C x))
    (fun i ↦ by simpa using RingHom.congr_fun hab (X i))

lemma FormalCoord.restrict (h : f.FormalCoord z) {e : κ → ι} (he : Injective e) :
    f.FormalCoord (z ∘ e) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  choose w hw using fun i ↦ surj (z i)
  obtain ⟨b, hp, hb, hz⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr (extend e v w) (by
    intro i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [he.extend_apply]
      exact hv j
    · rw [extend_apply' _ _ _ hi]
      exact hw i)
  exact ⟨b, hp, hb, fun j ↦ (hz (e j)).trans (he.extend_apply _ _ _)⟩

lemma UnramCoord.mono (h : f.UnramCoord z) {w : κ → A}
    (hw : Set.range z ⊆ Set.range w) : f.UnramCoord w := by
  refine of_ext fun D _ p sq a b ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab fun i ↦ ?_
  obtain ⟨j, hj⟩ := hw ⟨i, rfl⟩
  rw [← hj, he]

lemma FormalChart.reindex (h : f.FormalChart z) (e : κ ≃ ι) :
    f.FormalChart (z ∘ e) :=
  formalChart_iff.mpr ⟨h.formalCoord.restrict e.injective, h.unramCoord.mono
    (by rw [e.surjective.range_comp])⟩

lemma formalCoord_empty [IsEmpty ι] : f.FormalCoord z ↔ f.FormallySmooth := by
  refine ⟨FormalCoord.formallySmooth, fun h ↦ FormalCoord.of_lift fun D _ p surj sq r hr v hv ↦ ?_⟩
  obtain ⟨b, hp, hb⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr
  exact ⟨b, hp, hb, isEmptyElim⟩

lemma FormallyUnramified.unramCoord (h : f.FormallyUnramified) (z : ι → A) : f.UnramCoord z :=
  UnramCoord.of_ext fun _ _ _ sq _ _ ha hb hab _ ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab

lemma unramCoord_empty [IsEmpty ι] : f.UnramCoord z ↔ f.FormallyUnramified :=
  ⟨fun h ↦ .of_ext fun _ _ _ sq _ _ ha hb hab ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab isEmptyElim,
   fun h ↦ h.unramCoord _⟩

lemma formalChart_empty [IsEmpty ι] : f.FormalChart z ↔ f.FormallyEtale := by
  rw [formalChart_iff, formallyEtale_iff, formalCoord_empty, unramCoord_empty]

lemma formalChart_X (R ι : Type*) [CommRing R] :
    (algebraMap R (MvPolynomial ι R)).FormalChart X := by
  have : eval₂Hom (algebraMap R (MvPolynomial ι R)) X = RingHom.id _ :=
    ringHom_ext (fun x ↦ eval₂Hom_C _ _ x) (by simp)
  rw [FormalChart, this]
  exact .id _

lemma FormalCoord.comp (hf : f.FormalCoord z) (hg : g.FormalCoord t) :
    (g.comp f).FormalCoord (Sum.elim (g ∘ z) t) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨a, ha, ha', hz⟩ := hf.lift surj ⟨2, sq⟩ hr (v ∘ Sum.inl) (fun i ↦ hv (.inl i))
  obtain ⟨b, hp, hb, ht⟩ := hg.lift surj ⟨2, sq⟩ (a := RingHom.id _) ha
    (v ∘ Sum.inr) (fun j ↦ hv (.inr j))
  refine ⟨b, hp, by rw [← RingHom.comp_assoc, hb, ha'], fun i ↦ ?_⟩
  cases i with
  | inl i => exact (RingHom.congr_fun hb (z i)).trans (hz i)
  | inr j => exact ht j

lemma UnramCoord.comp (hf : f.UnramCoord z) (hg : g.UnramCoord t) :
    (g.comp f).UnramCoord (Sum.elim (g ∘ z) t) := by
  refine of_ext fun D _ p sq a b ha hb hab he ↦ ?_
  refine hg.ext ⟨2, sq⟩ (ha.trans hb.symm) ?_ (fun j ↦ he (.inr j))
  exact hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, ha, ← RingHom.comp_assoc _ b, hb])
    hab (fun i ↦ he (.inl i))

lemma FormalChart.comp (hf : f.FormalChart z) (hg : g.FormalChart t) :
    (g.comp f).FormalChart (Sum.elim (g ∘ z) t) :=
  formalChart_iff.mpr ⟨hf.formalCoord.comp hg.formalCoord, hf.unramCoord.comp hg.unramCoord⟩

lemma FormalCoord.postcomp (hf : f.FormalCoord z) (hg : g.FormallySmooth) :
    (g.comp f).FormalCoord (g ∘ z) := by
  unfold FormalCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallySmooth
  rw [← comp_eval₂Hom]
  exact .comp hf hg

lemma UnramCoord.postcomp (hf : f.UnramCoord z) (hg : g.FormallyUnramified) :
    (g.comp f).UnramCoord (g ∘ z) := by
  unfold UnramCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyUnramified
  rw [← comp_eval₂Hom]
  exact .comp hf hg

lemma FormalChart.postcomp (hf : f.FormalChart z) (hg : g.FormallyEtale) :
    (g.comp f).FormalChart (g ∘ z) := by
  unfold FormalChart
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyEtale
  rw [← comp_eval₂Hom]
  exact .comp hf hg

lemma FormalCoord.precomp (hg : g.FormalCoord t) (hf : f.FormallySmooth) :
    (g.comp f).FormalCoord t :=
  ((formalCoord_empty (z := Empty.elim)).mpr hf |>.comp hg).restrict Sum.inr_injective

lemma UnramCoord.precomp (hg : g.UnramCoord t) (hf : f.FormallyUnramified) :
    (g.comp f).UnramCoord t := by
  apply ((hf.unramCoord Empty.elim).comp hg).mono
  rintro _ ⟨(_|i), rfl⟩
  · contradiction
  · exact ⟨i, rfl⟩

lemma FormalChart.precomp (hg : g.FormalChart t) (hf : f.FormallyEtale) :
    (g.comp f).FormalChart t :=
  formalChart_iff.mpr ⟨hg.formalCoord.precomp hf.formallySmooth,
    hg.unramCoord.precomp hf.formallyUnramified⟩

lemma FormalCoord.of_comp (h : (g.comp f).FormalCoord (Sum.elim (g ∘ z) t))
    (hf : f.UnramCoord z) : g.FormalCoord t := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, ht⟩ := h.lift surj ⟨2, sq⟩ (r := r.comp f) (a := RingHom.id _)
    (by rw [← RingHom.comp_assoc, hr]; rfl) (Sum.elim (r ∘ z) v)
    (Sum.rec (fun i ↦ RingHom.congr_fun hr (z i)) hv)
  exact ⟨b, hp, hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, hp, hr]; rfl)
    hb (fun i ↦ ht (.inl i)), fun j ↦ ht (.inr j)⟩

lemma UnramCoord.of_comp (h : (g.comp f).UnramCoord (Sum.elim (g ∘ z) t)) :
    g.UnramCoord t :=
  of_ext fun _ _ _ sq _ _ ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm)
    (by rw [← RingHom.comp_assoc, hab, RingHom.comp_assoc])
    (Sum.rec (fun i ↦ RingHom.congr_fun hab (z i)) he)

lemma FormalChart.of_comp (h : (g.comp f).FormalChart (Sum.elim (g ∘ z) t))
    (hf : f.UnramCoord z) : g.FormalChart t :=
  formalChart_iff.mpr ⟨h.formalCoord.of_comp hf, h.unramCoord.of_comp⟩

lemma FormalCoord.of_precomp (h : (g.comp f).FormalCoord t) (hf : f.FormallyUnramified) :
    g.FormalCoord t := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, ht⟩ := h.lift surj ⟨2, sq⟩ (r := r.comp f) (a := RingHom.id _)
    (by rw [← RingHom.comp_assoc, hr]; rfl) v hv
  exact ⟨b, hp, hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, hp, hr]; rfl) hb, ht⟩

lemma UnramCoord.of_precomp (h : (g.comp f).UnramCoord t) : g.UnramCoord t :=
  of_ext fun _ _ _ sq _ _ ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm)
    (by rw [← RingHom.comp_assoc, hab, RingHom.comp_assoc]) he

lemma FormalChart.of_precomp (h : (g.comp f).FormalChart t) (hf : f.FormallyUnramified) :
    g.FormalChart t :=
  formalChart_iff.mpr ⟨h.formalCoord.of_precomp hf, h.unramCoord.of_precomp⟩

lemma FormalCoord.formallySmooth_of_comp (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.UnramCoord z) : g.FormallySmooth :=
  .of_comp hf (by rw [comp_eval₂Hom]; exact h)

lemma UnramCoord.formallyUnramified_of_comp (h : (g.comp f).UnramCoord (g ∘ z)) :
    g.FormallyUnramified :=
  .of_comp (f := eval₂Hom f z) (by rw [comp_eval₂Hom]; exact h)

lemma FormalChart.formallyEtale_of_comp (h : (g.comp f).FormalChart (g ∘ z))
    (hf : f.UnramCoord z) : g.FormallyEtale :=
  .of_comp hf (by rw [comp_eval₂Hom]; exact h)

section Quotient

variable {w : κ → A}

/-- Killing some coordinates. -/
lemma FormalCoord.quotient (h : f.FormalCoord (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalCoord (g ∘ w) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  have hz (i) : g (z i) = 0 :=
    show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨a, hp, hr', he⟩ := h.lift surj ⟨2, sq⟩ hr (Sum.elim 0 v)
    (Sum.rec (fun i ↦ (map_zero p).trans (hz i).symm) hv)
  have ha : ker g ≤ ker a := by
    rw [hk, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact he (.inl i)
  let b := g.liftOfSurjective hg ⟨a, ha⟩
  have hb : b.comp g = a := g.liftOfSurjective_comp ..
  exact ⟨b, (RingHom.cancel_right hg).mp (by rw [RingHom.comp_assoc, hb, hp]; rfl),
    by rw [← RingHom.comp_assoc, hb, hr'], fun j ↦
      (RingHom.congr_fun hb (w j)).trans (he (.inr j))⟩

lemma UnramCoord.quotient (h : f.UnramCoord (Sum.elim z w))
    (hg : g.FormallyUnramified) (hz : ∀ i, g (z i) = 0) :
    (g.comp f).UnramCoord (g ∘ w) := by
  refine of_ext fun D _ p sq a b ha hb hab hw ↦ ?_
  refine (h.postcomp hg).ext ⟨2, sq⟩ (ha.trans hb.symm) hab (Sum.rec (fun i ↦ ?_) hw)
  simp [hz]

lemma FormalChart.quotient (h : f.FormalChart (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalChart (g ∘ w) :=
  formalChart_iff.mpr ⟨h.formalCoord.quotient hg hk, h.unramCoord.quotient (.of_surjective hg)
    fun i ↦ show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩⟩

lemma FormalCoord.formallySmooth_quotient (h : f.FormalCoord z)
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormallySmooth := by
  have hh : f.FormalCoord (Sum.elim z Empty.elim) := by
    convert h.restrict (Equiv.sumEmpty ι Empty).injective using 1
    exact funext (Sum.rec (fun _ ↦ rfl) isEmptyElim)
  exact formalCoord_empty.mp (hh.quotient hg hk)

lemma FormalCoord.quotient_set (h : f.FormalCoord z) {s : Set ι}
    (hg : Surjective g) (hk : ker g = Ideal.span (z '' s)) :
    (g.comp f).FormalCoord (fun i : ↥(sᶜ) ↦ g (z i)) := by
  classical
  have hh : f.FormalCoord (Sum.elim (s.domRestrict z) (sᶜ.domRestrict z)) := by
    convert h.restrict (Equiv.Set.sumCompl s).injective using 1
    exact funext (Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl))
  exact hh.quotient hg (by rw [Set.range_domRestrict, hk])

lemma FormalChart.formallyEtale_quotient (h : f.FormalChart z)
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormallyEtale := by
  have hh : f.FormalChart (Sum.elim z Empty.elim) := by
    convert h.reindex (Equiv.sumEmpty ι Empty) using 1
    exact funext (Sum.rec (fun _ ↦ rfl) isEmptyElim)
  exact formalChart_empty.mp (hh.quotient hg hk)

lemma FormalChart.quotient_set (h : f.FormalChart z) {s : Set ι}
    (hg : Surjective g) (hk : ker g = Ideal.span (z '' s)) :
    (g.comp f).FormalChart (fun i : ↥(sᶜ) ↦ g (z i)) := by
  classical
  have hh : f.FormalChart (Sum.elim (s.domRestrict z) (sᶜ.domRestrict z)) := by
    convert h.reindex (Equiv.Set.sumCompl s) using 1
    exact funext (Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl))
  exact hh.quotient hg (by rw [Set.range_domRestrict, hk])

end Quotient

section BaseChange

variable {S : Type*} [CommRing S] [Algebra R S] [Algebra R A]
  [Algebra R B] [Algebra A B] [Algebra S B] [IsScalarTower R S B] [IsScalarTower R A B]

lemma _root_.Algebra.IsPushout.exists_ringHom (H : Algebra.IsPushout R S A B)
    {a : S →+* C} {b : A →+* C} (hab : a.comp (algebraMap R S) = b.comp (algebraMap R A)) :
    ∃ c : B →+* C, c.comp (algebraMap S B) = a ∧ c.comp (algebraMap A B) = b := by
  let := (a.comp (algebraMap R S)).toAlgebra
  let x : S →ₐ[R] C := ⟨a, fun _ ↦ rfl⟩
  let y : A →ₐ[R] C := ⟨b, RingHom.congr_fun hab.symm⟩
  have h : ∀ i j, x i * y j = y j * x i := fun _ _ ↦ mul_comm ..
  exact ⟨(Algebra.pushoutDesc B x y h).toRingHom,
    RingHom.ext (Algebra.pushoutDesc_left B x y h), RingHom.ext (Algebra.pushoutDesc_right B x y h)⟩

lemma _root_.Algebra.IsPushout.ringHom_ext (H : Algebra.IsPushout R S A B)
    {a b : B →+* C} (h : a.comp (algebraMap S B) = b.comp (algebraMap S B))
    (h' : a.comp (algebraMap A B) = b.comp (algebraMap A B)) : a = b := by
  let := (b.comp (algebraMap R B)).toAlgebra
  have he : a.comp (algebraMap R B) = b.comp (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R S B, ← RingHom.comp_assoc, h, RingHom.comp_assoc]
  let x : B →ₐ[R] C := ⟨a, RingHom.congr_fun he⟩
  let y : B →ₐ[R] C := ⟨b, fun _ ↦ rfl⟩
  have e : x = y := Algebra.IsPushout.algHom_ext (S := S) (R' := A) B
    (AlgHom.ext (RingHom.congr_fun h')) (AlgHom.ext (RingHom.congr_fun h))
  exact congrArg AlgHom.toRingHom e

lemma FormalCoord.baseChange (h : (algebraMap R A).FormalCoord z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).FormalCoord (algebraMap A B ∘ z) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨a, hp, ha, hz⟩ := h.lift surj ⟨2, sq⟩ (a := algebraMap A B)
    (r := r.comp (algebraMap R S))
    (by rw [← RingHom.comp_assoc, hr, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]) v hv
  obtain ⟨b, hb, hb'⟩ := H.exists_ringHom ha.symm
  refine ⟨b, H.ringHom_ext ?_ ?_, hb, fun i ↦
    (RingHom.congr_fun hb' (z i)).trans (hz i)⟩
  · rw [RingHom.comp_assoc, hb, hr]; rfl
  · rw [RingHom.comp_assoc, hb', hp]; rfl

lemma UnramCoord.baseChange (h : (algebraMap R A).UnramCoord z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).UnramCoord (algebraMap A B ∘ z) := by
  refine of_ext fun D _ p sq a b ha hb hab hz ↦ H.ringHom_ext hab
    (h.ext ⟨2, sq⟩ ?_ ?_ hz)
  · rw [← RingHom.comp_assoc, ha, ← RingHom.comp_assoc _ b, hb]
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq R S B, ← RingHom.comp_assoc, hab, RingHom.comp_assoc]

lemma FormalChart.baseChange (h : (algebraMap R A).FormalChart z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).FormalChart (algebraMap A B ∘ z) :=
  formalChart_iff.mpr ⟨h.formalCoord.baseChange H, h.unramCoord.baseChange H⟩

end BaseChange

end RingHom
