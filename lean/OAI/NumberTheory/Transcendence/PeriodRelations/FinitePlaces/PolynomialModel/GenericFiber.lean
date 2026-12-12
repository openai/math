module

public import Mathlib.RingTheory.RingHom.Etale

/-!
# Generic-fiber predicates

We use polynomial integral models, inverting the natural number `p`.
Some convenient universal criteria, for working on affine charts and their
pullbacks. `GS` is formal smoothness generically, `GU` formal unramifiedness,
`GE` formal étaleness; `GI` is isomorphism. In this file we also relate
to the Mathlib predicates after literal localization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

open Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- Invert p. -/
abbrev Loc (p : ℕ) (A : Type) [CommRing A] := Localization.Away (p : A)

def GS (p : ℕ) (f : A →+* B) : Prop :=
  ∀ ⦃T : Type⦄ [CommRing T], IsUnit (p : T) →
    ∀ (I : Ideal T), I ^ 2 = ⊥ →
      ∀ (a : A →+* T) (b : B →+* T ⧸ I), (Ideal.Quotient.mk I).comp a = b.comp f →
        ∃ c : B →+* T, c.comp f = a ∧ (Ideal.Quotient.mk I).comp c = b

def GU (p : ℕ) (f : A →+* B) : Prop :=
  ∀ ⦃T : Type⦄ [CommRing T], IsUnit (p : T) →
    ∀ (I : Ideal T), I ^ 2 = ⊥ → ∀ {b c : B →+* T}, b.comp f = c.comp f →
      (Ideal.Quotient.mk I).comp b = (Ideal.Quotient.mk I).comp c → b = c

def GE (p : ℕ) (f : A →+* B) : Prop := GS p f ∧ GU p f

def GI (p : ℕ) (f : A →+* B) : Prop :=
  ∀ ⦃T : Type⦄ [CommRing T], IsUnit (p : T) →
    Bijective (fun b : B →+* T ↦ b.comp f)

variable {p : ℕ} {f : A →+* B} {g : B →+* C}

lemma unit_map (g : A →+* B) (h : IsUnit (p : A)) : IsUnit (p : B) := by
  simpa using h.map g

lemma GI.ge (h : GI p f) : GE p f := by
  refine ⟨?_, fun _ _ hp _ _ _ _ e _ ↦ (h hp).injective e⟩
  intro T _ hp I hI a b hab
  obtain ⟨c, rfl⟩ := (h hp).surjective a
  exact ⟨c, rfl, (h (unit_map (Ideal.Quotient.mk I) hp)).injective hab⟩

lemma GI.trans (hf : GI p f) (hg : GI p g) : GI p (g.comp f) := by
  intro T _ hp
  exact (hf hp).comp (hg hp)

lemma GS.trans (hf : GS p f) (hg : GS p g) : GS p (g.comp f) := by
  intro T _ hp I hI a c hac
  obtain ⟨b, rfl, hb⟩ := hf hp I hI a (c.comp g) hac
  obtain ⟨d, rfl, hd⟩ := hg hp I hI b c hb
  exact ⟨d, rfl, hd⟩

lemma GU.trans (hf : GU p f) (hg : GU p g) : GU p (g.comp f) := by
  intro T _ hp I hI b c e e'
  exact hg hp I hI (hf hp I hI e (congrArg (fun h ↦ h.comp g) e')) e'

lemma GE.trans (hf : GE p f) (hg : GE p g) : GE p (g.comp f) :=
  ⟨hf.1.trans hg.1, hf.2.trans hg.2⟩

lemma GS.cancel (h : GS p (g.comp f)) (hf : GU p f) : GS p g := by
  intro T _ hp I hI b c e
  obtain ⟨d, e', rfl⟩ := h hp I hI (b.comp f) c (congrArg (fun z ↦ z.comp f) e)
  exact ⟨d, hf hp I hI e' e.symm, rfl⟩

lemma GU.cancel (h : GU p (g.comp f)) : GU p g := by
  intro T _ hp I hI b c e e'
  exact h hp I hI (congrArg (fun z ↦ z.comp f) e) e'

lemma GE.cancel (h : GE p (g.comp f)) (hf : GU p f) : GE p g :=
  ⟨h.1.cancel hf, h.2.cancel⟩

lemma GS.cancelLoc (h : GS p (g.comp f)) (hg : GI p g) : GS p f := by
  intro T _ hp I hI a b e
  obtain ⟨b', rfl⟩ := (hg (unit_map (Ideal.Quotient.mk I) hp)).surjective b
  obtain ⟨c, e', rfl⟩ := h hp I hI a b' e
  exact ⟨c.comp g, e', rfl⟩

lemma GU.cancelLoc (h : GU p (g.comp f)) (hg : GI p g) : GU p f := by
  intro T _ hp I hI b c e e'
  obtain ⟨b', rfl⟩ := (hg hp).surjective b
  obtain ⟨c', rfl⟩ := (hg hp).surjective c
  exact congrArg (fun z ↦ z.comp g)
    (h hp I hI e ((hg (unit_map (Ideal.Quotient.mk I) hp)).injective e'))

lemma GE.cancelLoc (h : GE p (g.comp f)) (hg : GI p g) : GE p f :=
  ⟨h.1.cancelLoc hg, h.2.cancelLoc hg⟩

lemma GI.loc (p : ℕ) (A : Type) [CommRing A] :
    GI p (algebraMap A (Loc p A)) := by
  intro T _ hp
  refine ⟨fun _ _ e ↦ IsLocalization.ringHom_ext (Submonoid.powers (p : A)) e, fun f ↦ ?_⟩
  have u : IsUnit (f (p : A)) := by simpa using hp
  exact ⟨IsLocalization.Away.lift (p : A) u,
    RingHom.ext (IsLocalization.Away.lift_eq _ u)⟩

lemma unit_loc (p : ℕ) (A : Type) [CommRing A] : IsUnit (p : Loc p A) := by
  simpa using (IsLocalization.Away.algebraMap_isUnit (p : A) (S := Loc p A))

section
variable [Algebra A B]

lemma GS.of_formallySmooth (h : Algebra.FormallySmooth A B) : GS p (algebraMap A B) := by
  intro T _ _ I hI a b e
  let := a.toAlgebra
  let b' : B →ₐ[A] T ⧸ I := ⟨b, RingHom.congr_fun e.symm⟩
  obtain ⟨c, hc⟩ := Algebra.FormallySmooth.iff_comp_surjective.mp h I hI b'
  exact ⟨c.toRingHom, RingHom.ext c.commutes, congrArg AlgHom.toRingHom hc⟩

lemma GU.of_formallyUnramified (h : Algebra.FormallyUnramified A B) :
    GU p (algebraMap A B) := by
  intro T _ _ I hI b c e e'
  let := (c.comp (algebraMap A B)).toAlgebra
  let b' : B →ₐ[A] T := ⟨b, RingHom.congr_fun e⟩
  let c' : B →ₐ[A] T := ⟨c, fun _ ↦ rfl⟩
  have : b' = c' := Algebra.FormallyUnramified.iff_comp_injective.mp h I hI
    (AlgHom.ext (RingHom.congr_fun e'))
  exact congrArg AlgHom.toRingHom this

lemma GS.formallySmooth (h : GS p (algebraMap A B)) (hp : IsUnit (p : B)) :
    Algebra.FormallySmooth A B := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro T _ _ I hI b
  have u : IsUnit (p : T) := by
    rw [← (show IsNilpotent I from ⟨2,hI⟩).isUnit_quotient_mk_iff, map_natCast]
    exact unit_map b.toRingHom hp
  obtain ⟨c,e,e'⟩ := h u I hI (algebraMap A T) b.toRingHom
    (RingHom.ext b.commutes).symm
  exact ⟨⟨c, RingHom.congr_fun e⟩, AlgHom.ext (RingHom.congr_fun e')⟩

lemma GU.formallyUnramified (h : GU p (algebraMap A B)) (hp : IsUnit (p : B)) :
    Algebra.FormallyUnramified A B := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro T _ _ I hI b c e
  have : b.toRingHom = c.toRingHom := h (unit_map b.toRingHom hp) I hI
    ((RingHom.ext b.commutes).trans (RingHom.ext c.commutes).symm)
    (congrArg AlgHom.toRingHom e)
  exact AlgHom.ext (RingHom.congr_fun this)

lemma GE.of_formallyEtale (h : Algebra.FormallyEtale A B) : GE p (algebraMap A B) :=
  ⟨.of_formallySmooth inferInstance, .of_formallyUnramified inferInstance⟩

lemma GE.formallyEtale (h : GE p (algebraMap A B)) (hp : IsUnit (p : B)) :
    Algebra.FormallyEtale A B :=
  Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr
    ⟨h.2.formallyUnramified hp, h.1.formallySmooth hp⟩

/-- Formal lift predicate agrees with smoothness after localization on finitely
presented algebras. -/
lemma gs_iff_smooth_loc [Algebra.FinitePresentation A B] :
    GS p (algebraMap A B) ↔ Algebra.Smooth A (Loc p B) := by
  constructor
  · intro h
    have e := h.trans (GI.loc p B).ge.1
    rw [← IsScalarTower.algebraMap_eq] at e
    exact ⟨e.formallySmooth (unit_loc ..), .of_isLocalizationAway (p : B)⟩
  · intro h
    apply GS.cancelLoc _ (GI.loc p B)
    rw [← IsScalarTower.algebraMap_eq]
    exact GS.of_formallySmooth inferInstance

lemma ge_iff_etale_loc [Algebra.FinitePresentation A B] :
    GE p (algebraMap A B) ↔ Algebra.Etale A (Loc p B) := by
  constructor
  · intro h
    have e := h.trans (GI.loc p B).ge
    rw [← IsScalarTower.algebraMap_eq] at e
    exact ⟨e.formallyEtale (unit_loc ..), .of_isLocalizationAway (p : B)⟩
  · intro h
    apply GE.cancelLoc _ (GI.loc p B)
    rw [← IsScalarTower.algebraMap_eq]
    exact GE.of_formallyEtale inferInstance

end

variable {D : Type} [CommRing D]

/-- Pushout square stated explicitly on ring homs. -/
structure RSq (f : A →+* B) (g : A →+* C) (i : B →+* D) (j : C →+* D) : Prop where
  sq : i.comp f = j.comp g
  lift {T : Type} [CommRing T] (b : B →+* T) (c : C →+* T) :
    b.comp f = c.comp g → ∃ d : D →+* T, d.comp i = b ∧ d.comp j = c
  uniq {T : Type} [CommRing T] {d d' : D →+* T} :
    d.comp i = d'.comp i → d.comp j = d'.comp j → d = d'

variable {g' : A →+* C} {i : B →+* D} {j : C →+* D}

lemma RSq.flip (h : RSq f g' i j) : RSq g' f j i where
  sq := h.sq.symm
  lift b c e := by obtain ⟨d,rfl,rfl⟩ := h.lift c b e.symm; exact ⟨d,rfl,rfl⟩
  uniq e e' := h.uniq e' e

lemma GS.sq (h : GS p f) (s : RSq f g' i j) : GS p j := by
  intro T _ hp I hI c d e
  obtain ⟨b, hb, hb'⟩ := h hp I hI (c.comp g') (d.comp i) (by
    rw [← RingHom.comp_assoc, e, RingHom.comp_assoc, RingHom.comp_assoc, s.sq])
  obtain ⟨l, rfl, rfl⟩ := s.lift b c hb
  exact ⟨l, rfl, s.uniq hb' e⟩

lemma GU.sq (h : GU p f) (s : RSq f g' i j) : GU p j := by
  intro T _ hp I hI d d' e e'
  refine s.uniq (h hp I hI ?_ ?_) e
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, s.sq, ← RingHom.comp_assoc, e,
      RingHom.comp_assoc]
  · rw [← RingHom.comp_assoc, e', RingHom.comp_assoc]

lemma GE.sq (h : GE p f) (s : RSq f g' i j) : GE p j :=
  ⟨h.1.sq s, h.2.sq s⟩

lemma GI.sq (h : GI p f) (s : RSq f g' i j) : GI p j := by
  intro T _ hp
  constructor
  · intro d d' e
    refine s.uniq ((h hp).injective ?_) e
    dsimp only at e
    rw [RingHom.comp_assoc, RingHom.comp_assoc, s.sq, ← RingHom.comp_assoc, e,
      RingHom.comp_assoc]
  · intro c
    obtain ⟨b,hb⟩ := (h hp).surjective (c.comp g')
    obtain ⟨d, -, hd⟩ := s.lift b c hb
    exact ⟨d,hd⟩

open scoped TensorProduct

section
variable (A B C)
variable [Algebra A B] [Algebra A C]

lemma RSq.tensor : RSq (algebraMap A B) (algebraMap A C)
    (algebraMap B (B ⊗[A] C)) Algebra.TensorProduct.includeRight.toRingHom where
  sq := by
    rw [← IsScalarTower.algebraMap_eq]
    exact (RingHom.ext Algebra.TensorProduct.includeRight.commutes).symm
  lift {T} _ b c e := by
    let := (c.comp (algebraMap A C)).toAlgebra
    let b' : B →ₐ[A] T := ⟨b,RingHom.congr_fun e⟩
    let c' : C →ₐ[A] T := ⟨c,fun _ ↦ rfl⟩
    refine ⟨(Algebra.TensorProduct.lift b' c' (fun _ _ ↦ .all ..)).toRingHom, ?_, ?_⟩
    · ext
      simp [b']
    · ext
      simp [c']
  uniq {T} _ {d d'} e e' := by
    ext z
    · exact RingHom.congr_fun e z
    · exact RingHom.congr_fun e' z
end

lemma GE.of_etale (h : f.Etale) : GE p f := by
  let := f.toAlgebra
  have : Algebra.Etale A B := h
  exact .of_formallyEtale inferInstance

lemma GS.of_smooth (h : f.Smooth) : GS p f := by
  let := f.toAlgebra
  have : Algebra.Smooth A B := h
  exact .of_formallySmooth inferInstance

lemma GI.id (p : ℕ) (A : Type) [CommRing A] : GI p (RingHom.id A) := by
  intro T _ hp
  simp only [RingHom.comp_id]
  exact bijective_id

lemma GI.of_bijective (h : Bijective f) : GI p f := by
  let e := RingEquiv.ofBijective f h
  intro T _ hp
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun a ↦ a.comp e.symm.toRingHom, ?_, ?_⟩
  · intro b
    ext t
    exact congrArg b (e.apply_symm_apply t)
  · intro a
    ext t
    exact congrArg a (e.symm_apply_apply t)

lemma GU.of_surjective (h : Surjective f) : GU p f := by
  intro T _ _ I _ b c e _
  ext t
  obtain ⟨t,rfl⟩ := h t
  exact RingHom.congr_fun e t

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel
