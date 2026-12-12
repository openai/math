module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Basic
import Mathlib.RingTheory.RingHom.Surjective

/-!
# Squares of models

Pullback toolkit: pushout on rings, pulling models along generically
smooth maps. Stability of Trim and Nis. Principal open calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

open CategoryTheory Limits Function

section

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  {f : A →+* B} {g : A →+* C} {i : B →+* D} {j : C →+* D}

lemma RSq.isPushout (h : RSq f g i j) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (CommRingCat.ofHom i) (CommRingCat.ofHom j) := by
  refine IsPushout.mk' (CommRingCat.hom_ext h.sq) ?_ ?_
  · intro T d d' e e'
    exact CommRingCat.hom_ext (h.uniq (congrArg CommRingCat.Hom.hom e)
      (congrArg CommRingCat.Hom.hom e'))
  · intro T b c e
    obtain ⟨d,hb,hc⟩ := h.lift b.hom c.hom (congrArg CommRingCat.Hom.hom e)
    exact ⟨CommRingCat.ofHom d, CommRingCat.hom_ext hb, CommRingCat.hom_ext hc⟩

lemma RSq.property {P : ∀ {A B : Type} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (h : RSq f g i j) (hp : RingHom.IsStableUnderBaseChange P) (hf : P f) : P j :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr hp).1
    h.isPushout.flip hf

lemma RSq.etale (h : RSq f g i j) (hf : f.Etale) : j.Etale :=
  h.property RingHom.Etale.isStableUnderBaseChange hf

lemma RSq.surj (h : RSq f g i j) (hf : Surjective f) : Surjective j :=
  h.property RingHom.surjective_isStableUnderBaseChange hf

lemma RSq.fp (h : RSq f g i j) (hf : f.FinitePresentation) : j.FinitePresentation :=
  h.property RingHom.finitePresentation_isStableUnderBaseChange hf

lemma RSq.self (g : A →+* C) : RSq (RingHom.id A) g g (RingHom.id C) where
  sq := rfl
  lift _ c e := ⟨c,e.symm,rfl⟩
  uniq _ h := h

lemma RSq.of_isPushout (h : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g)
    (CommRingCat.ofHom i) (CommRingCat.ofHom j)) : RSq f g i j where
  sq := congrArg CommRingCat.Hom.hom h.w
  lift b c e :=
    ⟨(h.desc (CommRingCat.ofHom b) (CommRingCat.ofHom c) (CommRingCat.hom_ext e)).hom,
      congrArg CommRingCat.Hom.hom (h.inl_desc ..),
      congrArg CommRingCat.Hom.hom (h.inr_desc ..)⟩
  uniq {_} {_} {d} {d'} e e' :=
    congrArg CommRingCat.Hom.hom (show CommRingCat.ofHom d = CommRingCat.ofHom d' from
      h.hom_ext (CommRingCat.hom_ext e) (CommRingCat.hom_ext e'))

variable {B' D' : Type} [CommRing B'] [CommRing D']
  {f' : B →+* B'} {i' : B' →+* D'} {j' : D →+* D'}

lemma RSq.trans (h : RSq f g i j) (h' : RSq f' i i' j') :
    RSq (f'.comp f) g i' (j'.comp j) :=
  .of_isPushout (h.isPushout.paste_horiz h'.isPushout)

lemma RSq.cancel (h : RSq f g i j) (h' : RSq (f'.comp f) g i' (j'.comp j))
    (e : i'.comp f' = j'.comp i) : RSq f' i i' j' :=
  .of_isPushout (IsPushout.of_left h'.isPushout (CommRingCat.hom_ext e) h.isPushout)

end

variable {R S : Type} [CommRing R] [CommRing S] {p : ℕ}
variable {D E D' E' : PolynomialModel R p}

/-- A model pullback square given by a ring pushout. We use base arrows first. -/
abbrev PB (f : E ⟶ D) (g : D' ⟶ D) (i : E' ⟶ E) (j : E' ⟶ D') :=
  RSq f.rh g.rh i.rh j.rh

lemma Hom.comm (f : E ⟶ D) : f.rh.comp (algebraMap R D.A) = algebraMap R E.A :=
  RingHom.ext f.algh.commutes

/-- If the first map is a model map, so is a ring map whose composite
is such. -/
def lifted {F : PolynomialModel R p} (f : E ⟶ D) (g : F ⟶ D) (k : E.A →+* F.A)
    (e : k.comp f.rh = g.rh) : F ⟶ E :=
  have h : k.comp (algebraMap R E.A) = algebraMap R F.A := by
    rw [← f.comm, ← RingHom.comp_assoc, e, g.comm]
  hom ⟨k,RingHom.congr_fun h⟩

lemma lifted_rh {F : PolynomialModel R p} (f : E ⟶ D) (g : F ⟶ D) (k : E.A →+* F.A)
    (e : k.comp f.rh = g.rh) : (lifted f g k e).rh = k := rfl

section
variable {f : E ⟶ D} {g : D' ⟶ D} {i : E' ⟶ E} {j : E' ⟶ D'}

lemma PB.w (s : PB f g i j) : i ≫ f = j ≫ g := hom_ext_ring s.sq

lemma PB.isPullback (s : PB f g i j) : IsPullback i j f g := by
  refine IsPullback.mk' s.w ?_ ?_
  · intro X a b h h'
    exact hom_ext_ring (s.uniq (congrArg Hom.rh h) (congrArg Hom.rh h'))
  · intro X a b e
    obtain ⟨d,h,h'⟩ := s.lift a.rh b.rh (congrArg Hom.rh e)
    exact ⟨lifted i a d h, hom_ext_ring h, hom_ext_ring h'⟩

lemma Hom.fp (f : E ⟶ D) : f.rh.FinitePresentation := by
  let := f.rh.toAlgebra
  have : IsScalarTower R D.A E.A := .of_algebraMap_eq' f.comm.symm
  exact Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R D.A E.A

open scoped TensorProduct in
lemma exists_PB {f : E ⟶ D} (h : GS p f.rh) (g : D' ⟶ D) :
    ∃ (E' : PolynomialModel R p) (i : E' ⟶ E) (j : E' ⟶ D'), PB f g i j := by
  let := f.rh.toAlgebra
  let := g.rh.toAlgebra
  have : IsScalarTower R D.A D'.A := .of_algebraMap_eq' g.comm.symm
  have : Algebra.FinitePresentation D.A E.A := f.fp
  let B := D'.A ⊗[D.A] E.A
  have sq := (RSq.tensor D.A D'.A E.A).flip
  let E' := over D' B (h.sq sq)
  let j : E' ⟶ D' := hom (IsScalarTower.toAlgHom R D'.A B)
  exact ⟨E', lifted f (j ≫ g) _ sq.sq, j, sq⟩

end

lemma Null.pull (h : Null D) (f : E ⟶ D) : Null E := unit_map f.rh h

lemma Null.pull' (h : Null D) {X : PolynomialModel S p} (b : D.A →+* X.A) : Null X :=
  unit_map b h

lemma Trim.ge {f : E ⟶ D} (h : Trim f) : GE p f.rh := h.gi.ge

lemma Nis.ge {f : E ⟶ D} (h : Nis f) : GE p f.rh := GE.of_etale h.etale

section
variable {X Y : PolynomialModel S p} {f : E ⟶ D} {g : D.A →+* X.A} {i : E.A →+* Y.A}
  {j : Y ⟶ X}

lemma Trim.pull' (h : Trim f) (s : RSq f.rh g i j.rh) : Trim j :=
  ⟨s.surj h.surj, h.gi.sq s⟩

lemma Nis.pull' (h : Nis f) (s : RSq f.rh g i j.rh) : Nis j := by
  refine ⟨s.etale h.etale, ?_⟩
  intro T _ hp
  constructor
  · intro a b e
    dsimp only at e
    refine s.uniq ((h.iso hp).injective ?_) e
    rw [RingHom.comp_assoc, RingHom.comp_assoc, s.sq, ← RingHom.comp_assoc,
      e, RingHom.comp_assoc]
  · intro b
    obtain ⟨c,e⟩ := (h.iso hp).surjective (b.comp g)
    obtain ⟨a,-,ha⟩ := s.lift c b e
    exact ⟨a,ha⟩

end

section
variable {f : E ⟶ D} {g : D' ⟶ D} {i : E' ⟶ E} {j : E' ⟶ D'}

lemma Trim.pull (h : Trim f) (s : PB f g i j) : Trim j := h.pull' s

lemma Nis.pull (h : Nis f) (s : PB f g i j) : Nis j := h.pull' s
end

section

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {x y : A} {f : A →+* B} {g : B →+* C}

lemma Open.of_isLocalization [Algebra A B] (x : A) [IsLocalization.Away x B] :
    Open x (algebraMap A B) where
  unit := IsLocalization.Away.algebraMap_isUnit x
  lift _ h := ⟨IsLocalization.Away.lift x h, RingHom.ext (IsLocalization.Away.lift_eq _ h)⟩
  uniq e := IsLocalization.ringHom_ext (Submonoid.powers x) e

lemma Open.isLocalization [Algebra A B] (h : Open x (algebraMap A B)) :
    IsLocalization.Away x B := by
  let T := Localization.Away x
  have t := Open.of_isLocalization (B := T) x
  obtain ⟨l,el⟩ := t.lift _ h.unit
  obtain ⟨r,er⟩ := h.lift _ t.unit
  have hl : Bijective l := by
    have e : r.comp l = RingHom.id _ := t.uniq (by rwa [RingHom.comp_assoc, el])
    have e' : l.comp r = RingHom.id _ := h.uniq (by rwa [RingHom.comp_assoc, er])
    exact bijective_iff_has_inverse.mpr ⟨r,RingHom.congr_fun e,RingHom.congr_fun e'⟩
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers x)
    (AlgEquiv.ofBijective (⟨l,RingHom.congr_fun el⟩ : T →ₐ[A] B) hl)

lemma Open.etale (h : Open x f) : f.Etale := by
  let := f.toAlgebra
  have : IsLocalization.Away x B := Open.isLocalization h
  exact Algebra.Etale.of_isLocalizationAway x

lemma Open.ge (h : Open x f) : GE p f := GE.of_etale h.etale

lemma Open.sq {H : Type} [CommRing H] {a : A →+* C}
    {i : B →+* H} {j : C →+* H}
    (h : Open x f) (s : RSq f a i j) : Open (a x) j where
  unit := by
    change IsUnit ((j.comp a) x)
    rw [← s.sq]
    exact h.unit.map i
  lift c hc := by
    obtain ⟨b,e⟩ := h.lift (c.comp a) hc
    obtain ⟨l,-,hl⟩ := s.lift b c e
    exact ⟨l,hl⟩
  uniq e := s.uniq (h.uniq (by
    rw [RingHom.comp_assoc,RingHom.comp_assoc,s.sq, ← RingHom.comp_assoc,e,
      RingHom.comp_assoc])) e

lemma Open.rsq {H : Type} [CommRing H] {a : A →+* C}
    {i : B →+* H} {j : C →+* H}
    (h : Open x f) (k : Open (a x) j) (e : i.comp f = j.comp a) :
    RSq f a i j where
  sq := e
  lift b c eq := by
    have u : IsUnit ((c.comp a) x) := eq ▸ h.unit.map b
    obtain ⟨l,rfl⟩ := k.lift c u
    exact ⟨l,h.uniq (by rw [eq,RingHom.comp_assoc,RingHom.comp_assoc,e]),rfl⟩
  uniq _ := k.uniq

lemma Open.trans (h : Open x f) (k : Open (f y) g) : Open (x*y) (g.comp f) where
  unit := by rw [map_mul]; exact (h.unit.map g).mul k.unit
  lift a u := by
    rw [map_mul,IsUnit.mul_iff] at u
    obtain ⟨b,rfl⟩ := h.lift a u.1
    obtain ⟨c,rfl⟩ := k.lift b u.2
    exact ⟨c,rfl⟩
  uniq e := k.uniq (h.uniq e)

lemma Open.cancel (h : Open x f) (k : Open (x*y) (g.comp f)) :
    Open (f y) g where
  unit := (IsUnit.mul_iff.mp (map_mul (g.comp f) x y ▸ k.unit)).2
  lift b hb := by
    obtain ⟨c,e⟩ := k.lift (b.comp f) (by rw [map_mul]; exact (h.unit.map b).mul hb)
    exact ⟨c,h.uniq e⟩
  uniq e := k.uniq (by rw [← RingHom.comp_assoc,e,RingHom.comp_assoc])

lemma Open.of_unit (u : IsUnit x) : Open x (RingHom.id A) where
  unit := u
  lift a _ := ⟨a,rfl⟩
  uniq e := e

lemma Open.mul_unit {u : A} (h : Open x f) (hu : IsUnit u) :
    Open (u * x) f :=
  (Open.of_unit hu).trans (g := f) h

lemma Open.frac (h : Open x f) (b : B) : ∃ n : ℕ, ∃ a, b * f x ^ n = f a := by
  let := f.toAlgebra
  have : IsLocalization.Away x B := Open.isLocalization h
  exact IsLocalization.Away.surj x b

lemma Open.shrink (h : Open x f) {a b} (e : f a = f b) :
    ∃ n : ℕ, x^n * a = x^n * b := by
  let := f.toAlgebra
  have : IsLocalization.Away x B := Open.isLocalization h
  exact IsLocalization.Away.exists_of_eq x (S := B) e

end

lemma open_jaway (D : PolynomialModel R p) (x : D.A) : Open x (D.jaway x).rh :=
  Open.of_isLocalization (B := Localization.Away x) x

lemma Open.factor {x : D.A} {f : E ⟶ D} (h : Open x f.rh)
    (g : D' ⟶ D) (u : IsUnit (g.rh x)) :
    ∃ l : D' ⟶ E, l ≫ f = g := by
  obtain ⟨l,e⟩ := h.lift _ u
  exact ⟨lifted f g l e,hom_ext_ring e⟩

lemma Open.mono {x : D.A} {f : E ⟶ D} (h : Open x f.rh) : Mono f :=
  ⟨fun _ _ e ↦ hom_ext_ring (h.uniq (congrArg Hom.rh e))⟩

lemma Open.isIso {x : D.A} {f : E ⟶ D} (h : Open x f.rh) (u : IsUnit x) :
    IsIso f := by
  obtain ⟨g,e⟩ := h.factor (𝟙 _) u
  have := h.mono
  exact ⟨g,(cancel_mono f).mp (by simp [e]),e⟩

lemma Open.pb {x : D.A} {f : E ⟶ D} (h : Open x f.rh) (g : D' ⟶ D)
    {j : E' ⟶ D'} (k : Open (g.rh x) j.rh) :
    ∃ i, PB f g i j := by
  obtain ⟨i,e⟩ := h.factor (j ≫ g) k.unit
  exact ⟨i,h.rsq k (congrArg Hom.rh e)⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel
