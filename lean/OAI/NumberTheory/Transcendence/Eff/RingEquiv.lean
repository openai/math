module

public import OAI.NumberTheory.Transcendence.Eff.RingHom
public import Mathlib.Algebra.Category.Ring.Basic

/-! # Ring equivalences

Represent both directions. Also includes some rules for `CommRingCat`
(for isomorphisms, see `OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Category`, where we
only represent the forward arrow).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

instance repRingEquiv {R : Type u} {S : Type v} [Mul R] [Add R] [Mul S] [Add S] [ERep R] [ERep S] :
    ERep (R ≃+* S) :=
  ⟨fun e => getE (⇑e) ∧ₑ getE (⇑e.symm)⟩

instance repCommRingCatHom (R S : CommRingCat.{u}) [ERep R] [ERep S] :
    ERep (R ⟶ S) :=
  .via fun f => ⇑f

local macro "WEAK " R:ident ppSpace l:level ", " t:term : term =>
  `(ALL ($R:ident : Type $l) [Mul $R] [Add $R] [ERep $R], $t)

@[effect low] lemma ringEquiv_coe :
    Can (WEAK R u, WEAK S v, INPUT e : R ≃+* S, getE (⇑e)) := by
  eff_intro _ _ _ _ _ _ _ _ (e, h)
  eff_apply h eff_fst

@[effect] lemma ringEquiv_symm :
    Can (WEAK R u, WEAK S v, INPUT e : R ≃+* S, getE e.symm) := by
  eff_intro _ _ _ _ _ _ _ _ (e, h)
  eff_split
  · eff_apply h eff_snd
  · eff_apply h eff_fst

@[effect] lemma ringEquiv_trans :
    Can (WEAK R u, WEAK S v, WEAK T w,
      INPUT (e : R ≃+* S) (d : S ≃+* T), getE (e.trans d)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ e d
  eff_split
  · eff_intro x
    eff_change getE (d (e x))
    eff
  · eff_intro x
    eff_change getE (e.symm (d.symm x))
    eff

@[effect] lemma ringEquiv_refl :
    Can (WEAK R u, getE (RingEquiv.refl R)) := by
  eff_intro _ _ _ _
  eff_split <;> (eff_intro (x, h); eff_apply h)

@[effect] lemma ringEquiv_toRingHom :
    Can (ALL (R : Type u) [NonAssocSemiring R] [ERep R]
          (S : Type v) [NonAssocSemiring S] [ERep S],
      INPUT e : R ≃+* S, getE e.toRingHom ∧ₑ getE (e : R →+* S)) := by
  eff_intro _ _ _ _ _ _ (e, h)
  eff_split <;> eff_apply h eff_fst

@[effect] lemma ringEquiv_ofRingHom :
    Can (ALL (R : Type u) [NonAssocSemiring R] [ERep R]
          (S : Type v) [NonAssocSemiring S] [ERep S],
      INPUT (f : R →+* S) (g : S →+* R), ALL h h', getE (RingEquiv.ofRingHom f g h h')) := by
  eff_intro _ _ _ _ _ _ (f, hf) (g, hg) _ _
  eff_split
  · eff_apply hf
  · eff_apply hg

@[effect low] lemma commRingCat_coe :
    Can (ALL (R S : CommRingCat.{u}) [ERep R] [ERep S],
      INPUT f : R ⟶ S, getE (⇑f) ∧ₑ getE f.hom) := by
  eff_intro _ _ _ _ (f, h)
  eff_split <;> eff_apply h

@[effect] lemma commRingCat_id :
    Can (ALL (R : CommRingCat.{u}) [ERep R], getE (𝟙 R)) := by
  eff_intro _ _ (x, h)
  eff_apply h

@[effect] lemma commRingCat_comp :
    Can (ALL (R S T : CommRingCat.{u}) [ERep R] [ERep S] [ERep T],
      INPUT (f : R ⟶ S) (g : S ⟶ T), getE (f ≫ g)) := by
  eff_intro _ _ _ _ _ _ f g x
  eff_change getE (g (f x))
  eff

@[effect] lemma commRingCat_ofHom :
    Can (ALL (R S : Type u) [CommRing R] [CommRing S] [ERep R] [ERep S],
      INPUT f : R →+* S, getE (CommRingCat.ofHom f)) := by
  eff_intro _ _ _ _ _ _ (f, h)
  eff_apply h

@[effect] lemma commRingCat_iso_equiv :
    Can (ALL (R S : CommRingCat.{u}) [ERep R] [ERep S] (e : R ≅ S),
      getE e.hom ⟶ₑ getE e.inv ⟶ₑ getE e.commRingCatIsoToRingEquiv) := by
  eff_intro _ _ _ _ _ h h'
  eff_split
  · eff_apply h
  · eff_apply h'

end OAI.NumberTheory.Transcendence.Effective
