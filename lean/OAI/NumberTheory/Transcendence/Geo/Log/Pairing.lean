module

public import OAI.NumberTheory.Transcendence.Geo.Log.TheoryPairing
public import OAI.NumberTheory.Transcendence.Geo.Log.Constants
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAction

/-!
# Naïve and holomorphic de Rham cup products
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence

namespace DiffSpace

variable {A B : DiffSpace} {K : Type} [CommRing K]

section

attribute [local irreducible]
  CxSh.sectionCx CxSh.Arrow.onSection CxSh.Pairing.onSection
  CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.intoRsections CxSh.Pairing.onCochains

def sectionOne (A : DiffSpace) : (sections.obj A).E 0 :=
  A.cdga.one

def one (A : DiffSpace) : (derived.obj A).E 0 :=
  (into.obj A).f 0 (sectionOne A)

lemma map_sectionOne (f : A ⟶ B) :
    (sections.map f).f 0 (sectionOne B) = sectionOne A :=
  f.forms.cx_one

lemma sectionCup_dga (A : DiffSpace) :
    (sectionCup.obj A).DGA (sectionOne A) :=
  A.cdga.cup_DGA.global

lemma cup_dga (A : DiffSpace) : (cup.obj A).DGA (one A) :=
  A.cdga.cup_DGA.rg

lemma Scalar.cup_augment (s : A.Scalar K) :
    (CxSh.Pairing.const A.site (Cx.single.mul K)).rg.Maps
      (cup.obj A) s.augment s.augment s.augment :=
  s.constMap.single_cup.rg

end

lemma Scalar.singleSection_one (s : A.Scalar K) :
    s.singleSection.f 0 (Cx.single.mk 0 1) = sectionOne A :=
  CxSh.section_ext fun p _ => s.constMap.single_app_one p

lemma Scalar.cup_singleSection (s : A.Scalar K) :
    (Cx.single.mul K).Maps (sectionCup.obj A)
      s.singleSection s.singleSection s.singleSection :=
  s.constMap.single_cup.arrow.global.comp
    (show (Cx.single.mul K).Maps (CxSh.Pairing.const _ _).global
      (Betti.coeffSection _ _) (Betti.coeffSection _ _) (Betti.coeffSection _ _) from
      fun _ _ _ _ _ _ => rfl)

end DiffSpace

open DiffSpace
attribute [local irreducible]
  sections derived into cup sectionCup sectionOne
  Scalar.singleSection Scalar.augment
attribute [local irreducible]
  CxSh.sectionCx CxSh.Arrow.onSection CxSh.Pairing.onSection
  CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.intoRsections CxSh.Pairing.onCochains

namespace DiffSpace

variable {A B : DiffSpace} {K : Type} [CommRing K]

lemma map_one_obj (f : A ⟶ B) :
    (derived.map f).f 0 (one B) = one A := by
  change ((derived.map f).comp (into.app B)).f 0 (sectionOne B) = _
  rw [into.naturality, Cx.Hom.comp_f, AddMonoidHom.comp_apply, map_sectionOne]
  rfl

lemma Scalar.unit_one (s : A.Scalar K) :
    s.unit.f 0 (Cx.single.mk 0 1) = one A :=
  congrArg ((into.obj A).f 0) s.singleSection_one

lemma Scalar.cup_unit (s : A.Scalar K) :
    (Cx.single.mul K).Maps (cup.obj A) s.unit s.unit s.unit :=
  (cup_into A).comp s.cup_singleSection

lemma Scalars.cup_augment {J : Type*} [Category* J] {X : J ⥤ DiffSpace}
    (s : Scalars X K) :
    (Coeffs.Pairing.const (sites X) (Cx.single.mul K)).rg.Maps
      (cup.eval X) s.augment s.augment s.augment :=
  fun i => (s.app i.unop).cup_augment

end DiffSpace

open Analytic AlgebraicGeometry

attribute [local irreducible]
  one Scalar.unit
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar Geo.compareMap

namespace Geo

variable {K L : Type} [CommRing K] [CommRing L]

section

variable {P Q R P' Q' R' : Theory}

def naivePairing (p : TheoryPairing P Q R) (K : Type) [CommRing K] :
    Cx.PairingF (naive P K) (naive Q K) (naive R K) :=
  p.eval (naiveSpaces K)

lemma naivePairing_bilinear (p : TheoryPairing P Q R) (K : Type) [CommRing K] :
    (naivePairing p K).Bilinear K :=
  p.eval_bilinear (naiveScalars K)

lemma naivePairing_base (p : TheoryPairing P Q R) (f : K →+* L) :
    (naivePairing p K).Maps
      ((naivePairing p L).whisker (SFT.baseChangeFunctor (Sp.map f)).op)
      (naiveBase P f) (naiveBase Q f) (naiveBase R f) :=
  p.eval_nat (naiveSpacesBase f)

def plottedPairing (p : TheoryPairing P Q R) (σ : K →+* ℂ) :
    Cx.PairingF (plotted P σ) (plotted Q σ) (plotted R σ) :=
  p.eval (holSpaces σ)

variable (p : TheoryPairing P Q R) (σ : K →+* ℂ)

lemma plottedPairing_bilinear :
    (plottedPairing p σ).Bilinear ℂ :=
  p.eval_bilinear (holScalars σ)

lemma plottedPairing_base (τ : L →+* ℂ) (f : K →+* L) (h : τ.comp f = σ) :
    (plottedPairing p σ).Maps
      ((plottedPairing p τ).whisker (SFT.baseChangeFunctor (Sp.map f)).op)
      (plottedBase P σ τ f h) (plottedBase Q σ τ f h) (plottedBase R σ τ f h) :=
  p.eval_nat (holSpacesBase σ τ f h)

lemma plottedPairing_compare :
    (naivePairing p K).Maps (plottedPairing p σ)
      (comparePlotted P σ) (comparePlotted Q σ) (comparePlotted R σ) :=
  p.eval_nat (compareSpaces σ)

variable {p} {q : TheoryPairing P' Q' R'}
  {a : TheoryMap P P'} {b : TheoryMap Q Q'} {c : TheoryMap R R'}

lemma naivePairing_map (h : p.Maps q a b c) (K : Type) [CommRing K] :
    (naivePairing p K).Maps (naivePairing q K)
      (naiveMap a K) (naiveMap b K) (naiveMap c K) :=
  h.eval (naiveSpaces K)

lemma plottedPairing_map (h : p.Maps q a b c) (σ : K →+* ℂ) :
    (plottedPairing p σ).Maps (plottedPairing q σ)
      (plottedMap a σ) (plottedMap b σ) (plottedMap c σ) :=
  h.eval (holSpaces σ)

end

abbrev Ncup (K : Type) [CommRing K] :
    Cx.PairingF (N K) (N K) (N K) :=
  naivePairing cup K

lemma Ncup_bilinear (K : Type) [CommRing K] : (Ncup K).Bilinear K :=
  naivePairing_bilinear cup K

lemma Ncup_base (f : K →+* L) :
    (Ncup K).Maps ((Ncup L).whisker (SFT.baseChangeFunctor (Sp.map f)).op)
      (Nbase f) (Nbase f) (Nbase f) :=
  naivePairing_base cup f

abbrev NΓcup (K : Type) [CommRing K] :
    Cx.PairingF (NΓ K) (NΓ K) (NΓ K) :=
  naivePairing sectionCup K

lemma NΓcup_bilinear (K : Type) [CommRing K] : (NΓcup K).Bilinear K :=
  naivePairing_bilinear sectionCup K

lemma NΓcup_base (f : K →+* L) :
    (NΓcup K).Maps ((NΓcup L).whisker (SFT.baseChangeFunctor (Sp.map f)).op)
      (NΓbase f) (NΓbase f) (NΓbase f) :=
  naivePairing_base sectionCup f

lemma Ncup_dga (X : SchFT K) :
    ((Ncup K).app (op X)).DGA ((Nunit X).f 0 (Cx.single.mk 0 1)) := by
  rw [Nunit, Scalar.unit_one]
  exact cup_dga ((naiveSpaces K).obj X)

lemma Ncup_into (K : Type) [CommRing K] :
    (NΓcup K).Maps (Ncup K) (Ninto K) (Ninto K) (Ninto K) :=
  naivePairing_map cup_into K

lemma Ncup_unit (X : SchFT K) :
    (Cx.single.mul K).Maps ((Ncup K).app (op X)) (Nunit X) (Nunit X) (Nunit X) :=
  ((naiveScalars K).app X).cup_unit

variable (σ : K →+* ℂ)

abbrev HolCup : Cx.PairingF (Hol σ) (Hol σ) (Hol σ) := plottedPairing cup σ

lemma HolCup_bilinear : (HolCup σ).Bilinear ℂ :=
  plottedPairing_bilinear cup σ

lemma HolCup_base (τ : L →+* ℂ) (f : K →+* L) (h : τ.comp f = σ) :
    (HolCup σ).Maps ((HolCup τ).whisker (SFT.baseChangeFunctor (Sp.map f)).op)
      (HolBase σ τ f h) (HolBase σ τ f h) (HolBase σ τ f h) :=
  plottedPairing_base cup σ τ f h

lemma HolCup_NtoHol :
    (Ncup K).Maps (HolCup σ) (NtoHol σ) (NtoHol σ) (NtoHol σ) :=
  plottedPairing_compare cup σ

end Geo
end OAI.NumberTheory.Transcendence
