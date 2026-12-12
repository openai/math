module

public import OAI.NumberTheory.Transcendence.Geo.Log.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Log.LogHol

/-!
# Pairings on log theories
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Analytic DiffSpace
attribute [local irreducible]
  derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar Geo.compareMap
  SnPair.holSpace SnPair.Hom.holMap SnPair.holScalar
  SnPair.holCompare SnPair.holJ SnPair.holForget
attribute [local irreducible] cup sectionCup

variable {P Q R P' Q' R' : Theory}
variable {a : TheoryMap P P'} {b : TheoryMap Q Q'} {c : TheoryMap R R'}
variable {K L : Type} [CommRing K] [CommRing L]

namespace LogFam

variable {S T : LogSch} {u : S ⟶ T}
variable {J I : Type*} [Category* J] [Category* I]
variable {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T}
variable (p : TheoryPairing P Q R)

def evalPairing (X : J ⥤ LogFam S) :
    Cx.PairingF (eval P X) (eval Q X) (eval R X) :=
  p.eval (spaces X)

lemma evalPairing_bilinear (X : J ⥤ LogFam S) (α : K →+* S.X.𝒪.Sections) :
    letI := evalScalar P X α
    letI := evalScalar Q X α
    letI := evalScalar R X α
    (evalPairing p X).Bilinear K :=
  p.eval_bilinear (spaceScalars X α)

lemma evalPairing_pre (X : J ⥤ LogFam S) (G : I ⥤ J) :
    evalPairing p (G ⋙ X) = (evalPairing p X).whisker G.op := rfl

lemma DMap.eval_maps (f : DMap X Y u) :
    (evalPairing p Y).Maps (evalPairing p X) (f.eval P) (f.eval Q) (f.eval R) :=
  p.eval_nat f.spacesMap

variable {p} {q : TheoryPairing P' Q' R'}

lemma evalPairing_map (h : p.Maps q a b c) (X : J ⥤ LogFam S) :
    (evalPairing p X).Maps (evalPairing q X)
      (evalMap a X) (evalMap b X) (evalMap c X) :=
  h.eval (spaces X)

abbrev drCup (X : J ⥤ LogFam S) : Cx.PairingF (DR X) (DR X) (DR X) :=
  evalPairing cup X

lemma drCup_bilinear (X : J ⥤ LogFam S) (α : K →+* S.X.𝒪.Sections) :
    letI := drScalar X α
    (drCup X).Bilinear K :=
  evalPairing_bilinear cup X α

lemma DMap.dr_cup (f : DMap X Y u) :
    (drCup Y).Maps (drCup X) f.dr f.dr f.dr :=
  f.eval_maps cup

end LogFam

namespace Geo

open LogFam

variable (p : TheoryPairing P Q R)

def logsPairing (K : Type) [CommRing K] :
    Cx.PairingF (logs P K) (logs Q K) (logs R K) :=
  evalPairing p (SnPair.log (Sp K))

lemma logsPairing_bilinear (K : Type) [CommRing K] : (logsPairing p K).Bilinear K :=
  evalPairing_bilinear p (SnPair.log (Sp K)) (LogSch.spScalars K)

lemma logsPairing_base (f : K →+* L) :
    (logsPairing p K).Maps
      ((logsPairing p L).whisker (SnPair.baseChangeFunctor (Sp.map f)).op)
      (logsBase P f) (logsBase Q f) (logsBase R f) :=
  (SnPair.logBase (Sp.map f)).eval_maps p

lemma logsPairing_open (K : Type) [CommRing K] :
    (logsPairing p K).Maps
      ((naivePairing p K).whisker (SnPair.openF (Sp K)).op)
      (logsOpen P K) (logsOpen Q K) (logsOpen R K) :=
  (DMap.ofHom (SnPair.logJNat (Sp K))).eval_maps p

lemma logsPairing_bar (K : Type) [CommRing K] :
    ((naivePairing p K).whisker (SnPair.barF (Sp K)).op).Maps
      (logsPairing p K) (logsBar P K) (logsBar Q K) (logsBar R K) :=
  (DMap.ofHom (SnPair.logForgetNat (Sp K))).eval_maps p

variable (σ : K →+* ℂ)

def logHolPairing : Cx.PairingF (logHol P σ) (logHol Q σ) (logHol R σ) :=
  p.eval (logHolSpaces σ)

lemma logHolPairing_bilinear : (logHolPairing p σ).Bilinear ℂ :=
  p.eval_bilinear (logHolScalars σ)

lemma logHolPairing_compare :
    (logsPairing p K).Maps (logHolPairing p σ)
      (logsToHol P σ) (logsToHol Q σ) (logsToHol R σ) :=
  p.eval_nat (compareLogSpaces σ)

lemma logHolPairing_open :
    (logHolPairing p σ).Maps
      ((plottedPairing p σ).whisker (SnPair.openF (Sp K)).op)
      (logHolOpen P σ) (logHolOpen Q σ) (logHolOpen R σ) :=
  p.eval_nat (spacesOpenHol σ)

lemma logHolPairing_bar :
    ((plottedPairing p σ).whisker (SnPair.barF (Sp K)).op).Maps
      (logHolPairing p σ)
      (logHolBar P σ) (logHolBar Q σ) (logHolBar R σ) :=
  p.eval_nat (spacesBarHol σ)

variable {p} {q : TheoryPairing P' Q' R'}

lemma logsPairing_map (h : p.Maps q a b c) (K : Type) [CommRing K] :
    (logsPairing p K).Maps (logsPairing q K)
      (logsMap a K) (logsMap b K) (logsMap c K) :=
  evalPairing_map h (SnPair.log (Sp K))

lemma logHolPairing_map (h : p.Maps q a b c) (σ : K →+* ℂ) :
    (logHolPairing p σ).Maps (logHolPairing q σ)
      (logHolMap a σ) (logHolMap b σ) (logHolMap c σ) :=
  h.eval (logHolSpaces σ)

abbrev LogCup (K : Type) [CommRing K] :
    Cx.PairingF (Log K) (Log K) (Log K) :=
  logsPairing cup K

abbrev LogΓCup (K : Type) [CommRing K] :
    Cx.PairingF (LogΓ K) (LogΓ K) (LogΓ K) :=
  logsPairing sectionCup K

abbrev LogHolCup : Cx.PairingF (LogHol σ) (LogHol σ) (LogHol σ) :=
  logHolPairing cup σ

lemma LogCup_open (K : Type) [CommRing K] :
    (LogCup K).Maps ((Ncup K).whisker (SnPair.openF (Sp K)).op)
      (LogOpen K) (LogOpen K) (LogOpen K) :=
  logsPairing_open cup K

lemma LogCup_into (K : Type) [CommRing K] :
    (LogΓCup K).Maps (LogCup K) (Loginto K) (Loginto K) (Loginto K) :=
  logsPairing_map cup_into K

end Geo
end OAI.NumberTheory.Transcendence
