module

public import OAI.NumberTheory.Transcendence.Geo.Log.LogHol
public import OAI.NumberTheory.Transcendence.Geo.Log.WeightSh
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormOfHol
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Weight
public import OAI.NumberTheory.Transcendence.Geo.Topos.Rpush

/-!
# Purity input on logarithmic complexes

For a good pair, use the open immersion of the interior into the
compactification. We have:
* the holomorphic logarithmic complex of sheaves on the latter,
  with its weight filtration;
* a comparison arrow to derived pushforward of the smooth complex
  from the interior; this target carries the conjugation.

The comparison is a quasi-isomorphism, as is the induced arrow on global
derived sections to the holomorphic complex on the interior.
The cohomological grading induced by weight satisfies an opposedness
property. This particular formulation (see `Kahler.Weight`) suffices
for use via mixed Hodge complexes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Form AlgebraicGeometry

namespace LogOpen

variable {S : Scheme.{0}} (X : SnPair S) (s : S.pt ℂ)

abbrev weight := (X.holSpace s).diff.weight

abbrev hol : (X.holSpace s).cdga.cx.Arrow (holDiff (X.U.pt s)).cdga.cx :=
  (X.holJ s).forms.cx

abbrev geom := (hol X s).base

abbrev into : (X.holSpace s).cdga.cx.Arrow (sh (X.U.pt s)).cx :=
  (shOfHol _).cx.comp (hol X s)

abbrev compare := (geom X s).Radjoint (into X s) (Geom.comp_id _)

abbrev conj :=
  (shBar (X := X.U.pt s)).cxHom.Rpush (geom X s)

abbrev Opposed : Prop :=
  CxSh.Log.Opposed (weight X s) (compare X s) (conj X s)

end LogOpen

class LogPurity : Prop where
  opposed {K : Type} [Field K] (X : SNC K) (s : (Sp K).pt ℂ) :
    LogOpen.Opposed X s
  qiso {K : Type} [Field K] (s : K →+* ℂ) : (Geo.LogHolOpen s).Qiso

end OAI.NumberTheory.Transcendence.Analytic
