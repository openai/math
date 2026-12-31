module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Regatta
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Finishing
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma.Tempo
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Upgrade
import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HarborProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SpreadProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionProof

import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DictionaryClosed
import OAI.AlgebraicGeometry.Langlands.Berk.CurveClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open AlgebraicGeometry.Langlands

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes}

open Rig
open CFF Wall Berk MGL Gale

private theorem gate
    [HaveLocale] [HaveDictionary] [CurvesAPI] (l : S.Scope p) :
    EscapeAPI l ∧ MastAPI l := by
  have := readingAPI
  have := spreadAPI
  have := harborAPI
  have := matchAPI
  have := motionAPI
  have := ADLV.connectivity
  have := Concrete.activateIntegralLang p.val S.n S.Emb
  refine ⟨?_, ⟨Mast.afloat⟩⟩
  constructor
  intro hs a
  obtain ⟨E, inc, h⟩ := north hs a
  exact full_of_chromatic hs a (fun c => c.gift.plays) inc h

public theorem sailing (l : S.Scope p) : EscapeAPI l ∧ MastAPI l := by
  have : HaveLocale := haveLocale
  have : HaveDictionary := haveDictionary
  have : CurvesAPI := Berk.curvesAPI
  exact gate l

public theorem mastAPI (l : S.Scope p) : MastAPI l := by
  exact (sailing l).2

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
