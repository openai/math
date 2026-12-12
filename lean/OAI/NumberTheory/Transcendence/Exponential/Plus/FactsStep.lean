module

public import OAI.NumberTheory.Transcendence.Exponential.Plus.Facts
public import OAI.NumberTheory.Transcendence.MixedTate.TateShort
public import OAI.NumberTheory.Transcendence.MixedTate.Period

/-! # Assembly of plus facts -/

namespace OAI.NumberTheory.Transcendence.Exponential

open MixedTate Modular

public lemma PlusFacts.assemblyStep [Packets] [Consequences] (im : NOneImage)
    (mt : MTTate) (og : OneGeometric) (tg : MTGeo)
    (short : ShortF1) (shortT : TateShort) (joint : JointCurve) :
    PlusFacts :=
  plusFacts im mt og tg short shortT joint

end OAI.NumberTheory.Transcendence.Exponential
