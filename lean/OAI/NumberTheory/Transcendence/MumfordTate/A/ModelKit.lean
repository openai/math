module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Comparing
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.PPDenom

/-! # Comparison and denominator supply on models -/

public section

namespace OAI.NumberTheory.Transcendence

open Deep

class MumfordTate.ComparingModels : Prop where
  geo (pp : PP) [pp.Model] : pp.RealGeometry
  comparing (pp : PP) [pp.Model] : pp.Comparing

class Effective.PPDenomAll : Prop where
  denom (pp : PP) [pp.Model] : Effective.PPDenom pp

end OAI.NumberTheory.Transcendence
