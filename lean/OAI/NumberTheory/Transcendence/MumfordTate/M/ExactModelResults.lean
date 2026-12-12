module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactBoundSpec
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel

/-!
# Measurement targets on comparison models
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open Deep

class ModelResults : Prop where
  result (pp : PP) [pp.Model] : Result pp
  boundedResult (pp : PP) [pp.Model] : BoundedResult pp

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
