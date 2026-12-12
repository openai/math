module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.Seed
public import OAI.NumberTheory.Transcendence.MumfordTate.E.ExpressionDefs
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel

/-! # Algorithm theorem: supply for all comparison models -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Deep Effective

class AlgorithmA : Prop where
  geometricAlgorithm (pp : PP) [pp.Model] : GeometricAlgorithm pp
  eAlgorithm (pp : PP) [pp.Model] : E.EFromPeriod (Geometric pp)

end OAI.NumberTheory.Transcendence.MumfordTate
