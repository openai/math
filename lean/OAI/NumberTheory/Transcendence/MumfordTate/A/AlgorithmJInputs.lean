module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AlgorithmA
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Geometric

/-! # Additional algorithmic inputs to adelic theorem -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Deep

class AlgorithmJInputs : Prop where
  inputs (pp : PP) [pp.Model] : J.GeometricInput (Geometric pp)

end OAI.NumberTheory.Transcendence.MumfordTate
