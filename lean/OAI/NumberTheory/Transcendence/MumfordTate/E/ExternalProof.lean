module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.AlgorithmTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.E.ExternalTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeometricTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecConversion
import OAI.NumberTheory.Transcendence.MumfordTate.E.External

/-! # External E assembly -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Effective.Codec

public theorem ExternalTheorem.assemblyStep [Conversion]
    (e : AlgorithmTheorem) (a : GeometricAlgorithmTheorem) :
    ExternalTheorem :=
  letI := a.1
  Algorithm.external _ e (Conversion.externalA _ a.2).input

end OAI.NumberTheory.Transcendence.MumfordTate.E
