module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.ExternalTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecConversion
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeometricTheorem

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.A

open Deep Effective.Codec

theorem ExternalTheorem.assemblyStep [Conversion]
    (h : GeometricAlgorithmTheorem) : ExternalTheorem :=
  Conversion.externalA comparisonPP h.2

end OAI.NumberTheory.Transcendence.MumfordTate.A
