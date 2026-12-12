module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecSpec
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-!
# Geometric algorithm, eagerly coded

Companion statement to `GeometricAlgorithmTheorem`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.A

open Deep Effective.Codec

def ExternalTheorem : Prop := ExternalA comparisonPP

end OAI.NumberTheory.Transcendence.MumfordTate.A
