module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Seed

/-!
# Conversion statement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

/-- Conversion of geometric algorithm to eager codes. -/
class Conversion : Prop where
  externalA (pp : Deep.PP) (g : GeometricAlgorithm pp) : ExternalA pp

end OAI.NumberTheory.Transcendence.Effective.Codec
