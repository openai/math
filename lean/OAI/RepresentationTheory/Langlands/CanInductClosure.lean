module

public import OAI.NumberTheory.Langlands.ArchIndRegular
import OAI.NumberTheory.Langlands.IndSpec.Regular.Normalization
import OAI.NumberTheory.Langlands.IndSpec.CompactProof
import OAI.NumberTheory.Langlands.IndSpec.SmoothProof
import OAI.LieTheory.Langlands.FiniteDMClosure

namespace OAI.RepresentationTheory.Langlands

open LieTheory.Langlands NumberTheory.Langlands

/-- Smooth induction theorem. -/
public theorem canInduct : CanInduct where
  sound d := by
    let := finiteDM.{0}
    let := d.toGeometry.compactSound d.hasShift
    exact IndSpec.sound_of_regular d

end OAI.RepresentationTheory.Langlands
