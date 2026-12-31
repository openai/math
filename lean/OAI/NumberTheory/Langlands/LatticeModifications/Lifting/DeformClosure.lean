module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformationAPI.DeformAPI
public import OAI.NumberTheory.Langlands.LawEnvelope
public import OAI.NumberTheory.Langlands.Law.Port
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformTheorem
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.PureProof

/-! Conditional closure for consumption with upstream APIs. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

public theorem deformationAPI [Law.PortCriterion] [Law.EnvelopeAPI] : DeformationAPI := by
  have : PureAPI := pureAPI
  exact proveDeformation

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
