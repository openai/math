module

public import OAI.NumberTheory.Langlands.FBLMSCell
public import OAI.NumberTheory.Langlands.Velocity

/-! Rays in FB's local system as a function of their generic flags. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Row

open CategoryTheory.Langlands
open Filter Topology
universe u
variable [GenericKit.{u}] [VelocityKit.{u}] [LMS.CompletionTheory.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable (A : Row (FB C))

def flare (s : Score2 (Sb (gen C A.obj))) (t : ℝ) : FB.system C A :=
  A.asCellOrder.symm (((LForm.base _).velocity s).ray 0 t)

end OAI.NumberTheory.Langlands.Row
