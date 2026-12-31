module

public import OAI.NumberTheory.Langlands.Jensen.Expression
import OAI.NumberTheory.Langlands.GenericClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.Rack.Law

/-! # Availability of the infrastructure classes in the expression theorem -/

namespace OAI.NumberTheory.Langlands.Jensen

universe u v

public theorem expressionInfrastructure :
    Nonempty GenericKit.{u} ∧ LMS.CompletionTheory.{u} ∧
    Rack.NatTransferWorks.{u,v} ∧ Rack.TransferAPI.{u,v} :=
  ⟨⟨GenericKit.proved⟩, LMS.completionTheory, Rack.natTransferWorks, Rack.transferAPI⟩

end OAI.NumberTheory.Langlands.Jensen
