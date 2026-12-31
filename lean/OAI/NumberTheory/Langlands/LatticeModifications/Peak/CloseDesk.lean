module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Audit
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Mail

import OAI.NumberTheory.Langlands.LatticeModifications.Peak.AuditProof
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.MailProof
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookProofClosure
import OAI.NumberTheory.Langlands.Price.PostTransfer
import OAI.NumberTheory.Langlands.Price.DeformationClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Price.InitialProof

/-! Mail and audit closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak

attribute [local instance]
  Lab.bookLaw
  Price.postage_assembly
  Price.deformation_closed
  Price.initialAPI_closed
  BUP.law_closed

public theorem AuditLaw.proved : AuditLaw := by
  exact audit_assembly

public theorem MailLaw.proved : MailLaw := by
  exact mail_proof

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
