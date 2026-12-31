module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Emitter
import OAI.NumberTheory.Langlands.GaloisReciprocity.Emitter.Radiation
import OAI.NumberTheory.Langlands.GaloisReciprocity.CouponClosure
import OAI.NumberTheory.Langlands.BlochKato.Motif.PricingClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.SectionClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.InvoiceClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.StageClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.Port.PortObserveClosure

/-!
Closure: lamp prices (via coupon, withdrawal, invoice, lantern and emits).
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections Packet BlochKato

open scoped Section.Closed

attribute [local instance]
  Section.Fam.SweepAPI.proved stabilizeAPI replicaAPI Kit.invoiceAPI
  Kit.stageValueAPI Motif.pricing stabilization divisorTheory Port.observe coupon

theorem emitter : Emitter := by
  exact Emitter.radiation

end OAI.NumberTheory.Langlands.GaloisReciprocity
