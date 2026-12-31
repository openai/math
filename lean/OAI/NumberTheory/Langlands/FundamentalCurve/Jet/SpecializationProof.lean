module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JetDegreeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotLaws.TapeLoss
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.RadTransferProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Launch.SpecCross

/-!
# Conditional proofs from upstream interfaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac



variable [∀ R : Arith, Bundle.HaveQLoss R] [∀ R : Arith, TotalKit R] [KernelAPI]

theorem degreeAPI [GenericAPI] [SlotAPI] [TiltAPI] [JetDegreeAPI] : DegreeAPI where
  degreeLaws h f := (h.docket f ((h.slotLaws f).radLoss h.tape h.label)).degree

theorem specializationAPI [DegreeAPI] : SpecializationAPI where
  specializationLaws h f :=
    Launch.specialization {
      toDegreeLaws := h.degreeLaws f
      setup := h
      sec := h.good.sectionLaws
      radwin := fun port =>
        h.packetLaws.radWindow ((h.slotLaws f).radLoss h.tape h.label port)
    }

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
