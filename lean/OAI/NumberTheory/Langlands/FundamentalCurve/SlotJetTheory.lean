module

public import OAI.NumberTheory.Langlands.FundamentalCurve.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI
public import OAI.NumberTheory.Langlands.PointInterval
import OAI.NumberTheory.Langlands.FundamentalCurve.MakeJet
import OAI.NumberTheory.Langlands.FundamentalCurve.JetExact
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetLeft
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade

/-! # Putting together the jet theory -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet

theorem slotJetAPI [BasedLifts] [BasedTestAPI] [BasedUniqueAPI] [IntervalAPI]
    [KernelAPI] [ExtendedDegreeAPI] [SlotsAPI] : SlotJetAPI where
  jets := by
    intro R _ P L t G _ _ _ _ _ _ _ _ l s h W hw
    have k := h.slotsOn hw
    have e : SlotEstimates l s := ⟨h.toSetup.extendedDegreeLaws h.full,k.ambient,h,h.covered⟩
    have sec := h.good.sectionLaws
    have jl {S T : HStage R W} {c d} (hs : S.Horizontal s c) (ht : T.Valid d)
        (le : c ≤ d) : S.JetLaws T l s := by
      have := BasedLifts.api c
      have st := k.lift ht.cutExact
      have jet {w a b} (ok) : S.HasJet T l s w a b :=
        e.makeJet sec hw hs ht le st ok
      exact {
        slots := st
        hasJet := jet
        res ok ok' := (jet ok).res (jet ok') e hs st ok ok'
        rad ok hp le := (jet ok).rad (jet (st.valid.toValid.gmono ok le)) e hs st ok hp le
        spectator ok Y := ⟨((jet ok).left e hs st ok Y).choose⟩
      }
    refine ⟨k, e.portJets, jl, ?_, ?_, ?_⟩
    · intro _ _ _ hs ht
      exact (jl hs ht (by simp)).to_exact e hs.generates
    · intro _ _ _ _ _ _ hs hs' ht le le' _ hm _ _ _ ok
      exact ((jl hs ht le).hasJet ok).pre ((jl hs' ht le').hasJet ok)
        hs.generates (k.lift ht.cutExact) ok hm
    · intro _ _ _ _ _ _ hs ht ht' le le' _ hr ha _ _ _ _ _ ok ok' ma mb
      exact ((jl hs ht le).hasJet ok).post ((jl hs ht' le').hasJet ok') e sec hs
        ⟨k.lift ht.cutExact, k.lift ht'.cutExact, k.ambient,hw⟩ ok ok' hr ha ma mb

end OAI.NumberTheory.Langlands.FundamentalCurve
