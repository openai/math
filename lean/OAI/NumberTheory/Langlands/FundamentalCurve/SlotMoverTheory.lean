module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MoverAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetLeft
import OAI.NumberTheory.Langlands.FundamentalCurve.MoverTest.MoverCoh

/-!
# Putting together the mover theory
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

namespace HStage

open MoverTest

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}
variable {s : Sample P G} {w : ℝ} {a b : Profile G}

private def HasJet.baseTest (j : S.HasJet T l s w a b) :
    BaseIso S.F T.F (S.jet T l s w a b) ((T.slots l).grade w a b).obj where
  app := S.jetBase T l s w a b
  iso := j.baseIso
  nat g := (S.jetComp T l s w a b).natural g

private theorem HasJet.starts (j : S.HasJet T l s w a b)
    (h : S.HasMover T l s w a b) :
    Starts j.baseTest (S.jetMover T l s w a b) where
  iso := h.valid.iso
  nat f Y := by
    have eq := h.valid.natural f (aid Y)
    rw [S.F.map_aid, T.F.map_aid] at eq
    exact eq
  base X Y := by
    simp only [BaseIso.pair, BaseIso.word, Mor.seq_assoc]
    exact h.valid.base X Y

private theorem JetLaws.moverLaws [BasedUniqueAPI] (jl : S.JetLaws T l s)
    (e : SlotEstimates l s) {c} (hs : S.Horizontal s c) : S.MoverLaws T l s := by
  have mover {w a b} (ok : (T.slots l).GOK w a b) : S.HasMover T l s w a b := by
    have j := jl.hasJet ok
    obtain ⟨v,hv⟩ := of_left j.baseTest (j.left e hs jl.slots ok)
    refine ⟨v, hv.coh hs.generates, fun X Y => ?_⟩
    have h := hv.base X Y
    simp only [BaseIso.pair, BaseIso.word, Mor.seq_assoc] at h
    exact h
  refine ⟨jl,mover,?_⟩
  intro w w' a b a' b' f α ok ok' h
  exact ((jl.hasJet ok).starts (mover ok)).map hs.generates
    ((jl.hasJet ok').starts (mover ok')) α f h

end HStage

public theorem slotMoverAPI [BasedUniqueAPI] [ExtendedDegreeAPI] [SlotJetAPI] : SlotMoverAPI where
  mover := by
    intro R _ P L t G _ _ _ _ _ _ _ _ l s h W hw S T c d hs ht le
    have k := h.slotJetsOn hw
    exact (k.jet hs ht le).moverLaws ⟨h.toSetup.extendedDegreeLaws h.full,k.ambient,h,h.covered⟩ hs

end OAI.NumberTheory.Langlands.FundamentalCurve
