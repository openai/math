module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetMover
public import OAI.NumberTheory.Langlands.FundamentalCurve.API

/-! # Slot jet mover API -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

namespace HStage
variable [R.NeutralTensor] {W : WireClass R} (S T : HStage R W)
-- explicit binder order
structure MoverLaws (S T : HStage R W) (l : t.Label G) (s : Sample P G) : Prop
    extends S.JetLaws T l s where
  mover {w a b} : (T.slots l).GOK w a b → S.HasMover T l s w a b
  map_mover {w w' a b a' b' f} {α : AT (S.jet T l s w a b).c (S.jet T l s w' a' b').c} :
    (T.slots l).GOK w a b → (T.slots l).GOK w' a' b' →
    S.IsJetMap T l s f α → ∀ X Y,
    α.app _ ≫ₐ (S.jetMover T l s w' a' b').app X Y =
      (S.jetMover T l s w a b).app X Y ≫ₐ α.app X ▷ₐ _
end HStage

class SlotMoverAPI : Prop extends SlotJetAPI where
  mover {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {s : Sample P G}
    (h : SlotSetup l s) {W : WireClass R} (hw : W.HasTape t)
    {S T : HStage R W} {c d} (hs : S.Horizontal s c) (ht : T.Valid d) (le : c ≤ d) :
    S.MoverLaws T l s

variable [T2Space G] [SecondCountableTopology G] [Ambient R] [SlotMoverAPI]
variable {l s}

theorem SlotSetup.moverLaws (h : SlotSetup l s) {S T : HStage R} {c d}
    (hs : S.Horizontal s c) (ht : T.Valid d) (le : c ≤ d) :
    S.MoverLaws T l s :=
  SlotMoverAPI.mover h h.hasTape hs ht le

end OAI.NumberTheory.Langlands.FundamentalCurve
