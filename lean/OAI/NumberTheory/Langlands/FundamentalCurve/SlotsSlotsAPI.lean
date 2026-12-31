module

public import OAI.NumberTheory.Langlands.SlotsSetup
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.SubStage
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Move
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample

/-!
# Slot systems API

Under `h : SlotSetup l s`, use `h.slots` (`h.slotsOn` if restricting wires).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} (W : WireClass R)
variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (l : t.Label G) (s : Sample P G)

variable [R.NeutralTensor] in
/-- Slots over all stages; also the canonical stages for s and translation of slots. -/
structure SlotTheory : Prop where
  /-- Ambient slots. -/
  ambient : l.HasSlots
  /-- Stage slots. -/
  lift {S : HStage R W} : S.realize.CutExact → S.HasSlots l
  /-- Transport slots via a based tensor map. -/
  moves {S T : HStage R W} {m : BasedTMap S.F T.F} {f g} :
    S.HasSlots l → T.HasSlots l →
    S.KernelMove T l m f g → S.Moves T l m f g
  over {S T : HStage R W} {m : BasedTMap S.F T.F} :
    S.HasSlots l → T.HasSlots l →
    S.Over T m → ∀ f, S.Moves T l m f f
  /-- Horizontal subsystem. -/
  subsystem {c : Bool} (hc : c = true → R.FormComplete) {U : R.wires.Sub} :
    (W.stage U c).Valid c → U ≤ s.D.sub →
      (W.stage U c).Horizontal s c
  horiz (c : Bool) (hc : c = true → R.FormComplete) :
    (W.stage s.D.sub c).Horizontal s c
  all (c : Bool) (hc : c = true → R.FormComplete) :
    (W.stage s.D.sub c).AllSlots l
  right {w f} : l.SlotOK w f → ∀ z, l.SlotOK w (f.right z)
  translate (c : Bool) (hc : c = true → R.FormComplete) (z : TimeGroup G) (f) :
    (W.stage s.D.sub c).Moves (W.stage s.D.sub c) l (W.translate s.D c z) f (f.right z)

class SlotsAPI : Prop where
  slots {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {s : Sample P G}
    (h : SlotSetup l s) {W : WireClass R} (ht : W.HasTape t) :
    SlotTheory W l s

variable [T2Space G] [SecondCountableTopology G] [Ambient R] [SlotsAPI]
variable {W l s}

theorem SlotSetup.slotsOn (h : SlotSetup l s) (ht : W.HasTape t) : SlotTheory W l s :=
  SlotsAPI.slots h ht

theorem SlotSetup.slots (h : SlotSetup l s) : SlotTheory .all l s :=
  h.slotsOn h.hasTape

end OAI.NumberTheory.Langlands.FundamentalCurve
