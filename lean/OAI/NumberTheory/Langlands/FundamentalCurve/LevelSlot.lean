module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
public import OAI.NumberTheory.Langlands.LevelStage
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.Crown

/-!
# Availability of slots across levels

A slot from some quotient level can serve as jet slot at the higher
level with target at the lower. Here only availability; the height
transform will come separately.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PacketMap

open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {r : ℝ} {t : Tape P r}

variable {G H : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [IsTopologicalGroup H] [CompactSpace H]

variable {π : H →ₜ* G} {l : t.Label G} {l' : t.Label H}
  {f : Profile G} {w : ℝ}

theorem map_slotOK (h : PacketMap π l l') (hf : l.SlotOK w f) :
    l'.SlotOK w (f.pull π) where
  toFirm := h.firm hf.toFirm
  fits := by
    rw [f.mass_pull _ h.surjective]
    exact hf.fits.imp_right (fun ⟨B,b⟩ => ⟨B, fun z => b (TimeGroup.map π z)⟩)

variable [R.NeutralTensor] {W : WireClass R} {S : HStage R W}

/-- Slot descends at target. -/
theorem map_stage_slotOK (h : PacketMap π l l') (hf : S.SlotOK l w f) :
    S.SlotOK l' w (f.pull π) where
  toSlotOK := h.map_slotOK hf.toSlotOK
  scope := by
    intro u _ hu a
    rw [f.mass_pull _ h.surjective] at hu
    rw [h.kernel]
    exact hf.scope u {hf.toSlotOK with fits := Or.inl hu} hu a

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PacketMap

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith

variable [JetLevelAPI]
  {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]

namespace Level.IsTape

variable {L : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label L.K}

theorem forSlots (h : L.IsTape l) : SlotSetup l L.sample :=
  ⟨h.jetSetup,h.full,h.crown⟩

variable [Ambient B.R] [LevelSampleAPI] [SlotsAPI]

theorem horizontal (h : L.IsTape l) (c : Bool) (hc : c = true → B.R.FormComplete) :
    (L.stage c).Horizontal L.sample c := by
  have g := h.forSlots.slots.horiz c hc
  rw [L.sample_D] at g
  exact g

theorem allSlots (h : L.IsTape l) (c : Bool) (hc : c = true → B.R.FormComplete) :
    (L.stage c).AllSlots l := by
  have g := h.forSlots.slots.all c hc
  rw [L.sample_D] at g
  exact g

end Level.IsTape

open Level

namespace Atlas

variable (A : T.Atlas) [A.Valid]

theorem forSlots (L : T.Level) : SlotSetup (A.proj L) L.sample :=
  (A.proj_isTape L).forSlots

variable [Ambient B.R] [LevelSampleAPI] [SlotsAPI]

include A in
theorem horizontal (L : T.Level) (c : Bool) (hc : c = true → B.R.FormComplete) :
    (L.stage c).Horizontal L.sample c :=
  (A.proj_isTape L).horizontal c hc

theorem slot_pull {L M : T.Level} (h : L ≤ M) {w : ℝ} {f : Profile L.K}
    (hf : (A.proj L).SlotOK w f) (c : Bool) (hc : c = true → B.R.FormComplete) :
    (L.stage c).SlotOK (A.proj M) w (f.pull (projOfLE h)) :=
  (A.jetMap h).map_stage_slotOK ((A.proj_isTape L).allSlots c hc |>.ok hf)

end Atlas

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
