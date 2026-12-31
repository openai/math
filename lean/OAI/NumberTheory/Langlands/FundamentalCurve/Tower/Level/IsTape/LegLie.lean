module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Lie
public import OAI.NumberTheory.Langlands.SlotWitness
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.BraidPrep
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI

import OAI.LieTheory.Langlands.SmoothBasic
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.Profile.GroupRoof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-!
# Lie stage inputs to the depth argument
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

open ArithmeticIntersections

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {q : LieQuotient T.K} {r} {t : Tape B.P r} {l : t.Label q.G}
    (h : (Level.lie q).IsTape l)

include h

theorem prep_braid [BraidPrepTheory] : l.BraidPrep := braidPrep h.speaks

private theorem fills [BraidPrepTheory] : Profile.FillsRoofs l.FillTest := by
  intro K hK
  obtain ⟨a,p⟩ := Profile.fillsRoofs_groupTest hK
  exact ⟨a, { p with good := fun n =>
    ⟨(h.prep_braid.smooth (p.good n)).regular, (p.good n).smooth.continuous⟩ }⟩

variable [SecondCountableTopology T.K] [JetLevelAPI]

theorem contact_slots : SlotSetup l (T.motion q).sample :=
  SlotSetup.ofFirm h.jetSetup h.full (by intro f; exact h.firm)

variable [B.R.Ambient] [SlotsAPI]

local notation "U" => Level.lie q
local notation "S" => Level.stage (Level.lie q) false

theorem contact_depth_inputs : l.DepthInputs where
  slots := h.contact_slots.slots.ambient
  ok ha := ⟨h.firm ha.good.regular, Or.inl ha.wide⟩
  rational {_ A} ha := ha.good.regular.kernel_rat h.label h.tape (A.mass_nonneg.trans ha.wide.le)

theorem contact_slot_ok {w A} (ha : l.BroadOK w A) :
    ((S).slots l).OK w A :=
  (h.contact_slots.slots.all false (by simp)).ok (h.contact_depth_inputs.ok ha)

theorem record_clash [HaveSpectrum] [LevelSourceAPI] {w A E}
    (ha : l.BroadOK w A) (he : l.BroadOK w E)
    (n : WireClass.all.OK (t.T w)) :
    (U).Records l w A E (((S).eval l w A n).clash ((S).eval l w E n)) := by
  have slots := h.contact_slots.slots
  have d := h.contact_depth_inputs
  have hs : (S).HasSlots l := slots.lift (slots.horiz false (by simp)).cutExact
  have hw := A.mass_nonneg.trans ha.wide.le
  refine ⟨hs.record_clash d.slots (h.contact_slot_ok ha) (h.contact_slot_ok he)
    (d.rational ha) (d.rational he) n hw, fun x => ?_⟩
  unfold tanOverlap
  rw [tanKernel_eq_wsp (h := h.tape.neutral hw), tanKernel_eq_wsp (h := h.tape.neutral hw)]
  exact (U).structured.toWspLaws.slot_touch x d.slots hs n hw
    (h.contact_slot_ok ha) (h.contact_slot_ok he)
    (h.mem_kernel hw A) (h.mem_kernel hw E) (d.rational ha) (d.rational he)

theorem lie_depth_inputs [HaveSpectrum] [LevelSourceAPI] [BraidPrepTheory] :
    (U).DepthInputs l where
  toDepthInputs := h.contact_depth_inputs
  zero := h.prep_braid.zero
  fills := h.fills
  records {_ A _} ha he := ⟨_, h.record_clash ha he (h.tape.neutral (A.mass_nonneg.trans ha.wide.le))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
