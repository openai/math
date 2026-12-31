module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.FundamentalCurve.AmbientConstruction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Setup.RightProfile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SharpLoss
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotLaws.TapeLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
import OAI.NumberTheory.Langlands.Profile.Translate

/-! # Putting together the slot theory -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

variable {l s}

private theorem shift_right (B : Box L) (z : TimeGroup G) :
    B.profile.right z = (B.shift z.1.toAdd).profile := by
  apply Profile.ext
  intro x
  rw [Profile.right_apply]
  simp [Box.profile, Box.bar, Box.shift, FBand.shift, Profile.coe_bar,
    Set.indicator, TimeGroup.mem_rect, ← sub_eq_add_neg, lt_sub_iff_add_lt]

private theorem slot_right [Ambient R] [T2Space G] [SecondCountableTopology G]
    [KernelAPI] (h : SlotSetup l s) {w f} (ok : l.SlotOK w f) (z) :
    l.SlotOK w (f.right z) where
  toFirm := h.toSetup.firm_right z ok.toFirm
  fits := by
    rcases ok.fits with hw | ⟨B,hB⟩
    · left; simpa using hw
    · right
      exact ⟨_, (Profile.right_mono z hB).trans_eq (shift_right B z)⟩

attribute [local instance] Bundle.haveQLoss TotalKit.proved

private theorem ambient [Ambient R] (h : SlotSetup l s) (k : SlotLaws l) : l.HasSlots := by
  obtain ⟨Q⟩ := portQuots h.tape k
  obtain ⟨A⟩ := Q.arrows h.tape k
  refine ⟨_, A.valid h.tape h.label k ?_⟩
  intro p u w f hp ok le
  obtain ⟨I,hi⟩ := ok.port
  have x := Q.proj ok hi
  have y := Q.proj (ok.up le) (hi.up le)
  have e := A.pi_rad hp ok le hi
  refine (k.radLoss h.tape h.label I ok.toFirm hi hp le).sharp
    x.epic y.epic y.ker e.symm ?_ ?_
  · apply Mor.monic_iff_ker.mpr
    rw [← x.epic.push_pull (A.rad p u w f).ker, ← Mor.ker_seq, e,
      Q.rad_pi_ker k hp ok le hi, Mor.push_ker]
  · rw [← Bundle.rank_eq_rk, ← Bundle.rank_eq_rk,
      (Q.size k ok hi).1, (Q.size k (ok.up le) (hi.up le)).1]

public theorem basedFibers : BasedFibers where
  fiber_sub m := m.fiber_sub
  sub_sat m := m.sub_sat

public theorem slotsAPI [KernelAPI] [OptimizationAPI] [Resolutions]
    [RegularResolutionAPI] [BasedLifts] [SlotAPI] : SlotsAPI where
  slots h _ ht := by
    have := basedFibers
    have k := h.toSetup.slotLaws h.full
    exact h.slotTheory ht k.toPacketLaws (ambient h k) (slot_right h)

end OAI.NumberTheory.Langlands.FundamentalCurve
