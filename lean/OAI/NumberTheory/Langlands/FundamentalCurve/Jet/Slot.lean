module

public import OAI.NumberTheory.Langlands.PortAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PacketDensity
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.WindowIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Packet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Restriction isomorphism of quotients
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

namespace Setup

variable [LengthComplete R.G]
variable (h : Setup l m) (full : t.Full) {f : Profile G}
include h

theorem affine_slot {B : Box L} {w w'} (hf : l.Regular f) (fit : f ≤ B.profile) :
    (t.S B w').coDeg (l.slotK B w' f) - (t.S B w).coDeg (l.slotK B w f) =
      t.mult * f.moment * (w' - w) := by
  have e := (hf.runs_qdeg h.label h.tape B).diff w' w
  unfold Tape.Label.qdeg at e
  rw [inf_eq_left.mpr fit, ← sub_div,
    div_eq_iff h.tape.mult_pos.ne'] at e
  exact e.trans (by ring)

theorem affine_port {w w'} (hf : Firm l f) (hw : port.Broad w f) (hw' : port.Broad w' f) :
    (port.S t w').coDeg (port.F l w' f) - (port.S t w).coDeg (port.F l w f) =
      t.mult * f.moment * (w' - w) := by
  cases port with
  | slot B => exact h.affine_slot hf.regular hw
  | tape =>
    simp only [Port.S, Port.F, Bundle.coDeg, (h.tape.neutral hw.fits.valid).deg,
      (h.tape.neutral hw'.fits.valid).deg]
    rw [← hf.affine hw hw']
    ring

include full

theorem lim_height_diff {w} (hf : l.Regular f) (hw : port.Broad w f) :
    Tendsto (fun u => (port.S t u).coDeg (port.F l u f) - (t.T u).coDeg (l.kernel u f))
      atTop (𝓝 0) := by
  cases port with
  | tape => simp [Port.S, Port.F]
  | slot B =>
    have e := (hf.tendsto_qdeg_sub_height h.label h.tape full B).const_mul t.mult
    rw [mul_zero, inf_eq_left.mpr hw] at e
    apply e.congr'
    filter_upwards [eventually_ge_atTop 0] with u hu
    simp only [Port.S, Port.F, Bundle.coDeg, Tape.Label.height_toReal h.tape hu,
      Tape.Label.qdeg, (h.tape.neutral hu).deg, zero_sub, ← sub_div,
      mul_div_cancel₀ _ h.tape.mult_pos.ne']

theorem port_degree {port' : Port L} {w} (hf : Firm l f)
    (hw : port.Broad w f) (hw' : port'.Broad w f) :
    (port.S t w).coDeg (port.F l w f) = (port'.S t w).coDeg (port'.F l w f) := by
  have ef := (h.lim_height_diff full hf.regular hw).sub (h.lim_height_diff full hf.regular hw')
  rw [sub_zero] at ef
  rw [← sub_eq_zero]
  refine tendsto_nhds_unique ?_ ef
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop w] with u hu
  linarith only [h.affine_port hf hw (hw.up hu), h.affine_port hf hw' (hw'.up hu)]

end Setup

variable [LengthComplete R.G] [Bundle.HaveQLoss R]

theorem slot_of_packet (h : Setup l m) (full : t.Full) (H : PacketLaws l) :
    SlotLaws l := by
  have rg {p q : Port L} {w f} (hf : Firm l f) (hp : p.Broad w f)
      (le : q ≤ p) (hq : q.Broad w f) :
      (p.res q t w).range ⊔ (q.S t w).sat (q.F l w f) = ⊤ := by
    have i := H.resIso hp.fits hf.regular le hq.fits
    rw [← i.zero_iff, i.degree, h.port_degree full hf hp hq, sub_self]
  refine {
    H with
    affine_slot := fun hf fit => h.affine_slot hf fit
    affine := fun hf hp hp' => h.affine_port hf hp hp'
    res_range := rg
    res_degree := fun hf hp _ hq => h.port_degree full hf hp hq
    ev_epic := ?_
    res_window := ?_
  }
  · intro B w hw
    have hf := h.thick B w
    have hb : (Port.tape (L := L)).Broad w (B.profile (G := G)) := by
      rw [Port.broad_tape, Box.mass_profile]
      exact hw
    have e := rg hf.toFirm hb (Port.le_tape _) hf.broad
    simp only [Port.S, Port.F, Port.res, H.slotK_bot, Bundle.sat_bot,
      sup_bot_eq] at e
    exact Mor.epic_iff_range.mpr e
  · intro p q w f hp le hq v s hs
    rcases le_or_gt f.mass 0 with hm | hm
    · exact WindowIso.top (H.top hp hm) (H.top hq hm)
    obtain ⟨g,hg,K⟩ := H.double le hq hp hm
    refine WindowIso.limit ((H.continuous hp.valid).continuousAt.tendsto.comp hg)
      ((H.continuous hq.valid).continuousAt.tendsto.comp hg) fun n => ?_
    obtain ⟨_,hq',hp'⟩ := K n
    exact WindowIso.of_full s (H.resIso hp'.fits hp'.regular le hq'.fits)
      (rg hp'.toFirm hp'.broad le hq'.broad)

attribute [local instance] Bundle.haveQLoss

public theorem SlotAPI.proved : SlotAPI := by
  let := PacketAPI.proved
  exact { slotLaws := fun h full => slot_of_packet h full h.packetLaws }

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
