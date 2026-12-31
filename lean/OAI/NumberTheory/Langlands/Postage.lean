module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GradeEstimates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelSection
import OAI.NumberTheory.Langlands.FundamentalCurve.SeedDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade

/-! # Evaluation onto a whole jet grade -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.SlotEstimates

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

    {l : t.Label G} {s : Sample P G} (h : SlotEstimates l s)
    {w : ℝ} {b : Profile G} {C : R.Bundle} {Y : C.Cut}
include h

/-- Finite threshold for evaluation, obtained by choosing a single thick majorant. -/
def _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.portage (l : t.Label G) (b : Profile G) (k : ℝ) : ℝ :=
  open Classical in
  if h : Covered l b then max h.choose.mass (h.choose.mass - k) else 0

theorem threshold (b : Profile G) (k) (hm : l.portage b k < w) :
    ∃ g, b ≤ g ∧ Port.tape.Thick l w g ∧ g.mass < w + k := by
  rw [Tape.Label.portage, dite_eq_left (h.covers b), max_lt_iff, sub_lt_iff_lt_add] at hm
  obtain ⟨le,firm,lc⟩ := (h.covers b).choose_spec
  exact ⟨_,le,⟨firm,hm.1,lc⟩,hm.2⟩

theorem tape_eval (ok : l.slots.OK w b) (bw : b.mass < w) (hw : 0 ≤ w)
    (hy : s.Code C Y)
    (hr : (C.tensor (t.T w)).Rational ((jetSource l).sections s w C Y)) :
    let D := C.tensor (t.T w)
    let I := (C.obj ◁ₐ l.eval w b).push (D.sat ((jetSource l).sections s w C Y))
    let J := (C.tensor (l.slots.slot w b)).sat (l.seedJet s w b C Y)
    I ≤ J ∧ (∀ k, SlopeLower C Y k → l.portage b k < w → J ≤ I) := by
  intro D I J
  have hp : (Port.tape (L := L)).Broad w b := bw
  have thick := h.extend ok hp hy
  have hwid : C.obj ◁ₐ Port.tape.ev t w = aid D.obj := by
    change C.obj ◁ₐ aid (t.T w).obj = aid _
    simp
  have g : C.gen ◁ₐ Port.tape.evG t w = aid D.gen := by
    change C.gen ◁ₐ (t.T w).map _ (aid _) = aid _
    simp

  constructor
  · have e := (h.lift hp.fits).image_le hy.core hw
    unfold baseImage at e
    erw [g, Mor.aid_push] at e
    refine Mor.push_le_iff.mpr ?_
    change D.sat _ ≤ (C.obj ◁ₐ l.portMap .tape w b).pull
      ((C.tensor (l.slots.slot w b)).sat (l.seedJet s w b C Y))
    rw [h.port_sat ok hp hy]
    exact (hr.sat_le_sat thick.rational).mpr (le_sup_left.trans e)
  · intro k hk hm
    obtain ⟨c,le,tc,ck⟩ := h.threshold b k hm
    have pc := tc.broad
    have cok : l.slots.OK w c := ⟨tc.toFirm,.inl pc⟩
    have ok' : l.slots.GOK w b c := ⟨ok,cok,le⟩
    have e := (h.thick tc hy).eval hk hw ck
    erw [hwid, Mor.aid_push, h.kernel_sat cok pc, ← Mor.pull_push,
      ← h.port_sat cok pc hy] at e
    unfold I J
    rw [← h.ambient.valid.eval_res ok' hw, wl_seq, Mor.seq_push, ← h.seed_res_sat ok' hy]
    exact Mor.push_mono _ ((h.epic_sat cok pc).pull_injective e).ge

theorem grade_eval (ok : l.slots.GOK w 0 b) (bw : b.mass < w) (hw : 0 ≤ w)
    (hy : s.Code C Y)
    (hr : (C.tensor (t.T w)).Rational ((jetSource l).sections s w C Y))
    {z : Mor (t.T w).obj (l.slots.grade w 0 b).obj}
    (hz : z ≫ₐ l.slots.inc w 0 b = l.eval w b) :
    let I := (C.obj ◁ₐ z).push ((C.tensor (t.T w)).sat ((jetSource l).sections s w C Y))
    let J := (C.tensor (l.slots.grade w 0 b)).sat (l.gradeJet s w 0 b C Y)
    I ≤ J ∧ (∀ k, SlopeLower C Y k → l.portage b k < w → J ≤ I) := by
  dsimp only
  rw [h.grade_sat ok hy]
  have t := h.tape_eval ok.right bw hw hy hr
  constructor
  · rw [← Mor.push_le_iff, ← Mor.seq_push, ← wl_seq, hz]
    exact t.1
  · intro k hk hm
    have u := t.2 k hk hm
    rw [← hz, wl_seq, Mor.seq_push] at u
    have hi : (C.obj ◁ₐ l.slots.inc w 0 b).IsIso :=
      (tLeft _).map_isIso (h.valid.inc_zero_isIso w b)
    exact ((Mor.pull_mono _ u).trans_eq (hi.monic.pull_push _))

end OAI.NumberTheory.Langlands.FundamentalCurve.SlotEstimates
