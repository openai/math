module

public import OAI.NumberTheory.Langlands.PointBand
public import OAI.NumberTheory.Langlands.Profile.StrictCover
public import OAI.NumberTheory.Langlands.RecordGauge
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Orbit
public import OAI.NumberTheory.Langlands.PointSpectrum
public import OAI.NumberTheory.Langlands.KernelDetermination
public import OAI.NumberTheory.Langlands.ContactAPI
public import OAI.NumberTheory.Langlands.BraidPrep
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! OrbitScene: simultaneous hypotheses routinely available at a Lie level
with witness. Markers and records. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}

structure OrbitScene (l : t.Label G) (m : PrimeMotion B.P G) : Prop where
  level : m.IsLevel
  setup : SlotSetup l m.sample
  speaks : l.Speaks m
  contact : m.ContactLaw
  prep : l.BraidPrep
  fill : Profile.FillsRoofs (fun A : Profile G => IsGroupTest A.toFun)
  smooth_right {A : Profile G} : IsGroupTest A.toFun →
    ∀ z, IsGroupTest (A.right z).toFun
  smooth_cont {A : Profile G} : IsGroupTest A.toFun → Continuous A.toFun
  band : BandTheory l m.sample
  packet : Jet.PacketLaws l
  firm (A) : l.Regular A → Jet.Firm l A
  spec : m.D.Structured
  det : KernelDetermination l m.sample
  mem {w} (n : (t.T w).Neutral) {A : Profile G} (hw : A.mass < w) :
    m.D.sub.mem (X := n.inN) (l.kernel w A)
  action {w} (n : (t.T w).Neutral) {A : Profile G} (hw : A.mass < w) (z) :
    m.D.eval z (X := n.inN) (l.kernel w A) = l.kernel w (A.right z)

namespace OrbitScene

variable {l : t.Label G} {m : PrimeMotion B.P G} (h : OrbitScene l m) {w : ℝ} {A C : Profile G}

include h

theorem braid : m.BraidLaw l := h.contact.braid h.speaks

theorem mult_pos : 0 < t.mult := h.prep.slots.valid.mult_pos

theorem rank (hw : A.mass ≤ w) :
    rk (l.kernel w A) = (t.T w).rank - t.mult * A.mass :=
  h.packet.rank (P₀ := .tape) hw

theorem rational (ha : l.RegularLsc A) (hw : 0 ≤ w) :
    (t.T w).Rational (l.kernel w A) :=
  h.packet.rational (P₀ := .tape) hw ha.regular

theorem neutral (hw : 0 ≤ w) : (t.T w).Neutral :=
  h.setup.hasTape hw

theorem ok (ha : l.RegularLsc A) (hw : A.mass < w) :
    l.slots.OK w A :=
  ⟨h.firm _ ha.regular, .inl hw⟩

theorem mark_record (ha : l.RegularLsc A) (hc : l.RegularLsc C) (hw : A.mass < w) :
    l.Record w A C (l.mark w A C).quot := by
  have hw0 := A.mass_nonneg.trans hw.le
  have hv := h.prep.slots.valid
  exact .of_push (h.rational ha hw0) (h.rational hc hw0)
    (hv.eval_epic (h.ok ha hw) hw) (hv.eval_ker (h.ok ha hw) hw0)

omit h [B.R.NeutralTensor] in
theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidOK.width (ok : l.BraidOK w 0 A C) :
    0 ≤ w ∧ A.mass < w ∧ C.mass < w := by
  have := ok.broad
  rw [zero_add, Profile.mass_add] at this
  constructor
  · exact (add_nonneg C.mass_nonneg A.mass_nonneg).trans this.le
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_left C.mass_nonneg) this,
    lt_of_le_of_lt (le_add_of_nonneg_right A.mass_nonneg) this⟩

theorem braid_record (ok : l.BraidOK w 0 A C) :
    l.Record w A C (l.slots.braid w 0 A C).range.quot := by
  have hr := h.mark_record ok.left ok.right ok.width.2.1
  obtain ⟨hi, e⟩ := h.braid.braid_mark ok
  rw [← e] at hr
  exact hr.of_iso ((Sb.proj_epic _).iso (hi.epic.seq (Sb.proj_epic _)) (by
    rw [Mor.ker_seq, Sb.ker_proj, Sb.ker_proj, hi.monic.pull_push]))

theorem sup_kernel (ok : l.BraidOK w 0 A C) :
    l.kernel w A ⊔ l.kernel w C = ⊤ := by
  have hr := h.braid_record ok
  have := h.braid.torsion ok
  have ht := IsTorsion.of_iso hr.iso.some.symm
  rw [← Bundle.fiber_eq_top, Bundle.fiber_sup, hr.left.fiber_sat, hr.right.fiber_sat] at ht
  exact ht

theorem gauge (ok : l.BraidOK w 0 A C) (hpos : 0 < A.mass) :
    ∃ g : Gauge m.H, g.B.rank = t.mult * A.mass ∧
      m.D.DRecord (X := (h.neutral ok.width.1).inN)
        (l.kernel w A) (l.kernel w C) g.U.quot := by
  obtain ⟨hw, ha, hc⟩ := ok.width
  have hr := h.rank ha.le
  have hpos' : rk (l.kernel w A) < (t.T w).rank :=
    hr.trans_lt (sub_lt_self _ (mul_pos h.mult_pos hpos))
  obtain ⟨g, r, hg⟩ := h.spec.descend_gauge (h.mem (h.neutral hw) ha) (h.mem _ hc)
    (h.rational ok.left hw) (h.rational ok.right hw) hpos' (h.sup_kernel ok)
  exact ⟨g, r.trans (show (t.T w).rank - _ = _ from by rw [hr, sub_sub_cancel]), hg⟩

theorem gap (ha : A.mass < w) (hc : C.mass < w) {M} (hr : l.Record w A C M)
    (x : m.Pt) (y : Point B.R) (he : m.D.restrictSpec y = x.toPoint) (n : (t.T w).Neutral) :
    gap (m.D.wsp x (X := n.inN) (l.kernel w C))
      (m.D.wsp x (X := n.inN) (l.kernel w A)) = t.mult * A.mass - y M := by
  rw [h.spec.wsp_gap _ (h.mem n hc) (h.mem n ha), ← he, h.spec.restrict_gap _
    (h.mem n hc) (h.mem n ha)]
  exact (hr.gap y).trans (by rw [h.rank ha.le, sub_sub_cancel])

end OrbitScene
end OAI.NumberTheory.Langlands.FundamentalCurve
