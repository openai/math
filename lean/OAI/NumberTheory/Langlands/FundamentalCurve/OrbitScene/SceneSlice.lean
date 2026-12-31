module

public import OAI.NumberTheory.Langlands.OrbitsScene
public import OAI.NumberTheory.Langlands.PointEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds

/-! OrbitScene: depth slices and erosion at the tangent. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene

open ArithmeticIntersections Arith Profile

variable {B : Base} [B.R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}
    {l : t.Label G} {m : PrimeMotion B.P G} (h : OrbitScene l m)
    [SlopeKit B.R] {v : B.R.Place} (e : v.Eval)
    {w : ℝ} {A C b d : Profile G}

include h

theorem record_lower (ha : l.RegularLsc A) (hc : l.RegularLsc C)
    (hw : A.mass < w) {M} (hr : l.Record w A C M)
    (hb : b.ContactTest) (hcov : C.Covers (grow A.shadow b.shadow))
    {s} (hs : ENNReal.ofReal s ≤ m.contactDepth e b) :
    e.trace M s = t.mult * A.mass * max s 0 := by
  have i := hr.iso.some.trans (h.mark_record ha hc hw).iso.some.symm
  rw [e.trace_iso i, h.braid.lower e ha hc hw hb hcov hs, e.trace_bundle,
    h.prep.slots.valid.rank (h.ok ha hw)]
  rfl

theorem record_upper (ok : l.BraidOK w 0 A C) {M} (hr : l.Record w A C M)
    (hd : d.ContactTest) (hcov : d.Covers (upper A C))
    {s} (hs : m.contactDepth e d ≤ ENNReal.ofReal s) :
    e.Done M s := by
  have i := hr.iso.some.trans (h.braid_record ok).iso.some.symm
  rw [e.done_iff, e.slope_iso i, ← e.done_iff]
  exact h.braid.upper e ok hd hcov hs

theorem between (ok : l.BraidOK w 0 A C)
    {R : Arith} {i : TMap R B.R} {g : Gauge R}
    (hr : l.Record w A C (i.c g.U.quot)) (hg : g.B.rank = t.mult * A.mass)
    (hb : b.ContactTest) (hbc : C.Covers (grow A.shadow b.shadow))
    (hd : d.ContactTest) (hdc : d.Covers (upper A C))
    {s r} (hs : ENNReal.ofReal s ≤ m.contactDepth e b)
    (hu : m.contactDepth e d ≤ ENNReal.ofReal r) :
    g.Between i e s r :=
  ⟨by rw [hg]; exact h.record_lower e ok.left ok.right ok.width.2.1 hr hb hbc hs,
    h.record_upper e ok hr hd hdc hu⟩

theorem point_record_lower [EvalPointKit B.R]
    (ha : l.RegularLsc A) (hc : l.RegularLsc C)
    (hw : A.mass < w) {M} (hr : l.Record w A C M)
    (hb : b.ContactTest) (hcov : C.Covers (grow A.shadow b.shadow))
    (hs : 0 < m.contactDepth e b) :
    t.mult * A.mass ≤ e.point M := by
  obtain ⟨r, _, hr0, hrlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hs
  have r0 := ENNReal.ofReal_pos.mp hr0
  have he := h.record_lower e ha hc hw hr hb hcov hrlt.le
  rw [max_eq_left r0.le] at he
  rw [e.point_apply]
  exact le_of_mul_le_mul_right (he.symm.le.trans (e.trace_bounds M r0.le).2) r0

variable [EvalPointKit B.R] {e} {x : m.Pt}
    (he : m.D.restrictSpec e.point = x.toPoint)
include he

theorem wsp_lower (ha : l.RegularLsc A) (hc : l.RegularLsc C)
    (hwa : A.mass < w) (hwc : C.mass < w)
    (hb : b.ContactTest) (hcov : C.Covers (grow A.shadow b.shadow))
    (hs : 0 < m.contactDepth e b) (n : (t.T w).Neutral) :
    m.D.wsp x (X := n.inN) (l.kernel w C) ≤ m.D.wsp x (X := n.inN) (l.kernel w A) := by
  have hr := h.mark_record ha hc hwa
  rw [← gap_eq_zero]
  refine le_antisymm ?_ (gap_nonneg ..)
  rw [h.gap hwa hwc hr x _ he n, sub_nonpos]
  exact h.point_record_lower e ha hc hwa hr hb hcov hs

theorem wsp_upper (ok : l.BraidOK w 0 A C)
    (hd : d.ContactTest) (hcov : d.Covers (upper A C))
    (hs : m.contactDepth e d = 0) (n : (t.T w).Neutral) :
    Langlands.gap (m.D.wsp x (X := n.inN) (l.kernel w C)) (m.D.wsp x (X := n.inN) (l.kernel w A)) =
      t.mult * A.mass := by
  have hr := h.braid_record ok
  have ht := h.record_upper e ok hr hd hcov (s := 0) (by simp [hs])
  rw [h.gap ok.width.2.1 ok.width.2.2 hr x _ he n, e.point_apply,
    (e.done_iff ..).mp ht, sub_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene
