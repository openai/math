module

public import OAI.NumberTheory.Langlands.Witness
public import OAI.NumberTheory.Langlands.Depth
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Lie overlap witnesses

Rule out an infinite ideal depth by applying long-window convergence
to a horizontal overlap record. Indeed a braid with a nonzero full packet
through the alleged depth would give positive normalized length forever.

Now depth can be represented by a measure. This measure is an overlap
witness for that evaluation, for every level tape (motions agree through
sparse omission).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Contact _root_.Filter
open scoped ENNReal

variable {B : Base} {T : Tower B} {r : ℝ} {t : Tape B.P r}

namespace Tower.Level

variable [B.R.NeutralTensor] {L : T.Level} {l : t.Label L.K} {w : ℝ} {A E : Profile L.K}

/-- Horizontal overlap record, including at points. -/
structure Records (L : T.Level) (l : t.Label L.K) (w : ℝ) (A E) (X : L.H.C) : Prop where
  record : l.Record w A E ((L.horiz false).realize.c X)
  tan (x : L.Pt) : x.toPoint X = L.tanOverlap x l w A E

theorem Records.torsion {X} (h : L.Records l w A E X) (hp : l.RankedPackets)
    (hb : l.BraidOK w 0 A E) :
    IsTorsion X := by
  let i := (L.horiz false).realize
  refine L.H.rk_eq_zero.mp ((i.rank_eq _).symm.trans ((B.R.rank_iso (i.fiber.app X)).symm.trans
    (B.R.rk_eq_zero.mpr (h.record.isTorsion (hp.sup_top ?_ ?_)))))
  · apply Set.disjoint_left.mpr
    intro z hz hz'
    have ha : 0 < A z := (A.nonneg z).lt_of_ne hz.symm
    have he : 0 < E z := (E.nonneg z).lt_of_ne hz'.symm
    have hh : 0 < (A ⊓ E) z := lt_min ha he
    rw [hb.apart] at hh
    exact lt_irrefl (0 : ℝ) hh
  · simpa [Profile.mass_add, add_comm] using hb.broad.le

structure DepthInputs (L : T.Level) (l : t.Label L.K) : Prop extends l.DepthInputs where
  zero : l.RegularLsc 0
  fills : Profile.FillsRoofs l.FillTest
  records {w : _} {A E : _} (ha : l.BroadOK w A) (he : l.BroadOK w E) : ∃ X, L.Records l w A E X

end Tower.Level

open Tower.Level

/-- Horizontal and tape facts needed here. -/
class Contact.LieTools : Prop extends Windows where
  lie {B : Base} [B.Valid] {T : Tower B} [T.Valid] {q : LieQuotient T.K}
    {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} :
      (lie q).IsTape l → (lie q).DepthInputs l

namespace Tower.Level.IsTape

variable [T.Valid] {q : LieQuotient T.K} {l : t.Label q.G}

theorem speaks (hl : (Level.lie q).IsTape l) : l.Speaks (T.motion q) := by
  obtain ⟨m, hm, hp, hh⟩ := hl.compatible
  refine ⟨hl.full, m, hh, ?_⟩
  have ht := (hp.transition_iff (T.proj_motion q) hm (.id _)).mpr rfl
  filter_upwards [ht.event] with p hp
  exact funext fun e => congrArg Prod.snd (hp e)

end Tower.Level.IsTape

namespace Tower

variable [ContactTheory] [B.Valid] [T.Valid] [LieTools] [HaveAtlas]
    [TraceKit B.R]

theorem finiteDepth (T : Tower B) [T.Valid] (q : LieQuotient T.K) (v) :
    (T.motion q).FiniteDepth (B.compact v) := by
  intro e b hb
  obtain ⟨D,hD⟩ := Profile.fillsRoofs_continuous b.isRoof_shadow
  have hd : Prod.fst '' b.shadow ⊆ ({1} : Set (TimeGroup q.G))ᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    exact Set.subset_compl_singleton_iff.mpr hb.off (b.fst_shadow hx)
  obtain ⟨n,hn⟩ := (hD.eventually_tsupport isOpen_compl_singleton hd).exists
  have htest : (D n).ContactTest := ⟨hD.good n, Set.subset_compl_singleton_iff.mp hn⟩
  obtain ⟨a,_,_⟩ := HaveAtlas.valid T
  have hl := a.proj_isTape (lie q)
  have hp := (Windows.packet hl).toRankedPackets
  have hc := (contactLaw (T.isLevel q)).braid hl.speaks
  obtain ⟨w,A,E,he,ha,-,-,-,hcov,-⟩ := hc.marker hb htest (hD.covers n)
  obtain ⟨ha',he'⟩ := Tape.Label.broadOK_pair he
  have hi := LieTools.lie hl
  obtain ⟨X,hX⟩ := hi.records ha' he'
  have hm := mul_pos hp.pos ha
  obtain ⟨d,hd,hx⟩ := ((eventually_gt_atTop 0).and ((lie q).trace_atTop X _ hm)).exists
  specialize hx ((lie q).compactPt v e)
  refine lt_of_lt_of_le ?_ (le_top (a := ENNReal.ofReal d))
  by_contra! hh
  have hs := Windows.ratWindows B (B.compact v)
  rw [(lie q).H.rk_eq_zero.mpr (hX.torsion hp he), sub_zero,
    (lie q).trace_compactPt, Tape.Label.trace_record hX.record e hs,
    hc.full hi.toDepthInputs hs ha' he' hb hcov hd.le hh,
    mul_div_cancel_left₀ _ hd.ne', abs_of_pos hm] at hx
  exact lt_irrefl _ hx

variable [HaveSC] [RankQuotients.{0}] [EvalRank] [ChamberGrade]

theorem exists_witness_lie (q : LieQuotient T.K) (v) (e : (B.compact v).Eval) :
    ∃ μ, (lie q).Witness e μ ∧ (T.motion q).ReadsDepth e μ := by
  have hc := contactLaw (T.isLevel q)
  have hf := T.finiteDepth q v
  obtain ⟨μ,hμ,hread⟩ := hc.exists_readsDepth hf e
  refine ⟨μ,⟨hμ,?_⟩,hread⟩
  intro r t l hl
  have := Windows.specContact B (B.compact v)
  have hi := LieTools.lie hl
  exact overlapLaw_of_core (e.tapeOverlap_base _ (Windows.packet hl).toRankedPackets)
    ((hc.braid hl.speaks).core hi.toDepthInputs (Windows.ratWindows B _) hread hf hi.zero)
    hi.fills hμ

theorem witnessed_lie (q : LieQuotient T.K) : (lie q).Witnessed := fun v e =>
  (exists_witness_lie q v e).imp (fun _ => And.left)

theorem reads_contact (q : LieQuotient T.K) (v) (e : (B.compact v).Eval) :
    (T.motion q).ReadsDepth e ((lie q).contact ((lie q).compactPt v e)) := by
  obtain ⟨μ,h,hread⟩ := exists_witness_lie q v e
  rw [h.covariance ((witnessed_lie q).witness v e) (z := 1) (one_smul _ _),
    show (fun u : (lie q).Z => 1 * u * 1⁻¹) = id from funext fun u => by simp,
    MeasureTheory.Measure.map_id]
  exact hread

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
