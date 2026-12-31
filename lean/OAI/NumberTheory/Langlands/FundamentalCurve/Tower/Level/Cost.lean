module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Aggregate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Length
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Compact overlap costs

For an object recording overlap, the compact length is given by interaction
integrated against λ (the weighted wave measure). Pointwise version (using
contact instead of λ) also gives stopping at caps.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Function _root_.MeasureTheory TimeGroup
open scoped ENNReal

variable [HaveLevelContact] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {L : T.Level} {r} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
  {A E : Profile L.K}
  (hd : Disjoint (support A) (support E)) {w} (hw : A.mass + E.mass ≤ w)

namespace IsTape

variable {X : B.R.C} (h : l.Record w A E X)

include hl hd hw h

theorem loss_record (v) (e : (B.compact v).Eval) :
    e.loss X = ENNReal.ofReal t.mult * (A.crossing E).fee (L.contact (L.compactPt v e)) := by
  rw [e.loss_nonneg_iSup X]
  simp_rw [Tape.Label.trace_record h e (HaveLevelContact.ratContact B _)]
  exact (L.overlapLaw hl v e).length hd hw

theorem done_record (v) (e : (B.compact v).Eval) {U : Profile L.K} (hc : Contact.Caps A E U)
    {d} (h0 : 0 ≤ d) (hu : U.fee (L.contact (L.compactPt v e)) ≤ ENNReal.ofReal d) :
    e.Done X d := by
  unfold Place.Eval.Done
  rw [hl.loss_record hd hw h,
      Tape.Label.trace_record h e (HaveLevelContact.ratContact B _)]
  exact ((L.overlapLaw hl v e).at_cap hd hc hw h0 hu).ge

theorem torsion_record : IsTorsion X :=
  h.isTorsion (hl.rankedPackets.sup_top hd hw)

variable [TotalOnKit B.R]

theorem total_record :
    ENNReal.ofReal (∑' v, (B.compact v).total X) =
      ENNReal.ofReal t.mult * (A.crossing E).fee L.contactSum := by
  have := hl.torsion_record hd hw h
  rw [ENNReal.ofReal_tsum_of_nonneg (fun v => ((B.compact v).isBoundedSize_total).nonneg X)
      (summable_total (HaveCompact.coprime B) X)]
  rw [Profile.fee, L.lintegral_contactSum_eval (A.crossing E).measurable.ennreal_ofReal,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [← (B.compact v).totalOn_univ, ← (B.compact v).lintegral_loss,
    HaveCompact.weight B, ENNReal.ofReal_one, one_mul, Measure.restrict_univ]
  simp_rw [hl.loss_record hd hw h]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end IsTape

namespace CompactPt

variable {X : L.H.C}
  (h : l.Record w A E ((L.horiz false).realize.c X))

include hl hd hw h

theorem loss_record (x : L.CompactPt) :
    x.loss X = ENNReal.ofReal t.mult * (A.crossing E).fee (L.contact x) := by
  simpa only [loss, x.compactPt_eval] using hl.loss_record hd hw h x.label x.eval

theorem done_record (x : L.CompactPt) {U : Profile L.K} (hc : Contact.Caps A E U)
    {d} (h0 : 0 ≤ d) (hu : U.fee (L.contact x) ≤ ENNReal.ofReal d) :
    x.Done X d :=
  hl.done_record hd hw h x.label x.eval hc h0 (by rwa [x.compactPt_eval])

end CompactPt

namespace IsTape

include hl hd hw

theorem torsion_horiz {X : L.H.C} (h : l.Record w A E ((L.horiz false).realize.c X)) :
    IsTorsion X := by
  let i := (L.horiz false).realize
  exact L.H.rk_eq_zero.mp ((i.rank_eq _).symm.trans ((B.R.rank_iso (i.fiber.app X)).symm.trans
    (B.R.rk_eq_zero.mpr (hl.torsion_record hd hw h))))

variable [TotalOnKit B.R]

theorem compactLength_record {X : L.H.C}
    (h : l.Record w A E ((L.horiz false).realize.c X)) :
    ENNReal.ofReal (∑' v, L.compactLength v X) =
      ENNReal.ofReal t.mult * (A.crossing E).fee L.contactSum := by
  exact hl.total_record hd hw h

theorem compact_integral {X : L.H.C}
    (h : l.Record w A E ((L.horiz false).realize.c X)) :
    ∑' v, L.compactLength v X =
    t.mult * ∫ z, A.interaction E z ∂L.contactSum := by
  have := hl.torsion_horiz hd hw h
  have hn : 0 ≤ ∑' v, L.compactLength v X :=
    tsum_nonneg fun v => (L.isBoundedSize_compactLength v).nonneg X
  rw [← ENNReal.toReal_ofReal hn, hl.compactLength_record hd hw h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hl.rankedPackets.pos.le]
  change _ = _ * ∫ z, A.crossing E z ∂L.contactSum
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (A.crossing E).nonneg)
      (A.crossing E).measurable.aestronglyMeasurable]
  rfl

end IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
