module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Noble
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Noble.Banquet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Prance
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo.SeeSaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-! The shirt certificate, by reversal. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

theorem IsLocal.of_gap {R : Arith} {v : Place R} {X : R.C} (hx : v.IsLocal X)
    {U V : Sb X} (h : ∀ e : v.Eval, e.gap U V = 0) : U ≤ V := by
  let W := V.proj.push U
  have l : v.IsLocal W.obj := (hx.of_epic V.proj_epic).of_monic W.incl_monic
  have := l.isTorsion
  have z (e : v.Eval) : e.len W.obj = 0 := (e.gap_length hx _ _).symm.trans (h e)
  have a : v.len W.obj = 0 := by rw [← v.integral_len l]; simp [z]
  have e : aid W.obj = 0 := v.len_eq_zero.mp a
  open scoped Ac in
  have wz : W.incl = 0 := by
    calc
      _ = aid _ ≫ₐ W.incl := by simp
      _ = _ := by simp [e]
  have wb : W = ⊥ := by rw [← W.range_incl,wz,Mor.range_zero]
  rw [← V.ker_proj, ← Mor.pull_bot, ← Mor.push_le_iff]
  exact wb.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Noble

open MeasureTheory.Langlands
open ArithmeticIntersections Arith Reversal
open scoped Ac

variable {E B : Base} {L : ℝ}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] [Fintype G]
variable {y : Duo E B L} [Full E.R] [Full B.R] (n : Noble y G)

omit [Full B.R] in
private theorem res {I K} (w s) (k : K ≤ I) :
    (y.e.resG I K w).Sends (n.sel K w s) (n.sel I w s) := by
  rw [Mor.sends_iff_push, ← y.r.cut_le_cut,cut_push,cut_sel,cut_sel,← Mor.push_le_iff]
  have a := n.phase.label.res w k (Set.toFinite sᶜ).measurableSet
  rw [show y.t.resG I K w = _ from ETape.rev_resG ..] at a
  exact a

open _root_.MeasureTheory

private theorem slot (I w) :
    y.r.cut (n.cloth.active I w) =
      n.l.slotK I w (I.bar (measurableSet_singleton 1)) :=
  (n.cut_sel I w {1}).trans
    (n.phase.label.slot_bar_self n.phase.tape I w _).symm

private theorem rat (I w) : (y.e.S I w).Rational (n.cloth.active I w) := by
  rw [← y.r.rational_cut,n.slot]
  exact n.phase.toPrePhase.regular_bar _ ⟨isClosed_singleton,isOpen_discrete _⟩ I I w

private theorem price (I w) : n.l.qdeg I w (I.bar (measurableSet_singleton 1)) =
    -((y.e.S I w).d (n.cloth.active I w)).toReal := by
  let A := y.e.S I w
  have h := n.rat I w
  rw [Tape.Label.qdeg]
  rw [← n.slot,y.mult,div_one]
  change (y.r.bundle A).deg - ((y.r.bundle A).d _).toReal = _
  rw [d_cut, deg_bundle,← EReal.coe_toReal (A.d_ne_top _) (Bundle.d_ne_bot.mpr h),
    ← EReal.coe_sub]
  simp only [EReal.toReal_coe]
  ring

omit [Full B.R] in
private theorem cross {p j I K a b} (w) (m : p ∈ n.split) (h : Cross p j I K a b) :
    (y.e.cross p I K w a b).Sends
      (E.P.sp p a b _ (n.cloth.active K w)) (E.P.sp p a b _ (n.cloth.active I w)) := by
  have k := Duo.flip_cross (neg_add_cancel b) (neg_add_cancel a) h
  rw [Mor.sends_iff_push, ← y.transfer (add_neg_cancel a) (add_neg_cancel b) k]
  have cut I : y.r.cut (n.cloth.active I w) = n.l.cell I w {1}ᶜ := n.cut_sel ..
  rw [cut,cut]
  apply ((B.prime p).isLocal_reduce ..).of_gap
  intro e
  obtain ⟨-,mp,u⟩ := n.splits m
  have a := (n.phase.localAt mp).cross w e k (measurableSet_singleton 1).compl
  simp only [u,one_zpow,mul_one,Set.preimage_id'] at a
  rw [e.gap_eq ((B.prime p).isLocal_reduce ..),sub_eq_zero]
  exact a

theorem valid [HaveCanSpec] : n.cloth.Valid where
  ray := n.good
  away m := by simpa [cloth,n.sync.1] using (n.splits m).1
  rational := n.rat
  external I w i := n.external I w _ i
  res w := n.res w _
  res_dim w := n.res w _
  radial p I u w a := by
    have cut w : y.r.cut (n.cloth.active I w) = n.l.cell I w {1}ᶜ := n.cut_sel ..
    rw [Mor.sends_iff_push,← y.r.cut_le_cut,cut_push,cut,cut,← Mor.push_le_iff]
    have b := n.phase.label.rad (p := p) I trivial a (measurableSet_singleton 1).compl
    rw [show y.t.radSG p I u w = _ from ETape.rev_radSG ..] at b
    exact b
  crossing := n.cross
  price I w a := (n.price I w).symm.le.trans (n.tariff I a)
  clearance := n.clearance
  rank I w := by
    have cut : y.r.cut (n.cloth.active I w) = n.l.cell I w {1}ᶜ := n.cut_sel ..
    rw [y.reverse_rk (y.e.S I w),cut]
    change (y.t.S I w).rank - B.R.rank _ = I.mass / (Nat.card G : ℝ)
    rw [n.phase.label.rank I w (measurableSet_singleton _).compl, measureReal_compl
      (measurableSet_singleton _),probReal_univ,haarProb_real_singleton,
      n.phase.tape.rankS,y.mult]
    ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Noble
