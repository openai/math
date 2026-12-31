module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.BillBeatMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.CriticalPhase
public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LWire
public import OAI.NumberTheory.Langlands.LevelStage
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.HasSlots.SlotBeat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthCost
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trek
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-! Quantitative alignment leg -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections Arith

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
      {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
  [Jet.SetupAPI] [SlotsAPI] [HaveTapeDepth] [SetupPricesAPI]
  [TotalKit B.R] [TraceKit B.R] [Spot B.R]
  [(lie q).WindowDepth] [HaveResidual]

theorem price_move
    (h : l.RunSetup (T.motion q))
    {p} (hp : p ∈ t.uses) {m} (hm : 0 ≤ m) {ε : ℝ}
    {f : Profile q.G} (ok : l.SlotOK 0 f) (pos : 0 < f.mass)
    (cost : l.slotCost f ≤ ε * f.mass)
    (box : Box r) (lo : m - ε ≤ box.lowerDepth p m) (hi : box.upperDepth p m ≤ m + ε)
    (fits : f ≤ box.profile) :
    ∃ W : B.R.NG, (lie q).Move ((lie q).wire W)
      ((((lie q).stage false).slots l).slot (f.mass + m) f)
      ((lie q).note p m) ((lie q).note p ε) ε := by
  let L := lie q
  let S := L.stage false
  have := h.arith
  have := h.ambient
  have setup := h.toPhase.slotSetup h.full
  have slots := setup.slots

  have s : S.HasSlots l := slots.lift (slots.horiz false (by simp)).cutExact
  have okS : (S.slots l).OK f.mass f :=
    (slots.all false (by simp)).ok (ok.all_width _)
  have n : WireClass.all.OK (t.T f.mass) := setup.hasTape pos.le
  let W : B.R.NG := n.inN
  refine ⟨W,?_⟩
  let X := (S.slots l).slot f.mass f
  have fluid : (L.wire W).Fluid X (S.eval l f.mass f n) :=
    h.toPhase.critical h.full (ok.all_width _) pos n
  have rW : (L.wire W).rank = f.mass :=
    (S.rank_wire n.inN).trans ((h.tape.rank pos.le).trans (by rw [h.mult, one_mul]))
  have posW := pos.trans_eq rW.symm
  have posX := posW.trans_eq fluid.rank
  have one : L.Move (L.wire W) X 0 0 ε := by
    refine Move.of_fluid fluid posW ?_
    have x : X.deg = _ :=
      (S.realize.deg_eq _).symm.trans
        ((B.R.deg_iso (s.valid.compare_iso okS).iso).trans (h.prices.deg (ok.all_width _)))
    have w : (L.wire W).deg = 0 :=
      (S.realize.deg_eq _).symm.trans
        ((B.R.deg_iso (S.realize.ciso n.inN)).trans (WireClass.all.neutral n).deg)
    rw [x,w,rW,sub_self,zero_mul,add_zero,sub_zero]
    exact cost
  have le : f.mass ≤ f.mass + m := le_add_of_nonneg_right hm
  have cap := h.tape.depth.capture hp box le
  have b := s.beat_aux slots.ambient h.tape hp okS le box fits
    (box.upperDepth_nonneg p (sub_nonneg.mpr le)) cap
  rw [add_sub_cancel_left] at b
  have two := Beat.move (L := lie q) (v := some p) b posX lo hi
  have res := one.trans two
  rw [zero_add,zero_add,add_zero] at res
  exact res
