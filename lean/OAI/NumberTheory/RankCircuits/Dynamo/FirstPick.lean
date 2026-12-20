/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.CodeStart
public import OAI.NumberTheory.RankCircuits.Dynamo.Echo
public import OAI.NumberTheory.RankCircuits.Dynamo.Exchange
public import OAI.NumberTheory.RankCircuits.Dynamo.Zone

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP


/-- Primary labels transported by the indicated step. -/
structure PrimaryEcho (S : V.Pt) (h : Hist) (c : Cmd) (r : Row) : Prop where
  close (x) : Close (rQ 290)
    (D.primary S (h.snoc c) r x)
    (D.stepMap h c (D.primary S h r x))
  fee {t} (b : |t| ≤ horizon) {v} (k : On v) :
    D.toll Zoom.final 0 (.one r t) (D.start S (h.snoc c)) v =ₐ[rQ 290]
      D.toll Zoom.final 0 (.one r t) (D.start S h) v

namespace Engine

local notation "u" => 1 / Q 300

private theorem rv : Zoom.final.Reversible u (rQ 320) :=
  Zoom.final_good.reversible _ (by decide) (by trop) (by xrtrop unfold [rQ])

variable {D} {S : V.Pt} (p : D.Engine S)
include p

private theorem lift {h : Hist} {c r}
    (ok : (h.snoc c).OK) (y : (h.snoc c).Fresh r)
    (eq : ∀ t, |t| ≤ horizon →
      D.bid S u (h.snoc c) (.one r t) =ₐ[rQ 320] D.bid S u h (.one r t)) :
    D.PrimaryEcho S h c r := by
  have both {t} (b : |t| ≤ horizon) {v} (k : On v) :
      Close (rQ 290)
        (D.run Zoom.final 0 (.one r t) (D.start S (h.snoc c)) v)
        (D.stepMap h c (D.run Zoom.final 0 (.one r t) (D.start S h) v)) ∧

      D.toll Zoom.final 0 (.one r t) (D.start S (h.snoc c)) v =ₐ[rQ 290]
        D.toll Zoom.final 0 (.one r t) (D.start S h) v := by
    have trade := p.step_trade ok (by simpa using y) ((centered_one r t).mpr b) rv
    have e := eq t b
    unfold bid at e
    have le : D.value Zoom.final u (.one r t) (D.start S h) ≤ₐ[rQ 320]
        D.value Zoom.final u (.one r t) (D.start S (h.snoc c)) := by trop
    have src := p.unary (ok.of_prefix (h.snoc_prefix c)) ((h.snoc_prefix c).fresh y) b rv.damp
    have tst := p.unary ok y b rv.damp
    have m : ρ W ≼ₐ[rQ 290] 1 := by xrtrop unfold [rQ]
    have z : ρ (u) ≺ₐ[rQ 290] 1 := by xrtrop unfold [rQ]
    constructor
    · apply Close.symm
      refine Close.trans (Close.symm (show Close (rQ 290)
        (D.stepMap h c (D.run Zoom.final u (.one r t) (D.start S h) v)) _ from ?_))
        (Close.trans ?_ (tst.perturb m z v))
      · trop [src.perturb m z v,D.step_d h c
          (D.run Zoom.final u (.one r t) (D.start S h) v)
          (D.run Zoom.final 0 (.one r t) (D.start S h) v)]
      trop [trade.close le k]
    have j : ρ J ≼ₐ[rQ 290] 1 := by xrtrop unfold [rQ]
    trop [src.perturb_toll m z k (.inr j),tst.perturb_toll m z k (.inr j),
      trade.toll le tst k (.inr (by trop))]

  refine ⟨?_,fun b _ k => (both b k).2⟩
  intro x
  by_cases k : On x.site
  · exact (both x.time_le k).1
  unfold primary single
  rw [D.run_off _ _ _ k,D.run_off _ _ _ k,D.start_snoc S ok]
  exact Close.refl _

theorem first_pick :
    ∃ a : Hist, a.Safe 290 ∧
      ∀ ⦃h c r⦄, a.Zone 290 h → a.Zone 290 (h.snoc c) → (h.snoc c).Fresh r →
        D.PrimaryEcho S h c r := by
  have s : Hist.empty.Safe 330 := by
    intro h w; unfold Hist.OK
    have b := w.2
    rw [Hist.len_empty] at b
    xrtrop +cash

  obtain ⟨a,ok,_,eq⟩ := s.pick (by decide) (by decide) (timeMesh 320)
    (fun h r t => D.bid S u h (.one r (clipTime t)))
    (by legal)
    (by code_via [D.codeStart S]; intro i j e; unfold bid; rw [e])
    (fun _ k _ _ l x y _ => (p.row k l x y).1 rv.damp _)
    (by
      intro h k r x t
      xrtrop [(p.unary k x (clipTime_le t) rv.damp).value_bounds] unfold [bid,rQ])
    (fun _ k _ x _ _ d => (p.unary k x (clipTime_le _) rv.damp).clock_value
      (p.unary k x (clipTime_le _) rv.damp) rv (.one _ d (delta_small _).2.2) (delta_small _).1)
    (fun _ _ r _ w y t =>
      (p.step_trade (s w) (by simpa using y)
        ((centered_one r _).mpr (clipTime_le t))
        (Zoom.final_good.reversible _ (by decide) (by trop) (by xrtrop unfold [rQ]))).value_le)


  have g : 290 < 320 := by decide
  refine ⟨a,fun _ w => ok (w.weaken g),?_⟩
  intro h c r w z y
  refine p.lift (ok (z.weaken g)) y ?_
  intro t b
  simpa only [clipTime_eq b] using eq (w.weaken g) (z.weaken g) y t

end Engine
end OAI.NumberTheory.RankCircuits.Harp.Instrument
