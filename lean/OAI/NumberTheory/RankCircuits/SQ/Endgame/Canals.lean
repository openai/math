/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Targets
public import OAI.NumberTheory.RankCircuits.SQ.Route.Routes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable (t : Tableau k I)


def canal (e : t.Edge k) : t.game.Canal (main e.low) (main e.high) where
  p := e.p
  n := e.n
  lit := ⟨e.has,e.coat,e.ne,by xtrop only [e.limited]⟩
  J := e.Arc
  small := e.small
  s := e.lo
  t := e.hi
  ls := e.legal_lo
  lt := e.legal_hi
  low := e.sub_lo
  high := e.sub_hi
  pair := e.pair
  apart := e.disjoint

variable {E : Type}

def lines (routes : t.Routes k E) : t.game.Lines main E where
  low r := (routes.edge r).low
  high r := (routes.edge r).high
  atEdge r := t.canal (routes.edge r)
  local_p r := (routes.edge r).limited
  compatible := routes.compatible
  distinct := routes.injective

theorem depth (e) : (t.canal e).depth.val ≼ t.ε := by
  change (arcDepth z e.p (t.s e.low) (t.s e.high)).val ≼ t.ε
  unfold arcDepth
  xrtrop only [t.valid.fair.thickness e.low,t.valid.fair.thickness e.high,
    t.valid.fair.freq e.high,e.limited]

def tag (e : t.Edge k) :=
  z.G.res (t.d e.low) + z.G.res (t.d e.high)

theorem tag_ok (e : t.Edge k) :
    t.game.r (main e.low) ≤ t.tag e ∧ t.game.r (main e.high) ≤ t.tag e := by
  simp only [Sweep.r,radius_eq,tag]; xrtrop +cash

variable {L : t.Flags} (w : t.Ideal t.ε t.y L)
include w

theorem ideal_box (i) : (L i).box (t.m.v + t.d i) :=
  (w.nudge i).box (t.valid.second.mainBox i)

theorem ideal_fits (i) : (L i).Fits t.m :=
  ⟨_, by xtrop,t.ideal_box w i⟩

def template (i) : t.game.Template (main i) where
  base := t.y i
  foot := (L i).shift (-(t.d i)) (by xtrop)
  low := (w.nudge i).shift_le (by xtrop)
  high := by
    change t.y i ≤ ((L i).shift (-(t.d i)) (by xtrop)).shift (t.r i + t.r i) (by xtrop)
    rw [Flag.shift_shift]
    exact ((w.nudge i).symm.le_shift (by xtrop)).trans
      (Flag.shift_mono le_rfl (by xtrop +cash))
  box_base := (t.valid.second.mainBox i).mono (by rw [span_eq]; xtrop +cash)
  box_foot := ((t.ideal_box w i).shift _ (by xtrop)).mono (by rw [span_eq]; xtrop +cash)
  paid := (t.valid.second.main i).paid

theorem rateTag (e : t.Edge k) (r : e.Arc) :
    e.rate t.y L r = Sweep.priceTag (t.tag e)
      ((e.readLow r).map (t.y _)) ((e.readHigh r).map (t.y _))
      ((e.readLow r).map (t.template w _).foot)
      ((e.readHigh r).map (t.template w _).foot) := by
  simp only [Sweep.priceTag, Flag.nd, template, CutMap.map_shift,
    Flag.unitPt_shift,z.G.res_neg]
  rfl

theorem edge_value (e : t.Edge k) :
    e.reward t.y L = (t.canal e).value (t.template w _) (t.template w _) (t.tag e) := by
  simp only [Board.Edge.reward,t.rateTag w,Sweep.Canal.value,Sweep.Run.cargo]
  rw [z.G.res_mul (by xtrop) (by xtrop)]
  rfl

theorem value [Fintype E] (routes : t.Routes k E) :
    routes.reward t.y L =
    (t.lines routes).value (t.template w) (fun e => t.tag (routes.edge e)) :=
  Finset.sum_congr rfl (fun e _ => t.edge_value w (routes.edge e))

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau
