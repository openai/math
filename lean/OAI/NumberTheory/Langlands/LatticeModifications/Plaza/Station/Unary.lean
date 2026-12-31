module

public import OAI.NumberTheory.Langlands.LatticeModifications.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Cool
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas
public import OAI.NumberTheory.Langlands.LatticeModifications.Zither.Plans.Economics

/-!
# Unary eligibility in the chamber

Only white widths need calibration; the area factor never enters here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open Filter

open ArithmeticIntersections Arith Supply Solo Wall XP
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

variable (c : Seal.Mode) (C : Worth.Patch S)
local notation "T" => H.table c C

private abbrev zPlan : Zither.Plans H.g H.t H.θ := ⟨H.K, H.salon, 1, H.a⟩

private lemma reach {x : PIT.Qty} (w : H.G.White x) :
    (T).w x = (T).rates.reach H.G x :=
  H.zPlan.reach_pair H.P Finset.subset_union_left w.supports

private lemma volume {x : PIT.Qty} (w : H.G.White x) :
    Lander.Plate.volume H.t H.G x / H.P.vol = (T).unary x := by
  rw [Permafrost.Table.unary, H.reach c C w]
  exact H.zPlan.volume H.P H.G x

private lemma tariff (p : H.Pulse) {x : PIT.Qty} (w : H.G.White x) (z : ℚ) :
    H.p.tariff (H.salon.pantry.tariff H.t H.G p.v) x z = (T).fare (H.toPulse c C p) x z := by
  rw [Permafrost.Table.fare, H.reach c C w]
  exact H.zPlan.drip H.P H.G p.v x z

lemma table_calories
    (v : Cuisine.Calories (H.recd.station U H.G) ((H.star.years I).lamp H.recd)
      (fun x => Lander.Plate.volume H.t H.G x / H.P.vol)) :
    Cuisine.Calories (H.recd.station U H.G) ((H.star.years I).lamp H.recd) (T).unary where
  pad := v.pad
  scale := v.scale
  pos w := by rw [← H.volume c C w]; exact v.pos w
  iff h w m := by rw [← H.volume c C w]; exact v.iff h w m

private lemma table_brilliance (p : H.Pulse)
    (h : Brilliance (H.toPulse c C p).k U H.G H.a H.recd S.clock.totalDim
      (H.p.tariff (H.salon.pantry.tariff H.t H.G p.v))) :
    Brilliance (H.toPulse c C p).k U H.G H.a H.recd S.clock.totalDim
      ((T).fare (H.toPulse c C p)) where
  lit := h.lit
  fee w m := by rw [← H.tariff c C p w.white]; exact h.fee w m

variable [VelocityKit.{0}] [W.Installed] [Solo.Desk W] [Gusts W]
    {D : Daylight S} {r : Reservoir} {j : Census}

lemma sky_cool (b : Port W D r j) (ok : (T).OK)
    (v : H.p.Viable) (ha : H.a ∈ Set.Ioo 0 (H.salon.pantry.rate D H.K))
    (dx : H.p.RankDeck H.F {H.i.card} H.recd) (dy : H.p.RankDeck H.G {H.i.card} H.recd)
    (light : H.G.light (T).s = S.clock.totalDim)
    (X : H.Pulse) (cx : H.Clear D r true X) (yes : ∃ Y, H.Clear D r false Y) :
    (H.sky c C D r X).Cool where
  toOK := ok
  backedX := b.rankBacking v ha dx cx
  someY :=
    let ⟨_, hy⟩ := yes
    ⟨_, _, hy, rfl⟩
  backedY h := by
    obtain ⟨p, cp, rfl⟩ := h
    exact b.rankBacking v ha dy cp
  brilliance h := by
    obtain ⟨p, cp, rfl⟩ := h
    rw [light]
    exact H.table_brilliance c C p (b.rankBrilliance v ha dy cp)
  quoin hp hq sub w z live _ := by
    obtain ⟨p, cp, rfl⟩ := hp
    obtain ⟨q, cq, rfl⟩ := hq
    have wl := Moray.live_up live ha.2.le
    exact cq.rank_quoin cp (b _) v.toFits (Gusts.gust v.duty) dy
      (fun _ _ => H.salon.pantry.L.toll_sub sub _) wl wl

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
