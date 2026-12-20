module
public import OAI.NumberTheory.RankCircuits.Dynamo.Anchor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck

variable (S : V.Pt)

/-- Unary activation curve. -/
def solo (h : Hist) (r : Row) (t : ℝˢ) :=
  D.activate S h (.one r t)

/-- Joint activation surface. -/
def twin (h : Hist) (d : Duet) (c : Clocks) :=
  D.activate S h (both d c)

def heat (h : Hist) (r : Row) (t : ℝˢ) :=
  D.fire (.one r t) (D.solo S h r t)

def duoHeat (h : Hist) (d : Duet) (c : Clocks) :=
  D.fire (both d c) (D.twin S h d c)

def twinD (h : Hist) (d : Duet) (c c' : Clocks) :=
  (D.twin S h d c).d (D.twin S h d c')

def soloD (h : Hist) (r : Row) (t u : ℝˢ) :=
  (D.solo S h r t).d (D.solo S h r u)

@[legal] theorem legal_solo : Legal (@solo A _ E V) := by unfold solo; legal
@[legal] theorem legal_twin : Legal (@twin A _ E V) := by unfold twin; legal
@[legal] theorem legal_heat : Legal (@heat A _ E V) := by unfold heat; legal
@[legal] theorem legal_soloD : Legal (@soloD A _ E V) := by unfold soloD; legal

@[trop_trigger soloD] theorem soloD_nn (h r t u) : 0 ≤ D.soloD S h r t u := Pt.d_nonneg ..
@[trop_trigger twinD] theorem twinD_nn (h d c b) : 0 ≤ D.twinD S h d c b := Pt.d_nonneg ..
@[trop_trigger heat] theorem heat_nn (h r t) : 0 ≤ D.heat S h r t := Loss.nonneg ..


variable {D S} {a : Bay} {h : Hist} {d e : Duet} {c b c' b' : Clocks}

theorem tip_nonignite : Zoom.final.mode tip ≠ .ignite := by
  rw [show tip = Zoom.final.terminal from rfl,Zoom.final_mode]
  standardize; simp

@[trop_unfold] abbrev tenor := rQ 120

namespace Engine

variable (p : D.Engine S) (ok : h.OK) (u : h.Free d)
include p ok u

theorem q_close (x : Center c) : Close tenor (D.quoteEnd S h d c) (D.twin S h d c) :=
  (p.pair ok u x deck_damp).perturb (by xrtrop unfold [rQ]) deck_tiny tip

theorem q_distance (x : Center c) (y : Center c') :
    D.quoteD S h d c c' =ₐ[tenor] D.twinD S h d c c' :=
  (p.q_close ok u x).d (p.q_close ok u y)

theorem twin_bound (x : Center c) (y : Center c') :
    D.twinD S h d c c' ≤ 2 * ρ (W^4) :=
  (p.pair ok u x damp_zero).diameter (p.pair ok u y damp_zero)
    (by simp [both]) on_tip on_tip

theorem q_fee (x : Center c) :
    D.quoteFee S h d c =ₐ[tenor] ρ spring * D.duoHeat S h d c := by
  have g := (p.pair ok u x deck_damp).perturb_toll
    (by xrtrop unfold [rQ]) deck_tiny on_tip (.inl tip_nonignite)
  change D.quoteFee S h d c =ₐ[tenor] D.charge (both d c) tip (D.twin S h d c) at g
  rw [D.charge_tip] at g
  exact g

end Engine


theorem Cable.twinD_eq (p : D.Cable S a)
    (w : a.At 180 h d) (z : a.At 180 h e) (x : Center c) (y : Center c') :
    D.twinD S h d c c' =ₐ[tenor] D.twinD S h e c c' := by
  have k := p.coupling.toEngine
  have o := p.toTicket.toClear.ok_at w
  trop [k.q_distance o w.free x y,k.q_distance o z.free x y,p.qd w z x y]

namespace Anchor
variable (p : D.Anchor S a) (w : a.Has h d)
include p w

theorem stationary_d {t} (x : Center c) (y : Center b) (g : Tilt t c b)
    (x' : Center c') (y' : Center b') (g' : Tilt t c' b') :
    D.twinD S h d c c' ^ 2 =ₐ[tenor] D.twinD S h d b b' ^ 2 := by
  obtain ⟨_,k,l⟩ := p.clamps w
  obtain ⟨_,_,z,_,j,_⟩ := l.up
  have t := l.center
  have o := p.ok w.1
  have eq : D.twinD S h d c c' =ₐ[tenor] D.twinD S h d b b' := by
    trop [k.toTicket.lift_d t z j x y g x' y' g',
      k.toTicket.lift_d t z j y x g.rev y' x' g'.rev,
      k.qd t z x x',k.qd t z y y',
      p.engine.q_distance o t.free x x',p.engine.q_distance o t.free y y']
  xrtrop [p.engine.twin_bound o t.free x x'] unfold [rQ]


theorem stationary_heat (x : Center c) (y : Center b)
    (sum : ifst c + isnd c = ifst b + isnd b) :
    D.duoHeat S h d c =ₐ[tenor] D.duoHeat S h d b := by
  obtain ⟨_,k,l⟩ := p.clamps w
  obtain ⟨e,_,z,_,j,_⟩ := l.up
  have t := l.center
  have o := p.ok w.1
  have u : Cross h d e := ⟨o,j,t.free,z.free⟩
  obtain ⟨_,g⟩ := Tilt.iff_sum.mpr sum
  have g1 := p.coupling.step_fee u (k.toTicket.matched t z j x y g)
  have g2 := p.coupling.step_fee u (k.toTicket.matched t z j y y (Tilt.same b))
  have r : (1:𝕜) ≼ₐ[tenor] ρ spring := by xrtrop unfold [rQ]
  xtrop [p.engine.q_fee o t.free x,p.engine.q_fee o t.free y]

theorem square (x : Center c) (y : Center b) :
    D.twinD S h d c b ^ 2 =ₐ[report]
      D.soloD S h (duetRow d 0) (ifst c) (ifst b) ^ 2 +
      D.soloD S h (duetRow d 1) (isnd c) (isnd b) ^ 2 :=
  (p.plate w).stage_metric x.1 x.2 y.1 y.2

theorem hor_price (x : Center c) :
    D.fire (.one (duetRow d 0) (ifst c)) (D.twin S h d c)
      =ₐ[report] D.heat S h (duetRow d 0) (ifst c) :=
  (p.plate w).stage_price x.1 x.2


theorem ver_price (x : Center c) :
    D.fire (.one (duetRow d 1) (isnd c)) (D.twin S h d c)
      =ₐ[report] D.heat S h (duetRow d 1) (isnd c) := by
  rw [twin,activate,both,stage_swap]
  exact (p.plate w).symm.stage_price x.2 x.1

theorem price (x : Center c) :
    D.duoHeat S h d c =ₐ[report]
      D.heat S h (duetRow d 0) (ifst c) + D.heat S h (duetRow d 1) (isnd c) := by
  rw [duoHeat,both,D.fire_pair,← D.fire_one,← D.fire_one,Loss.add_apply]
  trop [p.hor_price w x,p.ver_price w x]

end Anchor
end OAI.NumberTheory.RankCircuits.Harp.Instrument
