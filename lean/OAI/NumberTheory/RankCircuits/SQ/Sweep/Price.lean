/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Slack
public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Echo
public import OAI.NumberTheory.RankCircuits.SQ.Meter.Cut
public import OAI.NumberTheory.RankCircuits.SQ.Metric

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (q : Sweep k I)

open Rail

abbrev field := q.tape.span
abbrev circle (i) := (q.roll i).span

theorem mass : k.g.ModMass q.tape.measure :=
  q.tape.line_mod _ (by xtrop only [q.span_ok])

theorem circle_mass (i) : k.g.ModMass (q.roll i).measure :=
  (q.roll i).line_mod _ (by xtrop only [q.radius_ok i])

/-- Global length is also the unit of length. -/
theorem unit_ok (k : Setup z) : 0 < k.space.volumeUnit ∧ k.T.Mod k.space.volumeUnit ∧
    1 ≤ k.space.volumeUnit := by
  rw [k.unit_space]; xrtrop

/-- The intrinsic price of a global cut; per unit length. -/
def raw (t) (P : k.space.Sub) :=
  (-k.globalSec.d P + (q.κ * q.field.clock t - q.H) * P.dim) / k.space.volumeUnit

@[legal] theorem legal_raw : Legal q.raw := by unfold raw; legal

variable [Soundness]

namespace Run
variable {q} (u : q.Run)

def tax (t) (P : k.space.Sub) (i) :=
  q.p i * q.game.tax (u.old t) P i / k.space.volumeUnit

/-- Full price of a cut; per unit length. -/
def price (t) (P : k.space.Sub) :=
  q.raw t P + ∑ i, u.tax t P i

@[legal] theorem legal_tax : Legal (tax (q := q)) := by unfold tax; legal

@[legal] theorem legal_price : Legal (price (q := q)) := by unfold price; legal

theorem time_clock (t : ℝˢ) (h : |t| ≤ q.A + 3/2) :
    q.clock (u.time t) =ₐ[k.g.v] t := by
  have e : |u.time t| ≤ 2*q.A := by
    xtrop only [h,q.room,q.stop_ok,q.fine,u.time_close t]
  xtrop only [q.clock_approx e,u.time_close t,q.fine]

/-- The price matches minus the value, normalized. -/
theorem value (t : ℝˢ) (h : In q.A t) (P : k.space.Sub) :
    u.price t P =ₐ[k.g.v]
      (-q.game.value (u.old t) (q.tilt (u.time t)) P / k.space.volumeUnit).val := by
  have e : q.field.clock t =ₐ[k.g.v] q.clock (u.time t) := by
    rw [q.field.clock_eq h.1.le h.2]
    xrtrop only [h,q.span_ok,u.time_clock t (by xtrop only [h])]
  rw [price,raw,Game.formula,tilt]
  unfold tax
  rw [← Finset.sum_div]
  change _ =ₐ[k.g.v] (-(_ - ∑ i, q.p i * q.game.tax (u.old t) P i) / _).val
  have d : (k.sky.d P / k.space.volumeUnit).val =ₐ[k.g.v]
      (k.globalSec.d P / k.space.volumeUnit).val := by
    xrtrop only [k.sky_d P,unit_ok k]
  have m : k.g.Mod (P.dim / k.space.volumeUnit).val := by
    rw [k.unit_space]
    xrtrop only [P.dim_nonneg,P.dim_le,k.dim_space]
  simp only [add_div,neg_div,sub_div,mul_div_assoc]
  generalize P.dim / k.space.volumeUnit = w at m ⊢
  have drop : k.g.Tiny
      (q.κ * (q.field.clock t - q.clock (u.time t)) * w).val := by
    xrtrop only [m,e,q.κ_ok]
  xrtrop only [drop,d]

omit [Soundness] in
private theorem price_calc (k : Setup z) {a b l c d w p t : z.G.R}
    (pos : 1 ≤ w) (cross : (a+c*l).val ≤ₐ[k.T.v] b)
    (tilt : c =ₐ[k.g.v] (d.val)) (m : k.g.Mod (l/w).val)
    (pa : p =ₐ[k.g.v] (-a/w).val) (pb : t =ₐ[k.g.v] (-b/w).val) :
    (t + d * (l/w)).val ≤ₐ[k.g.v] p := by
  have x : ((a+c*l)/w).val ≤ₐ[k.g.v] (b/w).val := by xrtrop only [pos,cross]
  have y : (c*(l/w)).val =ₐ[k.g.v] (d*(l/w)).val := by xrtrop only [tilt,m]
  xrtrop only [x,y,pa,pb]

/-- Pointwise slack against any fixed competitor. -/
theorem gap (t : ℝˢ) (h : In q.A t) {P} (p : k.Fixed P)
    (r : ℝˢ) (lo : 0 ≤ r) (hi : r ≤ 3/2) :
    (u.price t (u.Z.cut t) +
      q.κ * z.G.res r * (P.leak (u.Z.cut (t-r)) / k.space.volumeUnit)).val
    ≤ₐ[k.g.v] u.price t P := by
  have e := (u.win_at t).crossing (u.win_at (t-r))
    (q.tilt_f _) (q.tilt_f _)
    (u.x.play_anti (u.time_mono (by cash only [lo]))) p
  have tilt : (q.tilt (u.time (t-r)) - q.tilt (u.time t)).val =ₐ[k.g.v]
      (q.κ * z.G.res r).val := by
    have m : (q.clock (u.time t) - q.clock (u.time (t-r))).val =ₐ[k.g.v] z.G.res r := by
      xrtrop only [u.time_clock t (by xtrop only [h]),
        u.time_clock (t-r) (by xtrop only [lo,hi,h]),lo,hi]
    rw [Sweep.tilt,Sweep.tilt,sub_sub_sub_cancel_left,← mul_sub]
    xrtrop only [m,q.κ_ok]
  let leak := P.leak (u.Z.cut (t-r))
  have m : k.g.Mod (leak / k.space.volumeUnit).val := by
    unfold leak
    rw [k.unit_space]
    xrtrop only [P.leak_le_dim (u.Z.cut (t-r)),P.leak_nonneg (u.Z.cut (t-r)),
      P.dim_le,k.dim_space]
  exact price_calc k (unit_ok k).2.2 e tilt m (u.value t h P) (u.value t h _)

def cost (P : k.space.Flag) := q.field.area (fun t => u.price t (P.cut t))

theorem cost_le {P : k.space.Flag} (box : P.box q.A) (p : k.FixedFlag P)
    (x : z.G.R) (lo : 0 ≤ x) (hi : x ≤ 1) :
    (u.cost u.Z + q.κ * x * P.nowe u.Z (-x)).val ≤ₐ[k.g.v] u.cost P := by
  let r := max 0 x.val
  have n : 0 ≤ r := le_max_left ..
  have h : r ≤ 3/2 := by xrtrop +zetaDelta only [hi]
  have eq : z.G.res r = x := by xrtrop +zetaDelta only [lo]
  have m : z.G.Mod r := by xtrop only [n,h]
  rw [← eq,← q.field.float_unit box r m
    ((u.box.shift r m).mono (by cash only [n,h,q.room]))]
  have := q.mass
  unfold cost
  vfocus_sum +ae
  exact fun t ht => u.gap t (q.tape.in_supp ht) (p.cut t) r n h

end Run

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
