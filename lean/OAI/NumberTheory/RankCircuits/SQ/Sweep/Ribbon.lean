/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Price

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (q : Sweep k I)
variable [Soundness]

open Rail

def web (i) (X : q.Card i) := z.weave (q.s i) X

omit [Soundness] in
@[legal] theorem legal_web : Legal q.web := by unfold web; legal

open scoped Foam

theorem fee (i) {P V} (d : k.Depicts (q.s i) P V) (U : q.game.b.Gate i)
    (s : Sound (q.good_f i) U.1 U.2) :
    (q.game.fee P i U / k.space.volumeUnit).val =ₐ[k.g.v]
      (q.ν i * ((z.weaver (q.s i) V).leak (z.weaver (q.s i) U.1) /
        (z.weft (q.s i)).volumeUnit)).val := by
  rw [k.unit_space]
  let w := (z.weaver (q.s i) V).leak (z.weaver (q.s i) U.1)
  let s₀ := q.s i
  have h : ((k.scan s₀ P).leak U.2).val / k.len
      =ₐ[k.f.v] ((k.read s₀ V).leak (k.read s₀ U.1)).val / k.len := by
    xrtrop +zetaDelta only [delta_comparison (k.scan s₀ P) U.2
      (k.read s₀ V) (k.read s₀ U.1),s.close,d.gap_len]
  change (((k.scan s₀ P).leak U.2)/_).val =ₐ[k.g.v]
    (z.G.res s₀.nu * (w / _)).val
  defoam z.G only
  foam +zetaDelta only [q.good_f i,((z.weft (q.s i)).volumeUnit⁻¹).mod]
  xtrop +zetaDelta only [h,d.paid.read_leak (q.good_f i) s.paid,
    k.weaver_leak_ratio (q.good_f i) V U.1,q.good_f i]

namespace Sheet
variable {q} (x : q.Sheet) (i : I) (P : k.space.Flag)

def toll (t h : ℝˢ) :=
  q.game.fee (P.cut t) i (x.gate i (t-h)) / k.space.volumeUnit

@[legal] theorem legal_toll : Legal (toll (q := q)) := by unfold toll; legal

theorem anti_toll (t) : Antitone (x.toll i P t) := fun _ _ le =>
  div_le_div_of_nonneg_right
    (Sub.leak_anti_right _ (x.mono i (by cash only [le])).2)
    k.space.volumeUnit_pos.le

def ribbon (V : q.Card i) (r : z.G.R) :=
  q.ν i * (q.web i V).nowe (q.web i (x.T i)) (-r)

variable {i P}

theorem ribbon_eq (paid : x.Paid) {V : q.Card i}
    (d : k.Portrait (q.s i) P V) (box : V.box q.A)
    (h : ℝˢ) (b : |h| ≤ q.radius i + 2) :
    q.field.area (fun t => x.toll i P t h) =ₐ[k.g.v]
      x.ribbon i V (z.G.res h) := by
  have m : z.G.Mod h := by xtrop only [b,q.radius_ok i]
  have p : (q.web i V).box q.A := box.map _
  have l : (q.web i (x.T i)).box (q.wall i) :=
    ((q.face i).box (x.target i)).map _
  rw [ribbon,← q.field.float_unit p _ m
    ((l.shift _ m).mono (by cash only [b,q.cover i]))]
  have := q.mass
  vfocus_sum
  intro t
  exact q.fee i (d.cut t) _ (x.sound paid i _)

end Sheet

omit [Soundness] in
theorem owe_lip {G : Scale} {A : Arena G} {V : A.Obj} (X Y : V.Pt) (a b : G.R) :
    |X.owe Y a - X.owe Y b| ≤ |a-b| * V.mass := by
  rw [abs_le]
  constructor <;> flat X Y <;> cash

theorem ribbon_close (x : q.Sheet) (i) (V : q.Card i) {a b : z.G.R}
    (e : a =ₐ[k.g.v] b) :
    x.ribbon i V a =ₐ[k.g.v] x.ribbon i V b := by
  unfold Sheet.ribbon Flag.nowe
  xrtrop only [owe_lip (q.web i V).unitPt (q.web i (x.T i)).unitPt (-a) (-b),
    (z.weft (q.s i)).mass_unitView_le,e,q.ν_ok i]

namespace Run

variable {q} (u : q.Run) (i : I)

def fee (P : k.space.Flag) (t h : ℝˢ) :=
  q.game.fee (P.cut t) i ((u.old t).gate i (q.toss i h)) / k.space.volumeUnit

@[legal] theorem legal_fee : Legal (fee (q := q)) := by unfold fee; legal

theorem fee_area {P} (p : u.Paid) {V}
    (d : k.Portrait (q.s i) P V) (box : V.box q.A)
    (h : ℝˢ) (b : In (q.radius i) h) :
    q.field.area (fun t => u.fee i P t h) =ₐ[k.g.v]
      u.x.ribbon i V ((q.circle i).clock h) := by
  let D := q.η + q.dt
  let f r t := u.x.toll i P t r
  let g t := u.fee i P t h
  have near r (e : |r-h| ≤ D) :
      q.field.area (f r) =ₐ[k.g.v] u.x.ribbon i V ((q.circle i).clock h) :=
    (u.x.ribbon_eq p d box r
      (by xtrop +zetaDelta only [e,b,q.fine,q.dt_ok])).trans
    (q.ribbon_close u.x i V (by
      rw [(q.circle i).clock_eq b.1.le b.2]
      xrtrop +zetaDelta only [e,b,q.fine,q.dt_ok,q.radius_ok i]))
  have pulse (t) : f (h+D) t ≤ g t ∧ g t ≤ f (h-D) t := by
    let w := t - (u.time t - q.o i (q.toss i h))
    have eq : g t = f w t := by
      unfold f Sheet.toll w
      rw [sub_sub_cancel]; rfl
    rw [eq]
    constructor <;> apply u.x.anti_toll <;>
      xtrop +zetaDelta only [u.time_close t,q.toss_bounds i b]
  have n : 0 ≤ D := by xtrop +zetaDelta only [q.fine,q.dt_ok]
  change q.field.area g =ₐ[k.g.v] _
  xrtrop only [near (h+D) (by cash only [n]), near (h-D) (by cash only [n]),
    q.field.mono (f (h+D)) g (fun t _ _ => (pulse t).1),
    q.field.mono g (f (h-D)) (fun t _ _ => (pulse t).2)]

theorem tax_eq (P : k.space.Flag) (t) :
    u.tax t (P.cut t) i =
      q.α i * (q.roll i).area (fun h => u.fee i P t h) := by
  rw [tax,Game.tax,q.mean i (fun o => q.game.fee (P.cut t) i ((u.old t).gate i o))]
  focus_sum; intro h
  unfold fee; ring

theorem tax_ribbon {P} (p : u.Paid) {V}
    (d : k.Portrait (q.s i) P V) (box : V.box q.A) :
    q.field.area (fun t => u.tax t (P.cut t) i) =ₐ[k.g.v]
      (q.α i * (q.roll i).area (fun h => u.x.ribbon i V ((q.circle i).clock h))).val := by
  have := q.circle_mass i
  simp_rw [u.tax_eq i P]
  -- α on inside left; pull out
  have eq : q.field.area (fun t =>
          q.α i * (q.roll i).area (fun h => u.fee i P t h)) =
      q.α i * q.field.area (fun t => (q.roll i).area (fun h => u.fee i P t h)) := by
    focus_sum; intro; rfl
  rw [eq]
  unfold Sheet.ribbon
  vfocus_sum +swap +ae [(q.roll i).area]
  intro h bh
  have e := u.fee_area i p d box h ((q.roll i).in_supp bh)
  unfold Sheet.ribbon at e
  xrtrop only [e,q.α_ok i]

def penalty (V : q.Card i) :=
  q.α i * q.ν i * huber (q.web i V) (q.web i (u.x.T i)) (q.r i)

private theorem strip (V : q.Card i) :
    q.α i * (q.roll i).area (fun h => u.x.ribbon i V ((q.circle i).clock h)) =
      u.penalty i V +
      q.α i * q.ν i * (q.r i * ((q.web i V).ntr - (q.web i (u.x.T i)).ntr) +
        (q.r i)^2 * (z.weft (q.s i)).unitView.mass / 2) := by
  unfold penalty r Sheet.ribbon
  rw [show ∀ a b c d e : z.G.R, a*b*c + a*b*(d+e) = a*(b*((c+d)+e)) by intros; ring,
    ← (q.circle i).huber_strip]
  focus_sum; intro; rfl

def component (P : k.space.Flag) := q.field.area (fun t => u.tax t (P.cut t) i)

theorem component_diff (p : u.Paid)
    {P Q V W}
    (d : k.Portrait (q.s i) P V) (e : k.Portrait (q.s i) Q W)
    (b : V.box q.A) (c : W.box q.A) :
    (u.component i P - u.component i Q).val =ₐ[k.g.v]
      (u.penalty i V - u.penalty i W + q.p i * q.ν i * (P.ntr - Q.ntr)/2).val := by
  have t := u.tax_ribbon i p d b
  have s := u.tax_ribbon i p e c
  rw [u.strip] at t s
  unfold component Sweep.p
  have tr {P V} (d : k.Portrait (q.s i) P V) :
      (q.web i V).ntr =ₐ[k.g.v] P.ntr := by
    unfold web
    xrtrop only [(d.weave_dist (q.good_f i)).ntr]
  xrtrop only [t,s,tr d,tr e,q.α_ok i,q.ν_ok i,q.r_ok i]

end Run

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
