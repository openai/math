module
public import OAI.NumberTheory.RankCircuits.Dynamo.Aero

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp Square HX Tunnel Crystal.Deck Harp.Instrument
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable [PlaceAPI] [Rails]
variable {z : Archive} [z.Ukulele] [z.Printer] [z.Airtime]
variable {s : Slot} (l : Low s)

section
omit [PlaceAPI] [Rails]

theorem small_zero : SmallAngle 0 := by trop

private theorem switch {g : Scale} {A : Arena g} {V : A.Obj}
    {s : ℝˢ} (F : V.Pt → V.Pt)
    (short : ∀ a b, (F a).d (F b) ≤ a.d b)
    {x y u v}
    (a : ((F x).d u).val ≺ₐ[s] 1)
    (b : ((F y).d v).val ≺ₐ[s] 1) :
    (u.d v).val ≤ₐ[s] (x.d y).val := by
  rtrop [(F x).abs_d_sub_pair u (F y) v,short x y]

end

namespace Aero

variable (p : z.Aero)
include p

theorem coupling : z.harp.Coupling z.seed where
  toEngine := p.engine
  step_bid k _ _ _ x y t := (p.fly low0_low k x y t.fits small_zero small_zero).1
  step_fee k _ _ _ a :=
    ((p.fly low0_low k a.left a.right a.tilt.fits small_zero small_zero).2 a.eq).2
  step_d {h d e} k {t c b c' b'} a a' := by
    have close {c b} (m : z.harp.MatchBid z.seed h d e t c b) :=
      ((p.fly low0_low k m.left m.right m.tilt.fits small_zero small_zero).2 m.eq).1
    have le := switch _ (z.d_climb low0_low k.adj (via (tiltTurn t)) 0 0) (close a) (close a')

    have x := (z.exposed_quote low0_low k.ok d a.left).d
      (z.exposed_quote low0_low k.ok d a'.left)
    have y := (z.exposed_quote low0_low k.ok e a.right).d
      (z.exposed_quote low0_low k.ok e a'.right)
    unfold quoteD
    xrtrop only [le,x,y] unfold [rQ]

theorem anchor : ∃ b, z.harp.Anchor z.seed b := p.coupling.anchor

variable {a : Bay} (q : z.harp.Cable z.seed a)
variable {h : Hist} {d e : Duet} (w : a.At 180 h d) (j : a.At 180 h e)
variable (n : Adjacent d e) {f : Crystal.Deck.Foot} {c b : Clocks} {u v : ℝˢ}
include q w j

/-- Gear step transports the actual pair state. -/
theorem cross_close
    (x : Center c) (y : Center b) (fit : Fits f c u b v)
    (su : SmallAngle u) (sv : SmallAngle v) :
    ((z.climb l n f u v (z.onto l (z.harp.twin z.seed h d c))).d
        (z.onto l (z.harp.twin z.seed h e b))).val ≺ₐ[Q 120] 1 := by
  have o := q.toTicket.toClear.ok_at w
  have k : Cross h d e := ⟨o,n,w.free,j.free⟩
  have t := ((p.fly l k x y fit su sv).2
    (q.toTicket.conservation w j n x y fit.sum_eq)).1
  let F := z.climb l n f u v
  let X := z.onto l (z.harp.twin z.seed h d c)
  let Y := z.onto l (z.harp.twin z.seed h e b)
  let R := z.onto l (z.harp.quoteEnd z.seed h d c)
  let T := z.onto l (z.harp.quoteEnd z.seed h e b)

  have x0 := (z.exposed_quote l o d x).d (z.exposed_twin l o d x)
  have y0 := (z.exposed_quote l o e y).d (z.exposed_twin l o e y)
  have le := (F R).abs_d_sub_pair (F X) T Y
  have k := z.d_climb l n f u v R X
  unfold F R T X Y at le
  unfold R X at k
  xrtrop only [t,x0,y0,p.engine.q_close o w.free x,p.engine.q_close o j.free y,
    le,k] unfold [rQ]

end Aero

/-- Observation of a joint activation through a slot:
projected state with desired marker motion and angle shear
(real or remote). -/
def look (z : Archive) [z.Ukulele] [z.Printer] (l : Low s) (rem : Hy Bool) (h : Hist) (d : Duet)
    (c : Clocks) (u : ℝˢ) (m : Move) :=
  z.poolMotion s m (z.thrust s d rem u (z.onto l (z.harp.twin z.seed h d c)))

def sight (z : Archive) [z.Ukulele] [z.Printer] (l : Low s) (rem : Hy Bool) (h : Hist) (d : Duet)
    (c : Clocks) (u : ℝˢ) (c' : Clocks) (u' : ℝˢ) (m m' : Move) :=
  ((z.look l rem h d c u m).d (z.look l rem h d c' u' m')).val

variable [z.Weld]

theorem Aero.lesser (p : z.Aero)
    {a : Bay} (q : z.harp.Cable z.seed a)
    {h d e} (w : a.At 180 h d) (j : a.At 180 h e) (n : Adjacent d e)
    {c b c' b' u v u' v'} (f : Crystal.Deck.Foot)
    (x : Center c) (y : Center b) (su : SmallAngle u) (sv : SmallAngle v)
    (fit : Fits f c u b v)

    (x' : Center c') (y' : Center b') (su' : SmallAngle u') (sv' : SmallAngle v')
    (fit' : Fits f c' u' b' v')
    (m m') :
    z.sight l (dst f) h e b v b' v' m m' ≤ₐ[Q 120]
      z.sight l (src f) h d c u c' u' m m' := by
  have one {c b u v}
      (xc : Center c) (yb : Center b) (uu : SmallAngle u) (vv : SmallAngle v)
      (g : Fits f c u b v) (t) :
      ((z.ratchet l n f (z.look l (src f) h d c u t)).d
        (z.look l (dst f) h e b v t)).val ≺ₐ[Q 120] 1 := by
    unfold look
    rw [z.ratchet_motion l n,Arena.Obj.Iso.d,← ((z.thrust s e (dst f) v)⁻¹).d,
        Arena.Obj.Iso.inv_apply_apply]
    exact p.cross_close l q w j n xc yb g uu vv
  exact switch _ (z.ratchet_d l n f) (one x y su sv fit _) (one x' y' su' sv' fit' _)

end OAI.NumberTheory.RankCircuits.Archive
