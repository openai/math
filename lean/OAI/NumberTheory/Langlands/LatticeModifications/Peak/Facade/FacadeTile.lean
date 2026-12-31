module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Mount.AzimuthMount
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Invoice.Eligible.InvoiceProof
import OAI.NumberTheory.Langlands.LatticeModifications.Register.Valid.ReadDegree
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.Euler.Taylor

/-!
# Facade in horizontal coordinates

One Chevron, viewable from each side. The `Mirrors` condition says
the arms match; splitting an amount of horizontal width makes no
difference to price.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
open DG Lab Supply PIT _root_.CategoryTheory _root_.Filter Topology

variable {r : Wall.Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids} {M : Metal}
  {W : Stall v o M} {K : Key} {sat : ℚ}


structure Tile (W : Stall v o M) (K : Key) where
  A : Azimuth v.m.Q.ι
  post : Side → W.reg.home.C.Obj → v.m.Q.desk.Poly

def hand (v : Arena S B) (x : Pod S B) := v.m.arm x.H

namespace Tile

variable (T : Tile W K)

@[instance_reducible] def fan : Chevron v.m.Q.cone where
  W := W.reg.home
  path := T.A.path
  panel s X := T.A.pull (T.post s X)
  K := K

structure Mirrors (sat : ℚ) (x y : Pod S B) : Prop where
  good : W.Good K.D
  ap : T.A.E = v.m.Q.hor v.m.xi
  fee : T.A.sat = sat
  pair : T.A.Pair v.m.Q.cone K.C (hand v x) (hand v y)
  aligned : v.m.Q.H (hand v x) = v.m.Q.H (hand v y)


/-- Post at side. -/
structure Prints (s : Side) (x : Pod S B) (p : Invoice x.P.dir)
    (g : x.P.desk.Hom v.m.Q.desk) : Prop where
  eligible : p.Eligible
  post : T.post s = p.posted g W.reg

namespace Mirrors

variable {T} (m : T.Mirrors sat x y)
include m

lemma flip : T.Mirrors sat y x := ⟨m.good,m.ap,m.fee,m.pair.flip,m.aligned.symm⟩

lemma line :
    v.m.Q.desk.ZeroOn [v.m.Q.desk.top] (v.m.Q.desk.deriv (hand v x - hand v y)) := by
  apply Desk.ZeroOn.line
  rw [Wall.Counter.desk_trivial,map_sub,m.aligned,sub_self]
  intro _ _ _ _ _ _
  exact map_zero _

lemma fare (a b : ℚ) {z : ℂ} (hz : 0 < z.im) {u}
    (hu : ∃ r : ℂ, rc u = rc (T.A.locus a b) + r • rc (hand v x - hand v y)) :
    W.P.fare (T.A.path (Chevron.point K a b z)) =
      W.P.fare (z • hor v x - rc u) := by
  rw [T.A.point m.pair.overhead]
  refine Chart.Quiet.fare ?_ m.good.valid.bench
    (Azimuth.price_mem m.pair.nn _ hz.le) (Azimuth.price_mem m.pair.left _ hz.le)
  have quiet : W.P.Quiet (rc (hand v x - hand v y)) := m.good.valid.zero_chi m.line
  obtain ⟨r,e⟩ := m.pair.shift_price z hu
  change z • hor v x - rc u = _ at e
  rw [e,add_sub_cancel_left]
  exact quiet.smul _

variable {s : Side} {p : Invoice x.P.dir} {g : x.P.desk.Hom v.m.Q.desk}

lemma degree (w : T.Prints s x p g) (X) :
    (T.fan.panel s X).totalDegree ≤ K.D :=
  (T.A.degree _).trans (by rw [w.post]; exact w.eligible.degree m.good.valid _ _)

lemma shift_post (w : T.Prints s x p g) (X) (a b : ℚ) {u}
    (hu : ∃ r : ℂ, rc u = rc (T.A.locus a b) + r • rc (hand v x - hand v y)) :
    MvPolynomial.eval (rc u) (p.posted g W.reg X) = ev (T.fan.panel s X) a b := by
  obtain ⟨r,e⟩ := hu
  rw [show T.fan.panel s X = T.A.pull (T.post s X) from rfl,
    T.A.ev_pull,w.post,e, ← Euler.eval_line]
  have h : Euler.diff (Euler.dir (rc (hand v x - hand v y))) (p.posted g W.reg X) = 0 :=
    w.eligible.vanish m.good.valid _ _ m.line
  rw [Euler.line_const_of_diff_dir h,Polynomial.eval_C]

end Mirrors
end Tile
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
